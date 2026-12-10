use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use metel::pipeline::clause_expansion;
use metel::pipeline::coherence;
use metel::pipeline::move_check;
use metel::pipeline::parsing::module_loader;
use metel::pipeline::path_normalization;
use metel::pipeline::type_checking;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = args
        .first()
        .map_or_else(|| PathBuf::from("tests/integration/sources"), PathBuf::from);
    let mut fixtures = Vec::new();
    collect_sources(&root, &mut fixtures);
    fixtures.sort();

    let mut by_type: BTreeMap<String, usize> = BTreeMap::new();
    let mut per_fixture_types: BTreeMap<String, std::collections::BTreeSet<String>> =
        BTreeMap::new();
    let mut fixtures_by_type: BTreeMap<String, std::collections::BTreeSet<String>> =
        BTreeMap::new();
    let mut newly_failing = Vec::new();
    let mut skipped_generic_bodies_user_total = 0usize;
    let mut skipped_generic_bodies_embedded_std_total = 0usize;
    let mut user_violation_count = 0usize;
    let mut expected_violation_count = 0usize;
    let mut fixtures_with_expected_violations = 0usize;
    let mut user_violations_with_by_value_receiver_moves = 0usize;
    let mut embedded_std_violation_count = 0usize;
    let mut per_program_generic_skips = Vec::new();
    let mut checked_abstract_bodies = std::collections::BTreeSet::new();
    let mut abstract_fallbacks = std::collections::BTreeSet::new();

    for (index, fixture) in fixtures.into_iter().enumerate() {
        if index > 0 && index % 50 == 0 {
            eprintln!("processed={index}");
        }
        let Ok(mut graph) = module_loader::load_root(&fixture) else {
            continue;
        };
        let Ok(names) = clause_expansion::resolve_and_expand(&mut graph) else {
            continue;
        };
        let members = metel::identity::collect_members_for_graph(&graph, &names);
        let allocation = metel::identity::allocate_for_graph(&graph, &names);
        let Ok(normalized) = path_normalization::normalize(graph, names) else {
            continue;
        };
        if coherence::check(&normalized).is_err() {
            continue;
        }
        let Ok(checked) = type_checking::check_graph_with_report(
            &normalized,
            &type_checking::CorePrelude::default(),
            metel::identity::FrozenIdentity {
                members: &members,
                binding_spans: &allocation.binding_spans,
            },
        ) else {
            continue;
        };
        let report = move_check::collect_graph_violations(&checked.graph);
        for span in &report.checked_abstract_generic_bodies {
            checked_abstract_bodies.insert((span.filename.clone(), span.line, span.col));
        }
        for fallback in &report.abstract_body_fallbacks {
            abstract_fallbacks.insert((
                fallback.span.filename.clone(),
                fallback.span.line,
                fallback.span.col,
                format!("{:?}", fallback.stage),
                fallback.reason.clone(),
            ));
        }
        for body in &report.unchecked_generic_bodies {
            if !body.span.filename.starts_with("<embedded std::") {
                println!(
                    "unchecked_generic_body={}:{}:{}:{}",
                    body.span.filename, body.span.line, body.span.col, body.reason
                );
            }
        }
        let mut user_violations = Vec::new();
        let expected = parse_only(&root, &fixture) || expects_move_violations(&fixture);
        let mut expected_here = 0usize;
        for violation in report.violations {
            if violation.use_span.filename.starts_with("<embedded std::") {
                embedded_std_violation_count += 1;
                continue;
            }
            if expected {
                expected_here += 1;
                continue;
            }
            // A loop-carried move legitimately *is* its own use: the same
            // expression, one iteration later (adr-0045). Anywhere else it is
            // a bug.
            assert!(
                violation.moved_span.as_ref() != Some(&violation.use_span)
                    || violation.moved_in_previous_iteration,
                "checker bug: move site reported as its own use for `{}` at {}:{}",
                violation.binding,
                violation.use_span.filename,
                violation.use_span.line
            );
            assert!(
                !is_projection_base_only_violation(&violation),
                "checker bug: projection base falsely reported for `{}`: use={:?} moved={:?}",
                violation.binding,
                violation.use_place,
                violation.moved_place
            );
            if violation.moved_by_value_receiver {
                user_violations_with_by_value_receiver_moves += 1;
            }
            user_violation_count += 1;
            *by_type.entry(violation.moved_type.clone()).or_default() += 1;
            per_fixture_types
                .entry(fixture.display().to_string())
                .or_default()
                .insert(violation.moved_type.clone());
            fixtures_by_type
                .entry(violation.moved_type.clone())
                .or_default()
                .insert(fixture.display().to_string());
            user_violations.push(violation);
        }
        if expected_here > 0 {
            expected_violation_count += expected_here;
            fixtures_with_expected_violations += 1;
        }
        skipped_generic_bodies_user_total += report.skipped_generic_bodies_user;
        skipped_generic_bodies_embedded_std_total += report.skipped_generic_bodies_embedded_std;
        per_program_generic_skips.push((
            report.skipped_generic_bodies_user,
            report.skipped_generic_bodies_embedded_std,
        ));
        if !user_violations.is_empty() {
            let details: Vec<String> = user_violations
                .iter()
                .map(|violation| {
                    format!(
                        "{}:{}:{}:{}:{}->{}:{}",
                        violation.use_span.filename,
                        violation.use_span.line,
                        violation.use_span.col,
                        format_place(&violation.use_place),
                        violation.binding,
                        format_place(&violation.moved_place),
                        violation.moved_span.as_ref().map_or_else(
                            || "none".to_string(),
                            |span| format!("{}:{}", span.line, span.col)
                        )
                    )
                })
                .collect();
            newly_failing.push((fixture, user_violations.len(), details));
        }
    }

    if !per_program_generic_skips.is_empty() {
        per_program_generic_skips.sort_unstable();
        let fixture_count = per_program_generic_skips.len();
        let typical = per_program_generic_skips[fixture_count / 2];
        let max_user = per_program_generic_skips
            .iter()
            .map(|(user, _)| *user)
            .max()
            .unwrap_or(0);
        let max_std = per_program_generic_skips
            .iter()
            .map(|(_, std)| *std)
            .max()
            .unwrap_or(0);
        println!(
            "typical_skipped_generic_bodies_per_program=user:{};embedded_std:{}",
            typical.0, typical.1
        );
        println!("max_skipped_generic_bodies_per_program=user:{max_user};embedded_std:{max_std}");
    }
    println!("fixtures_with_move_violations={}", newly_failing.len());
    println!(
        "distinct_checked_abstract_generic_bodies={}",
        checked_abstract_bodies.len()
    );
    println!(
        "distinct_abstract_fallback_records={}",
        abstract_fallbacks.len()
    );
    for (filename, line, col, stage, reason) in abstract_fallbacks {
        println!("abstract_fallback={filename}:{line}:{col}:{stage}:{reason}");
    }
    // A fixture that expects a type error (most often `T0019`), opts out of the move check or is
    // only parsed is expected to report moves, or makes no claim; only the rest count against the gate.
    println!("user_move_violations={user_violation_count}");
    println!("expected_move_violations={expected_violation_count}");
    println!("fixtures_with_expected_move_violations={fixtures_with_expected_violations}");
    println!(
        "user_move_violations_with_by_value_receiver_move_side={user_violations_with_by_value_receiver_moves}"
    );
    println!("embedded_std_move_violations={embedded_std_violation_count}");
    println!("skipped_generic_bodies_user_total={skipped_generic_bodies_user_total}");
    println!(
        "skipped_generic_bodies_embedded_std_total={skipped_generic_bodies_embedded_std_total}"
    );
    for (fixture, count, details) in newly_failing {
        println!("{}:{}:{}", fixture.display(), count, details.join("|"));
    }

    println!(
        "fixtures_whose_violations_are_all_T_bracket={}",
        fixtures_all_one_type(&per_fixture_types, "[T]")
    );
    println!(
        "fixtures_with_no_T_bracket_violation={}",
        per_fixture_types
            .values()
            .filter(|types| !types.contains("[T]"))
            .count()
    );
    println!("--- violations by moved-value type ---");
    let mut rows: Vec<_> = by_type.iter().collect();
    rows.sort_by(|a, b| b.1.cmp(a.1));
    for (ty, count) in rows {
        let fixtures = fixtures_by_type
            .get(ty)
            .map_or(0, std::collections::BTreeSet::len);
        println!("type={ty} violations={count} fixtures={fixtures}");
        if std::env::var("MC_LIST").as_deref() == Ok(ty.as_str()) {
            for f in fixtures_by_type.get(ty).into_iter().flatten() {
                println!("    {f}");
            }
        }
    }
}

/// The `parsing` suite runs its fixtures through the parser only (the harness's `RunnerKind::Parse`),
/// so a move it would report there is no claim any fixture makes.
fn parse_only(root: &Path, fixture: &Path) -> bool {
    fixture
        .strip_prefix(root)
        .ok()
        .and_then(|relative| relative.components().next())
        .is_some_and(|first| first.as_os_str() == "parsing")
}

/// Whether a fixture's sidecar says its move violations are expected: it expects a type-check
/// error, which the move check reports as one (`T0019`, …), or it opts out with
/// `move_check = false`. A grouped fixture (`main.mtl`) reads `test.toml` beside it.
fn expects_move_violations(fixture: &Path) -> bool {
    let sidecar = if fixture.file_name().is_some_and(|name| name == "main.mtl") {
        fixture.with_file_name("test.toml")
    } else {
        fixture.with_extension("toml")
    };
    let Ok(text) = fs::read_to_string(sidecar) else {
        return false;
    };
    // The sidecars are flat `key = value` tables (the fixture harness parses them in full); the two
    // keys read here are each written on a line of their own.
    text.lines().map(str::trim).any(|line| {
        let compact: String = line.chars().filter(|c| !c.is_whitespace()).collect();
        compact == "status=\"typecheck_error\"" || compact == "move_check=false"
    })
}

fn is_projection_base_only_violation(violation: &move_check::MoveViolation) -> bool {
    let moved = &violation.moved_place;
    let used = &violation.use_place;
    moved.root() == used.root()
        && !moved.projections().is_empty()
        && violation.moved_span.as_ref() == Some(&violation.use_span)
        && used.projections().len() + 1 == moved.projections().len()
        && used
            .projections()
            .iter()
            .zip(moved.projections().iter())
            .all(|(used, moved)| used == moved)
}

fn format_place(place: &metel::ownership::place::Place) -> String {
    place.to_string()
}

fn collect_sources(path: &Path, out: &mut Vec<PathBuf>) {
    if path.is_file() {
        if path.extension().is_some_and(|ext| ext == "mtl") {
            out.push(path.to_path_buf());
        }
        return;
    }

    let entries = match fs::read_dir(path) {
        Ok(entries) => entries,
        Err(_) => return,
    };
    for entry in entries.flatten() {
        let child = entry.path();
        if child.is_dir() {
            let main = child.join("main.mtl");
            if main.is_file() {
                out.push(main);
            } else {
                collect_sources(&child, out);
            }
        } else if child.extension().is_some_and(|ext| ext == "mtl") {
            out.push(child);
        }
    }
}

fn fixtures_all_one_type(
    per_fixture: &BTreeMap<String, std::collections::BTreeSet<String>>,
    ty: &str,
) -> usize {
    per_fixture
        .values()
        .filter(|types| types.len() == 1 && types.contains(ty))
        .count()
}
