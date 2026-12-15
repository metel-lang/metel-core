use crate::identity::symbols::Namespace;
use crate::pipeline::name_resolution::name_resolver::resolve;
use crate::pipeline::parsing::module_loader::{LoadedModule, ModuleGraph};
use std::collections::HashMap;
use std::path::PathBuf;

/// Build a single-module graph (module path `[]`) from one source string.
fn single_module_graph(source: &str) -> ModuleGraph {
    let program = crate::pipeline::parsing::parser::parse(source, "test.mtl").expect("parse");
    ModuleGraph {
        root: PathBuf::from("test.mtl"),
        modules: vec![LoadedModule {
            module_path: vec![],
            file_path: PathBuf::from("test.mtl"),
            program,
        }],
        path_aliases: HashMap::new(),
    }
}

// arch-verifies: ["arch.name-resolution.requirement-3"]
#[test]
fn resolves_top_level_call_to_its_symbol_id() {
    let graph = single_module_graph(
        "fun helper() -> i64 { 1 }\n\
         fun main() { let x := 1; helper(); }",
    );
    let names = resolve(&graph).unwrap();
    let helper_id = names.symbols[&(vec![], Namespace::Value, "helper".to_string())];
    // Exactly one bare-Ident reference resolves to a Def: the `helper` call site.
    // The `let x` binding and the `x`/literal sites are locals or non-references.
    let resolved: Vec<_> = names.references.values().copied().collect();
    assert_eq!(
        resolved,
        vec![helper_id],
        "the only resolved reference should be the call to `helper`"
    );
}

// arch-verifies: ["arch.name-resolution.requirement-3"]
#[test]
fn local_binding_shadows_top_level_declaration() {
    let graph = single_module_graph(
        "fun foo() -> i64 { 1 }\n\
         fun main() { let foo := 2; foo; }",
    );
    let names = resolve(&graph).unwrap();
    let foo_id = names.symbols[&(vec![], Namespace::Value, "foo".to_string())];
    assert!(
        !names.references.values().any(|&id| id == foo_id),
        "a local `foo` must shadow the top-level `foo`, so no reference resolves to it"
    );
}

#[test]
fn two_functions_of_one_name_are_a_duplicate_declaration() {
    // metel-core#2344: free functions are not overloaded, so a second `fun` of one name is
    // rejected like any other duplicate, whatever its parameter types.
    let graph = single_module_graph(
        "fun print(x: i64) {}\n\
         fun print(x: String) {}\n\
         fun main() {}",
    );
    let error = resolve(&graph).unwrap_err();
    assert!(
        error.to_string().contains("T0037") && error.to_string().contains("`print`"),
        "{error}"
    );
}
