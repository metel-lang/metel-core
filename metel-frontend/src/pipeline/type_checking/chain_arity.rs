//! The parameter count of a `>->` chain's first operand, read from its inferred type (RFC-0258 section 1,
//! metel-core#2401).
//!
//! A chain is lowered to a closure literal whose parameters are those of the first operand's function type, and
//! lowering runs before types exist. When the count does not show in the operand's declaration, the lowering asks
//! this probe: the program is checked once with each such chain still in its call form. There inference types the
//! chain from its first operand alone (the same parameters, an unconstrained result), solves, and records the
//! count the operand's function type has. The probe's own errors are not reported: the lowering runs again with
//! the counts it found, and the checked program is the one that reports.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::data::ast::Span;
use crate::data::error::MetelError;
use crate::identity;
use crate::pipeline::coherence;
use crate::pipeline::name_resolution::name_resolver::ResolvedNames;
use crate::pipeline::parsing::module_loader::ModuleGraph;
use crate::pipeline::path_normalization;

use super::{CorePrelude, check_graph_with_report};

/// What the probe learned about a chain's first operand: its parameter count, or, when it resolved to a type that
/// is not a function, that type as written in a message.
pub type ChainOperand = Result<usize, String>;

thread_local! {
    static OPERANDS: RefCell<HashMap<Span, ChainOperand>> = RefCell::new(HashMap::new());
}

/// Record what inference found for the chain at `span`.
pub(super) fn note_chain_operand(span: &Span, operand: ChainOperand) {
    OPERANDS.with(|operands| {
        operands.borrow_mut().insert(span.clone(), operand);
    });
}

fn take_chain_operands() -> HashMap<Span, ChainOperand> {
    OPERANDS.with(|operands| std::mem::take(&mut *operands.borrow_mut()))
}

/// What a probe found: the first operand of each chain it reached, and the error that stopped the check, if one did.
pub(crate) struct Probe {
    pub operands: HashMap<Span, ChainOperand>,
    pub error: Option<MetelError>,
}

/// Check `graph`, whose unlowered chains are still calls of the chain marker, and report what inference found
/// about each chain's first operand. An error of the check is not reported as one: the chains reached before it
/// are still reported, and the caller decides whether the error explains a chain left uncounted.
pub(crate) fn probe(graph: &ModuleGraph, names: &Rc<ResolvedNames>) -> Probe {
    take_chain_operands();
    let members = identity::collect_members_for_graph(graph, names);
    let allocation = identity::allocate_for_graph(graph, names);
    let checked =
        path_normalization::normalize(graph.clone(), names.clone()).and_then(|normalized| {
            coherence::check(&normalized)?;
            check_graph_with_report(
                &normalized,
                &CorePrelude::default(),
                identity::FrozenIdentity {
                    members: &members,
                    binding_spans: &allocation.binding_spans,
                },
            )
            .map(|_| ())
        });
    Probe {
        operands: take_chain_operands(),
        // Construction does not know the chain marker; reaching it means inference finished, which is no fault.
        error: checked
            .err()
            .filter(|error| !error.to_string().contains("undefined name `>->`")),
    }
}
