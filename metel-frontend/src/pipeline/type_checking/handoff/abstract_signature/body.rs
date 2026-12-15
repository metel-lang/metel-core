use super::super::ResolvedInferenceFacts;
use super::{AbstractSignature, AbstractType, SignatureFreezer, ordered_variables};
use crate::data::typed_ast::CallOrder;
use std::borrow::Cow;

type BoundArguments<'expr> = (Cow<'expr, [Expr]>, Option<Vec<usize>>);

use crate::data::abstract_body::{
    AbstractArgument, AbstractBinding, AbstractBlock, AbstractBody, AbstractBodyPreparation,
    AbstractBound, AbstractCall, AbstractCapture, AbstractCaptureMode, AbstractClosure,
    AbstractExpr, AbstractExprKind, AbstractFieldSelection, AbstractMethodCall,
    AbstractPassingMode, AbstractReceiverMode, AbstractRecordPattern, AbstractRecordPatternField,
    AbstractStatement,
};
use crate::data::ast::{AssignOp, AssignTarget, Decl, Expr, FunDecl, Pattern, Span, Stmt, UnaryOp};
use crate::identity::FrozenIdentity;
use crate::ownership::place::Projection;
use crate::pipeline::type_checking::type_engine::{
    InferType, TypeDefinitionRegistry, TypeScheme, TypeVar, VisibleTypeKind,
};
use std::cell::RefCell;
use std::collections::HashMap;

struct FrozenAssignmentPlace {
    binding: crate::identity::BindingId,
    projections: Vec<Projection>,
    selection: Option<AbstractFieldSelection>,
    inputs: Vec<AbstractExpr>,
}

struct BodyFreezer<'a, 'return_type> {
    types: SignatureFreezer<'a>,
    facts: &'a ResolvedInferenceFacts,
    signature: &'a AbstractSignature,
    identity: FrozenIdentity<'a>,
    return_type: &'return_type AbstractType,
    binding_names: &'a RefCell<HashMap<crate::identity::BindingId, String>>,
    closure_types: &'a RefCell<HashMap<crate::identity::BindingId, AbstractType>>,
    /// The contract each closure-holding binding was declared with, before any reassignment widened it.
    declared_closure_types: &'a RefCell<HashMap<crate::identity::BindingId, AbstractType>>,
    /// The binding the assignment being built writes: a closure that captures it moves its *old* value in
    /// (metel-core#2010).
    assigning: &'a RefCell<Option<crate::identity::BindingId>>,
    /// The contract of every closure a closure-holding binding is reassigned to, merged (metel-core#2000).
    reassigned: &'a RefCell<HashMap<crate::identity::BindingId, AbstractType>>,
    /// What the previous attempt observed in `reassigned`: a binding's contract starts as the conjunction of its
    /// declaration's and these.
    widened: &'a HashMap<crate::identity::BindingId, AbstractType>,
    loop_results: RefCell<Vec<AbstractType>>,
    /// Every variant of the enum a translated variant pattern names, keyed by that variant: what the
    /// exhaustiveness check of a match whose arms nest variant patterns needs (metel-core#2090).
    variant_siblings: RefCell<HashMap<crate::identity::VariantId, Vec<crate::identity::VariantId>>>,
    registry: &'a TypeDefinitionRegistry,
    nominal_ownership: &'a RefCell<Vec<crate::data::abstract_body::AbstractNominalOwnership>>,
    non_exhaustive: &'a RefCell<Option<Span>>,
}

// arch-implements: ["arch.move-check.requirement-4"]
pub(in crate::pipeline::type_checking) fn prepare_abstract_body(
    signature: &AbstractSignature,
    scheme: &TypeScheme,
    declaration: &FunDecl,
    facts: &ResolvedInferenceFacts,
    identity: FrozenIdentity<'_>,
    registry: &TypeDefinitionRegistry,
) -> AbstractBodyPreparation {
    if signature.facts.is_none() {
        return AbstractBodyPreparation::Pending {
            reason: "definition fact environment is not fully retained".to_string(),
        };
    }
    let non_exhaustive = RefCell::new(None);
    match freeze_body(BodyInputs {
        signature,
        scheme,
        declaration,
        facts,
        identity,
        registry,
        non_exhaustive: &non_exhaustive,
    }) {
        Ok(body) => AbstractBodyPreparation::Typed(body),
        Err(reason) => match non_exhaustive.into_inner() {
            Some(span) => AbstractBodyPreparation::NonExhaustiveMatch { span },
            None => AbstractBodyPreparation::Pending { reason },
        },
    }
}

/// How many times a body is rebuilt while the contracts of reassigned closures settle: each attempt seeds a
/// binding with what the last one saw assigned to it, and a value that grows the contract it is assigned to
/// (a closure capturing the binding it is stored in) does not settle.
const REASSIGNMENT_ATTEMPTS: usize = 4;

/// What a body is built from.
#[derive(Clone, Copy)]
struct BodyInputs<'a> {
    signature: &'a AbstractSignature,
    scheme: &'a TypeScheme,
    declaration: &'a FunDecl,
    facts: &'a ResolvedInferenceFacts,
    identity: FrozenIdentity<'a>,
    registry: &'a TypeDefinitionRegistry,
    /// Where a `match` that certainly misses a case is (metel-core#2429).
    non_exhaustive: &'a RefCell<Option<Span>>,
}

fn freeze_body(inputs: BodyInputs<'_>) -> Result<AbstractBody, String> {
    let mut widened = HashMap::new();
    for _ in 0..REASSIGNMENT_ATTEMPTS {
        let (body, observed) = freeze_body_with(inputs, &widened)?;
        if observed == widened {
            return Ok(body);
        }
        widened = observed;
    }
    Err("closure reassignment ownership contracts do not settle".to_string())
}

fn freeze_body_with(
    inputs: BodyInputs<'_>,
    widened: &HashMap<crate::identity::BindingId, AbstractType>,
) -> Result<
    (
        AbstractBody,
        HashMap<crate::identity::BindingId, AbstractType>,
    ),
    String,
> {
    let BodyInputs {
        signature,
        scheme,
        declaration,
        facts,
        identity,
        registry,
        non_exhaustive,
    } = inputs;
    let source_order: Vec<_> = declaration
        .generics
        .iter()
        .map(|generic| generic.name.as_str())
        .collect();
    let variables = ordered_variables(scheme, &source_order)
        .into_iter()
        .zip(signature.parameters.iter().map(|parameter| parameter.id))
        .collect();
    let AbstractType::Function {
        parameters, result, ..
    } = &signature.ty
    else {
        return Err("definition has no abstract function signature".to_string());
    };
    let binding_names = RefCell::new(HashMap::new());
    let closure_types = RefCell::new(HashMap::new());
    let declared_closure_types = RefCell::new(HashMap::new());
    let assigning = RefCell::new(None);
    let reassigned = RefCell::new(HashMap::new());
    let nominal_ownership = RefCell::new(Vec::new());
    let locals = super::LocalParameters::new(signature.binder, signature.parameters.len());
    let freezer = BodyFreezer {
        types: SignatureFreezer {
            variables,
            names: signature
                .parameters
                .iter()
                .filter_map(|parameter| parameter.name.as_deref().map(|name| (name, parameter.id)))
                .collect(),
            span: &declaration.span,
            locals: Some(locals.clone()),
        },
        facts,
        signature,
        identity,
        return_type: result,
        binding_names: &binding_names,
        closure_types: &closure_types,
        declared_closure_types: &declared_closure_types,
        assigning: &assigning,
        reassigned: &reassigned,
        widened,
        loop_results: RefCell::new(Vec::new()),
        variant_siblings: RefCell::new(HashMap::new()),
        registry,
        nominal_ownership: &nominal_ownership,
        non_exhaustive,
    };
    if parameters.len() != declaration.params.len() {
        return Err("definition parameter count disagrees with its abstract signature".to_string());
    }
    let parameters = declaration
        .params
        .iter()
        .zip(parameters)
        .map(|(parameter, ty)| freezer.binding(&parameter.name, &parameter.span, ty.clone()))
        .collect::<Result<_, _>>()?;
    let mut block = freezer.block(&declaration.body)?;
    freezer.check_branch_type(&mut block, result)?;
    Ok((
        AbstractBody {
            binder: signature.binder,
            parameters,
            binding_names: binding_names.into_inner(),
            nominal_ownership: nominal_ownership.into_inner(),
            local_parameters: locals
                .ids()
                .into_iter()
                .map(unconstrained_parameter)
                .collect(),
            block,
        },
        reassigned.into_inner(),
    ))
}

impl BodyFreezer<'_, '_> {
    fn retain_nominal_ownership(&self, ty: &AbstractType) {
        match ty {
            AbstractType::Named {
                name: _,
                identity,
                arguments,
            } => {
                let mut retained = self.nominal_ownership.borrow_mut();
                if !retained.iter().any(|fact| &fact.ty == ty) {
                    let decide = |aspect: &str| {
                        self.registry
                            .abstract_nominal_aspect(
                                identity,
                                arguments,
                                aspect,
                                self.signature.facts.as_deref().unwrap_or_default(),
                            )
                            .map_or(
                                crate::data::abstract_body::AbstractNominalAspect::Conditional,
                                crate::data::abstract_body::AbstractNominalAspect::Proven,
                            )
                    };
                    retained.push(crate::data::abstract_body::AbstractNominalOwnership {
                        ty: ty.clone(),
                        copy: decide(self.registry.implicit_aspect_name()),
                        drop: decide("Deinit"),
                    });
                }
                drop(retained);
                for argument in arguments {
                    self.retain_nominal_ownership(argument);
                }
            }
            AbstractType::Record(fields) | AbstractType::Residual { fields, .. } => {
                for (_, ty) in fields {
                    self.retain_nominal_ownership(ty);
                }
            }
            AbstractType::OpenRecord { fields, tail } => {
                for (_, ty) in fields {
                    self.retain_nominal_ownership(ty);
                }
                self.retain_nominal_ownership(tail);
            }
            AbstractType::Array(inner)
            | AbstractType::SizedArray(inner, _)
            | AbstractType::Reference(inner)
            | AbstractType::MutReference(inner) => {
                self.retain_nominal_ownership(inner);
            }
            _ => {}
        }
    }

    fn loop_block(
        &self,
        block: &crate::data::ast::Block,
        result: AbstractType,
    ) -> Result<AbstractBlock, String> {
        self.loop_results.borrow_mut().push(result);
        let body = self.block(block);
        self.loop_results.borrow_mut().pop();
        body
    }

    fn binding(
        &self,
        name: &str,
        span: &Span,
        ty: AbstractType,
    ) -> Result<AbstractBinding, String> {
        self.retain_nominal_ownership(&ty);
        let identity = self
            .identity
            .binding_spans
            .get(span)
            .ok_or_else(|| format!("definition binding `{name}` has no frozen identity"))?;
        self.binding_names
            .borrow_mut()
            .entry(identity)
            .or_insert_with(|| name.to_string());
        // A closure, or an aggregate that holds one (metel-core#1960), keeps its contract at every use of the
        // binding: the typechecker's own type for the use writes the closure as a function type.
        if holds_closure(&ty) {
            // A closure the binding is later reassigned to widens what it may own.
            let contract = match self.widened.get(&identity) {
                Some(assigned) => merge_shape(&ty, assigned)
                    .ok_or("closure reassignment ownership contracts are not yet retained")?,
                None => ty.clone(),
            };
            self.declared_closure_types
                .borrow_mut()
                .insert(identity, ty.clone());
            self.closure_types.borrow_mut().insert(identity, contract);
        }
        Ok(AbstractBinding {
            identity,
            name: name.to_string(),
            ty,
        })
    }

    fn block(&self, block: &crate::data::ast::Block) -> Result<AbstractBlock, String> {
        // A nested `fun` binds no value of this body: it sees none of the enclosing function's
        // bindings or type parameters (RFC-0195). It is prepared and analysed as a definition of its
        // own (ADR-0068), so it is not a statement of this block. A `struct` or `enum` declares a
        // type, which has no ownership effect here; its members are reached through the selection
        // facts of the expressions that use them. The same holds for an impl of such a type: its methods
        // are definitions of their own, analysed with the module's lifted impls (metel-core#1979).
        let statements = block
            .stmts
            .iter()
            .filter(|statement| {
                !matches!(
                    statement,
                    Decl::Fun(_) | Decl::Struct(_) | Decl::Enum(_) | Decl::Impl(_)
                )
            })
            .map(|statement| self.statement(statement))
            .collect::<Result<_, _>>()?;
        let tail = block
            .tail
            .as_deref()
            .map(|expression| self.expression(expression).map(Box::new))
            .transpose()?;
        Ok(AbstractBlock {
            statements,
            tail,
            span: block.span.clone(),
        })
    }

    fn statement(&self, statement: &Decl) -> Result<AbstractStatement, String> {
        if let Decl::LetPattern(declaration) = statement {
            let value = self.expression(&declaration.value)?;
            return Ok(AbstractStatement::DestructureRecord {
                pattern: self.record_pattern(&declaration.pattern, &value.ty)?,
                mutable: declaration.mutable,
                value,
            });
        }
        let (name, span, mutable, annotation, expression) = match statement {
            Decl::Let(binding) => (
                &binding.name,
                &binding.span,
                false,
                &binding.type_ann,
                &binding.value,
            ),
            Decl::Mut(binding) => (
                &binding.name,
                &binding.span,
                true,
                &binding.type_ann,
                &binding.value,
            ),
            Decl::Stmt(statement) => match statement.as_ref() {
                Stmt::Expr(expression) => {
                    return self.expression(expression).map(AbstractStatement::Expr);
                }
                Stmt::While(loop_stmt) => {
                    return Ok(AbstractStatement::While {
                        condition: self.expression(&loop_stmt.condition)?,
                        body: self.loop_block(&loop_stmt.body, AbstractType::unit())?,
                        span: loop_stmt.span.clone(),
                    });
                }
                Stmt::ForIn(loop_stmt) => return self.for_in(loop_stmt),
                Stmt::For(loop_stmt) => return self.for_loop(loop_stmt),
            },
            _ => {
                return Err(
                    "nested declarations and patterns are not yet retained in abstract bodies"
                        .to_string(),
                );
            }
        };
        let mut value = self.expression(expression)?;
        let binding_type = if annotation.is_some() {
            let inferred = self
                .facts
                .definition_binding_type(span)
                .ok_or("annotated binding has no solved declared type fact")?;
            let declared = self
                .types
                .freeze(inferred)
                .map_err(|error| error.to_string())?;
            // A solved equality needs no new ownership operation. A coercion
            // may change consumption (for example a shared view of a mutable borrow).
            value = self.coerce_boundary(value, &declared, span)?;
            declared
        } else {
            value.ty.clone()
        };
        let binding = self.binding(name, span, binding_type)?;
        Ok(AbstractStatement::Bind {
            binding,
            mutable,
            value,
        })
    }

    fn for_loop(&self, loop_stmt: &crate::data::ast::ForStmt) -> Result<AbstractStatement, String> {
        use crate::data::ast::ForInit;
        let init = loop_stmt
            .init
            .as_ref()
            .map(|init| {
                let declaration = match init {
                    ForInit::Let(binding) => Decl::Let(binding.clone()),
                    ForInit::Mut(binding) => Decl::Mut(binding.clone()),
                    ForInit::Expr(expression) => {
                        Decl::Stmt(Box::new(Stmt::Expr(expression.clone())))
                    }
                };
                self.statement(&declaration).map(Box::new)
            })
            .transpose()?;
        Ok(AbstractStatement::For {
            init,
            condition: loop_stmt
                .condition
                .as_ref()
                .map(|expr| self.expression(expr).map(Box::new))
                .transpose()?,
            step: loop_stmt
                .step
                .as_ref()
                .map(|expr| self.expression(expr).map(Box::new))
                .transpose()?,
            body: self.loop_block(&loop_stmt.body, AbstractType::unit())?,
            span: loop_stmt.span.clone(),
        })
    }

    fn for_in(&self, loop_stmt: &crate::data::ast::ForInStmt) -> Result<AbstractStatement, String> {
        let iterable = self.expression(&loop_stmt.iterable)?;
        let (iterable_type, _) = peel_references(&iterable.ty);
        let recorded = self
            .facts
            .definition_binding_type(&loop_stmt.span)
            .ok_or("iteration binding has no retained element type")?;
        let recorded = self
            .types
            .freeze(recorded)
            .map_err(|error| error.to_string())?;
        // As in a non-generic body: a `[T]` binding is an element of a borrowed view; every other
        // iterable, `[T; N]`, `List<T>`, `Range` or a user `Iterable<T>`, binds the owned element its
        // `next` yields, and the loop does not consume the iterable.
        let (element, mode) = match iterable_type {
            AbstractType::Array(element) => (
                Some(element.as_ref()),
                crate::data::abstract_body::AbstractIterationMode::BorrowedArrayElement,
            ),
            AbstractType::SizedArray(element, _) => (
                Some(element.as_ref()),
                crate::data::abstract_body::AbstractIterationMode::OwnedElement,
            ),
            _ => (
                None,
                crate::data::abstract_body::AbstractIterationMode::OwnedElement,
            ),
        };
        if element.is_some_and(|element| &recorded != element) {
            return Err("iteration binding disagrees with its retained element type".to_string());
        }
        let binding = self.binding(&loop_stmt.binding, &loop_stmt.span, recorded)?;
        Ok(AbstractStatement::ForIn {
            binding,
            iterable,
            mode,
            body: self.loop_block(&loop_stmt.body, AbstractType::unit())?,
            span: loop_stmt.span.clone(),
        })
    }

    fn record_pattern(
        &self,
        pattern: &Pattern,
        ty: &AbstractType,
    ) -> Result<AbstractRecordPattern, String> {
        let Pattern::Record {
            fields,
            labels,
            field_spans,
            ignored_fields,
            nested,
            rest_binding,
            span,
            rest: _,
        } = pattern
        else {
            return Err("non-record pattern operations are not yet retained".to_string());
        };

        let required: Vec<_> = labels
            .iter()
            .chain(ignored_fields)
            .map(String::as_str)
            .collect();
        let retained_shape = if let Some(shape) = self.facts.definition_record_shape(span) {
            self.types
                .freeze(shape)
                .map_err(|error| error.to_string())?
        } else {
            self.record_pattern_shape_in(
                ty,
                &required,
                rest_binding.is_none(),
                &mut std::collections::HashSet::new(),
            )?
        };
        let (source_fields, tail) = match &retained_shape {
            AbstractType::Record(fields) => (fields, None),
            AbstractType::OpenRecord { fields, tail } => (fields, Some(tail)),
            _ => return Err("record pattern requires a retained structural row shape".to_string()),
        };
        if fields.len() != field_spans.len() {
            return Err("record pattern binding provenance is incomplete".to_string());
        }
        let field_type = |name: &str| {
            source_fields
                .iter()
                .find(|(label, _)| label == name)
                .map(|(_, ty)| ty.clone())
                .ok_or_else(|| "record pattern field type is not retained".to_string())
        };
        // Each entry reads the row label `name` and binds `binder` (the same for a pun, RFC-0151).
        let is_nested = |binder: &String| nested.iter().any(|(generated, _)| generated == binder);
        let bindings = labels
            .iter()
            .zip(fields)
            .zip(field_spans)
            .filter(|((_, binder), _)| !is_nested(binder))
            .map(|((name, binder), span)| {
                Ok::<_, String>(AbstractRecordPatternField {
                    name: name.clone(),
                    ty: field_type(name)?,
                    selection: self.record_pattern_field_selection(ty, name)?,
                    binding: Some(self.binding(binder, span, field_type(name)?)?),
                })
            })
            .collect::<Result<_, _>>()?;
        let discarded = ignored_fields
            .iter()
            .map(|name| self.discarded_record_pattern_field(ty, name, field_type(name)?))
            .collect::<Result<_, String>>()?;
        let nested =
            self.nested_record_pattern_entries((labels, fields, nested), ty, &field_type)?;
        let remainder = rest_binding
            .as_ref()
            .map(|(name, span)| {
                let fields: Vec<_> = source_fields
                    .iter()
                    .filter(|(label, _)| !labels.contains(label) && !ignored_fields.contains(label))
                    .cloned()
                    .collect();
                let ty = if let Some(tail) = tail
                    && fields.is_empty()
                {
                    tail.as_ref().clone()
                } else if let Some(tail) = tail {
                    AbstractType::OpenRecord {
                        fields,
                        tail: tail.clone(),
                    }
                } else {
                    AbstractType::Record(fields)
                };
                self.binding(name, span, ty)
            })
            .transpose()?;
        Ok(AbstractRecordPattern {
            bindings,
            discarded,
            nested,
            remainder,
        })
    }

    /// The `.label: pattern` entries of a record pattern, each paired with its retained sub-pattern (RFC-0151).
    fn nested_record_pattern_entries(
        &self,
        entries: (&[String], &[String], &[(String, Pattern)]),
        ty: &AbstractType,
        field_type: &dyn Fn(&str) -> Result<AbstractType, String>,
    ) -> Result<
        Vec<(
            AbstractRecordPatternField,
            crate::data::abstract_body::AbstractMatchPattern,
        )>,
        String,
    > {
        let (labels, fields, nested) = entries;
        labels
            .iter()
            .zip(fields)
            .filter_map(|(label, binder)| {
                nested
                    .iter()
                    .find(|(generated, _)| generated == binder)
                    .map(|(_, sub_pattern)| (label, sub_pattern))
            })
            .map(|(label, sub_pattern)| {
                let field_ty = field_type(label)?;
                let entry = AbstractRecordPatternField {
                    name: label.clone(),
                    ty: field_ty.clone(),
                    selection: self.record_pattern_field_selection(ty, label)?,
                    binding: None,
                };
                Ok::<_, String>((entry, self.nested_pattern(sub_pattern, &field_ty)?))
            })
            .collect()
    }

    fn record_match_pattern(
        &self,
        pattern: &Pattern,
        ty: &AbstractType,
    ) -> Result<crate::data::abstract_body::AbstractMatchPattern, String> {
        Ok(crate::data::abstract_body::AbstractMatchPattern::Record(
            self.record_pattern(pattern, ty)?,
        ))
    }

    fn discarded_record_pattern_field(
        &self,
        ty: &AbstractType,
        name: &str,
        field_ty: AbstractType,
    ) -> Result<AbstractRecordPatternField, String> {
        Ok(AbstractRecordPatternField {
            name: name.to_string(),
            ty: field_ty,
            selection: self.record_pattern_field_selection(ty, name)?,
            binding: None,
        })
    }

    fn record_pattern_field_selection(
        &self,
        ty: &AbstractType,
        label: &str,
    ) -> Result<AbstractFieldSelection, String> {
        let AbstractType::Named { identity, .. } = ty else {
            return Ok(AbstractFieldSelection::Structural {
                label: label.to_string(),
            });
        };
        let id = identity
            .get()
            .ok_or("nominal record pattern has no retained declaration identity")?;
        let field = self
            .registry
            .struct_fields_by_id(id)
            .and_then(|fields| fields.iter().find(|field| field.name == label))
            .and_then(|field| field.id)
            .ok_or("nominal record pattern field has no retained declaration identity")?;
        Ok(AbstractFieldSelection::Nominal {
            label: label.to_string(),
            field,
        })
    }

    fn struct_pattern(
        &self,
        fact: &super::super::super::type_engine::DefinitionMatchPattern,
        ty: &AbstractType,
        expected_identity: crate::identity::symbols::SymbolId,
    ) -> Result<AbstractRecordPattern, String> {
        if !matches!(ty, AbstractType::Named { identity, .. } if identity.get() == Some(expected_identity))
        {
            return Err("struct pattern scrutinee identity is not retained".to_string());
        }
        let bindings = fact
            .bindings
            .iter()
            .map(|(field, name, span, field_ty)| {
                let field_ty = self
                    .types
                    .freeze(field_ty)
                    .map_err(|error| error.to_string())?;
                Ok::<_, String>(AbstractRecordPatternField {
                    name: name.clone(),
                    selection: AbstractFieldSelection::Nominal {
                        label: name.clone(),
                        field: field.ok_or("struct pattern field identity is not retained")?,
                    },
                    binding: Some(self.binding(name, span, field_ty.clone())?),
                    ty: field_ty,
                })
            })
            .collect::<Result<_, _>>()?;
        Ok(AbstractRecordPattern {
            bindings,
            discarded: Vec::new(),
            nested: Vec::new(),
            remainder: None,
        })
    }

    fn nested_pattern(
        &self,
        pattern: &Pattern,
        ty: &AbstractType,
    ) -> Result<crate::data::abstract_body::AbstractMatchPattern, String> {
        use crate::data::abstract_body::AbstractMatchPattern;
        match pattern {
            Pattern::Wildcard(_) => Ok(AbstractMatchPattern::Wildcard),
            Pattern::Literal(literal, _) => Ok(AbstractMatchPattern::Literal(literal.clone())),
            Pattern::Binding(name, span) => Ok(AbstractMatchPattern::Binding(self.binding(
                name,
                span,
                ty.clone(),
            )?)),
            Pattern::Record { .. } => Ok(AbstractMatchPattern::Record(
                self.record_pattern(pattern, ty)?,
            )),
            Pattern::Array { .. } => self.array_pattern(pattern, ty),
            // RFC-0151 (metel-core#2041): a nested enum variant or struct pattern keeps the fact inference recorded
            // for its own span.
            Pattern::EnumVariant { span, .. } | Pattern::Struct { span, .. } => {
                self.nested_variant_or_struct_pattern(pattern, span, ty)
            }
        }
    }

    fn nested_variant_or_struct_pattern(
        &self,
        _pattern: &Pattern,
        span: &Span,
        ty: &AbstractType,
    ) -> Result<crate::data::abstract_body::AbstractMatchPattern, String> {
        use crate::data::abstract_body::AbstractMatchPattern;
        use crate::pipeline::type_checking::type_engine::DefinitionMatchPatternKind;
        let fact = self
            .facts
            .definition_match_pattern(span)
            .ok_or("a nested variant or struct pattern fact is not retained")?;
        match &fact.kind {
            DefinitionMatchPatternKind::Variant(identity) => Ok(AbstractMatchPattern::Variant {
                identity: self.retain_variant_siblings(*identity, &fact.enum_variants),
                bindings: fact
                    .bindings
                    .iter()
                    .map(|(id, name, binding_span, field_ty)| {
                        let field_ty = self
                            .types
                            .freeze(field_ty)
                            .map_err(|error| error.to_string())?;
                        Ok((
                            id.ok_or("match field identity is absent")?,
                            self.binding(name, binding_span, field_ty)?,
                        ))
                    })
                    .collect::<Result<_, String>>()?,
            }),
            DefinitionMatchPatternKind::Struct(identity) => Ok(AbstractMatchPattern::Record(
                self.struct_pattern(fact, ty, *identity)?,
            )),
            _ => Err("a nested variant or struct pattern fact is not retained".to_string()),
        }
    }

    fn array_pattern(
        &self,
        pattern: &Pattern,
        ty: &AbstractType,
    ) -> Result<crate::data::abstract_body::AbstractMatchPattern, String> {
        use crate::data::abstract_body::AbstractMatchPattern;
        let Pattern::Array { elems, rest, .. } = pattern else {
            return Err("non-array pattern operations are not retained".to_string());
        };
        let (item, length) = match ty {
            AbstractType::SizedArray(item, length) => (item.as_ref(), Some(*length)),
            AbstractType::Array(item) if rest.is_some() => (item.as_ref(), None),
            _ => return Err("array pattern has no retained array shape".to_string()),
        };
        if length.is_some_and(|length| elems.len() as u64 > length) {
            return Err("array pattern arity is not retained".to_string());
        }
        if rest.is_none() && length != Some(elems.len() as u64) {
            return Err("array pattern arity is not retained".to_string());
        }
        let remainder = rest
            .as_ref()
            .map(|(name, span)| {
                self.binding(name, span, AbstractType::Array(Box::new(item.clone())))
            })
            .transpose()?;
        Ok(AbstractMatchPattern::Array {
            elements: elems
                .iter()
                .map(|pattern| self.nested_pattern(pattern, item))
                .collect::<Result<_, _>>()?,
            remainder,
        })
    }

    fn record_pattern_shape_in(
        &self,
        ty: &AbstractType,
        required: &[&str],
        allow_opaque_self_tail: bool,
        active: &mut std::collections::HashSet<crate::data::abstract_body::AbstractParameterId>,
    ) -> Result<AbstractType, String> {
        if let Some(shape) = self.nominal_record_pattern_shape(ty)? {
            return self.record_pattern_shape_in(&shape, required, allow_opaque_self_tail, active);
        }
        if let AbstractType::OpenRecord { fields, tail } = ty {
            let missing: Vec<_> = required
                .iter()
                .copied()
                .filter(|label| !fields.iter().any(|(name, _)| name == label))
                .collect();
            if missing.is_empty() {
                return Ok(ty.clone());
            }
            if let Ok(AbstractType::OpenRecord {
                fields: additional,
                tail,
            }) = self.record_pattern_shape_in(tail, &missing, allow_opaque_self_tail, active)
            {
                let mut combined = fields.clone();
                combined.extend(additional);
                combined.sort_by(|(a, _), (b, _)| a.cmp(b));
                return Ok(AbstractType::OpenRecord {
                    fields: combined,
                    tail,
                });
            }
            return Err("record pattern field type is not retained".to_string());
        }
        let AbstractType::Parameter(parameter) = ty else {
            return Ok(ty.clone());
        };
        if !active.insert(*parameter) {
            return Err("cyclic abstract row decomposition".to_string());
        }
        let facts = self
            .signature
            .facts
            .as_ref()
            .ok_or("row facts are not retained")?;
        let sources = crate::data::abstract_body::equal_parameter_facts(facts, *parameter);
        if !sources
            .iter()
            .any(|fact| fact.record_kind || fact.row_kind || fact.open_row_parameter)
        {
            return Err("record pattern requires a retained structural row shape".to_string());
        }
        for bound in sources.iter().flat_map(|source| &source.positive) {
            let AbstractBound::Row { fields, open } = bound else {
                continue;
            };
            let Some(fields) = fields
                .iter()
                .map(|(name, ty)| ty.as_ref().map(|ty| (name.clone(), ty.clone())))
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            if !open
                && required
                    .iter()
                    .all(|label| fields.iter().any(|(name, _)| name == label))
            {
                active.remove(parameter);
                return Ok(AbstractType::Record(fields));
            }
            if *open
                && allow_opaque_self_tail
                && required
                    .iter()
                    .all(|label| fields.iter().any(|(name, _)| name == label))
            {
                // A `<T: { x, .. }>` bound establishes the selected
                // fields but not an independently nameable remainder. Retain
                // that unknown tail as T itself. Only a trailing `..` may
                // discard it: a bound does not establish an independently
                // bindable remainder.
                active.remove(parameter);
                return Ok(AbstractType::OpenRecord {
                    fields,
                    tail: Box::new(AbstractType::Parameter(*parameter)),
                });
            }
            if let Some(remainder) = Self::record_pattern_remainder(facts, &sources, &fields) {
                let shape = AbstractType::OpenRecord {
                    fields,
                    tail: Box::new(AbstractType::Parameter(remainder)),
                };
                if let Ok(shape) = self.record_pattern_shape_in(
                    &shape,
                    required,
                    allow_opaque_self_tail,
                    &mut active.clone(),
                ) {
                    active.remove(parameter);
                    return Ok(shape);
                }
            }
        }
        active.remove(parameter);
        Err("record pattern requires a retained structural row shape".to_string())
    }

    fn record_pattern_remainder(
        facts: &[crate::data::abstract_body::AbstractParameterFacts],
        sources: &[&crate::data::abstract_body::AbstractParameterFacts],
        fields: &[(String, AbstractType)],
    ) -> Option<crate::data::abstract_body::AbstractParameterId> {
        let mut labels: Vec<_> = fields.iter().map(|(name, _)| name.clone()).collect();
        labels.sort();
        labels.dedup();
        facts.iter().find_map(|fact| {
            fact.row_kind
                .then(|| {
                    fact.remainders.iter().any(|equation| {
                        let mut removed = equation.removed.clone();
                        removed.sort();
                        removed.dedup();
                        sources
                            .iter()
                            .any(|source| source.parameter == equation.source)
                            && removed == labels
                    })
                })
                .filter(|matches| *matches)
                .map(|_| fact.parameter)
        })
    }

    /// Instantiates a nominal record's declaration template from the identity
    /// already carried by the definition-time type.  This deliberately has no
    /// name-lookup fallback: a same-spelled type in another module must not
    /// supply a pattern shape.
    fn nominal_record_pattern_shape(
        &self,
        ty: &AbstractType,
    ) -> Result<Option<AbstractType>, String> {
        let AbstractType::Named {
            arguments,
            identity,
            ..
        } = ty
        else {
            return Ok(None);
        };
        let Some(id) = identity.get() else {
            return Err("nominal record pattern has no retained declaration identity".to_string());
        };
        if !matches!(
            self.registry.visible_type_kind_by_id(id),
            Some(VisibleTypeKind::Struct)
        ) {
            return Ok(None);
        }
        // The registry records type parameters only for a generic declaration, so a non-generic named record has
        // none: an empty list, which must agree with the type's (empty) arguments. A generic one whose parameters
        // were not retained fails the arity check below instead of being read as non-generic (metel-core#2056).
        let parameters: &[_] = self
            .registry
            .struct_type_params_by_id(id)
            .map_or(&[], Vec::as_slice);
        if parameters.len() != arguments.len() {
            return Err("nominal record pattern argument arity is not retained".to_string());
        }
        let substitutions: HashMap<_, _> = parameters
            .iter()
            .copied()
            .zip(arguments.iter().cloned())
            .collect();
        let fields = self
            .registry
            .struct_fields_by_id(id)
            .ok_or("nominal record pattern fields are not retained")?
            .iter()
            .map(|field| {
                self.freeze_nominal_record_field_type(&field.ty, &substitutions)
                    .map(|ty| (field.name.clone(), ty))
            })
            .collect::<Result<_, _>>()?;
        Ok(Some(AbstractType::Record(fields)))
    }

    // clippy-allow: exhaustive match over every InferType variant; splitting it scatters one dispatch table
    #[allow(clippy::too_many_lines)]
    fn freeze_nominal_record_field_type(
        &self,
        ty: &InferType,
        substitutions: &HashMap<TypeVar, AbstractType>,
    ) -> Result<AbstractType, String> {
        Ok(match ty {
            InferType::Var(variable) => substitutions.get(variable).cloned().ok_or_else(|| {
                format!("nominal record field has an unbound declaration variable {variable:?}")
            })?,
            InferType::Concrete(ty) => AbstractType::Concrete(ty.clone()),
            InferType::Never => AbstractType::Never,
            InferType::Fun(parameters, result, call, usage, mutation) => AbstractType::Function {
                parameters: parameters
                    .iter()
                    .map(|parameter| {
                        self.freeze_nominal_record_field_type(parameter, substitutions)
                    })
                    .collect::<Result<_, _>>()?,
                result: Box::new(self.freeze_nominal_record_field_type(result, substitutions)?),
                call: *call,
                usage: *usage,
                mutation: *mutation,
            },
            InferType::Record(fields) => AbstractType::Record(
                fields
                    .iter()
                    .map(|(label, ty)| {
                        self.freeze_nominal_record_field_type(ty, substitutions)
                            .map(|ty| (label.clone(), ty))
                    })
                    .collect::<Result<_, _>>()?,
            ),
            InferType::RowView(tail) => AbstractType::OpenRecord {
                fields: Vec::new(),
                tail: Box::new(self.freeze_nominal_record_field_type(tail, substitutions)?),
            },
            InferType::RowExtend { fields, tail } if fields.is_empty() => {
                self.freeze_nominal_record_field_type(tail, substitutions)?
            }
            InferType::RowExtend { fields, tail } => AbstractType::OpenRecord {
                fields: fields
                    .iter()
                    .map(|(label, ty)| {
                        self.freeze_nominal_record_field_type(ty, substitutions)
                            .map(|ty| (label.clone(), ty))
                    })
                    .collect::<Result<_, _>>()?,
                tail: Box::new(self.freeze_nominal_record_field_type(
                    match tail.as_ref() {
                        InferType::RowView(source) => source,
                        other => other,
                    },
                    substitutions,
                )?),
            },
            InferType::Array(inner) => AbstractType::Array(Box::new(
                self.freeze_nominal_record_field_type(inner, substitutions)?,
            )),
            InferType::SizedArray(inner, length) => AbstractType::SizedArray(
                Box::new(self.freeze_nominal_record_field_type(inner, substitutions)?),
                *length,
            ),
            InferType::Reference(inner) => AbstractType::Reference(Box::new(
                self.freeze_nominal_record_field_type(inner, substitutions)?,
            )),
            InferType::MutReference(inner) => AbstractType::MutReference(Box::new(
                self.freeze_nominal_record_field_type(inner, substitutions)?,
            )),
            InferType::Named(name, arguments, identity) => {
                if arguments.is_empty() && identity.get().is_none() {
                    self.types.freeze(ty).map_err(|error| error.to_string())?
                } else {
                    AbstractType::Named {
                        name: name.clone(),
                        arguments: arguments
                            .iter()
                            .map(|argument| {
                                self.freeze_nominal_record_field_type(argument, substitutions)
                            })
                            .collect::<Result<_, _>>()?,
                        identity: identity.clone(),
                    }
                }
            }
            InferType::Residual { brand, fields, .. } => AbstractType::Residual {
                brand: brand.clone(),
                fields: fields
                    .iter()
                    .map(|(label, ty)| {
                        self.freeze_nominal_record_field_type(ty, substitutions)
                            .map(|ty| (label.clone(), ty))
                    })
                    .collect::<Result<_, _>>()?,
            },
            InferType::Dyn {
                aspect,
                type_args,
                aspect_id,
            } => AbstractType::Dyn {
                aspect_id: *aspect_id,
                aspect: aspect.clone(),
                arguments: type_args
                    .iter()
                    .map(|argument| self.freeze_nominal_record_field_type(argument, substitutions))
                    .collect::<Result<_, _>>()?,
            },
        })
    }

    fn expression_type(&self, expression: &Expr) -> Result<AbstractType, String> {
        if let Expr::Ident(_, span) = expression
            && let Some(binding) = self.identity.binding_spans.get(span)
            && let Some(ty) = self.closure_types.borrow().get(&binding)
        {
            return Ok(ty.clone());
        }
        let inferred = self
            .facts
            .definition_expression_types()
            .get(expression.span())
            .ok_or("definition expression has no solved type fact")?;
        if matches!(expression, Expr::Loop { .. })
            && self.facts.definition_loop_diverges(expression.span())
        {
            Ok(AbstractType::Never)
        } else {
            let ty = self
                .types
                .freeze(inferred)
                .map_err(|error| error.to_string())?;
            self.retain_nominal_ownership(&ty);
            Ok(ty)
        }
    }

    /// An element or field selection, typed with the contract of a closure it holds when it has one.
    fn selection(
        &self,
        (kind, retained): (AbstractExprKind, Option<AbstractType>),
        ty: AbstractType,
        expression: &Expr,
    ) -> Result<AbstractExpr, String> {
        self.finish_expression(retained.unwrap_or(ty), kind, expression.span())
    }

    fn expression(&self, expression: &Expr) -> Result<AbstractExpr, String> {
        let ty = self.expression_type(expression)?;
        let kind = match expression {
            Expr::Ident(name, span) => self.identifier(name, span)?,
            Expr::Literal(literal, _) => AbstractExprKind::Literal(literal.clone()),
            Expr::ParamAbsent { .. } | Expr::UnaryOp(UnaryOp::Omitted, _, _) => {
                self.default_parameter_form(expression)?
            }
            Expr::Path(_, _, span) => self.selected_path(span)?,
            Expr::ResolvedPath {
                symbol_id: Some(id),
                ..
            } => AbstractExprKind::Binding(crate::identity::BindingId::Global(*id)),
            Expr::Cast { expr, .. } => self.numeric_cast(expr, &ty)?,
            Expr::Ascribe { expr, span, .. } => {
                let value = self.expression(expr)?;
                return self
                    .coerce_boundary(value, &ty, span)
                    .map_err(|_| "ascription coercion facts are not yet retained".to_string());
            }
            Expr::Array(items, _) => AbstractExprKind::Array(self.items(items)?),
            Expr::RecordLiteral { fields, spread, .. } => {
                self.record_literal(fields, spread.as_ref())?
            }
            Expr::StructLiteral { fields, .. } => self.struct_literal(fields, &ty)?,
            Expr::RecordProjection {
                path_span, fields, ..
            } => self.record_projection(path_span, fields)?,
            Expr::Assign {
                target, op, value, ..
            } => self.assignment(target, op, value)?,
            Expr::Closure {
                captures,
                call_multiplicity,
                call_mutation,
                params,
                body,
                span,
                ..
            } => self.closure(
                captures,
                (*call_multiplicity, *call_mutation),
                params,
                body,
                &ty,
                span,
            )?,
            Expr::RepeatArray(value, length, _) => AbstractExprKind::RepeatArray {
                value: Box::new(self.expression(value)?),
                length: *length,
            },
            Expr::UnaryOp(UnaryOp::Ref | UnaryOp::RefMut, value, _) => {
                let value = self.expression(value)?;
                AbstractExprKind::Borrow {
                    temporary: value.place().is_none(),
                    value: Box::new(value),
                    mutable: matches!(expression, Expr::UnaryOp(UnaryOp::RefMut, ..)),
                }
            }
            Expr::UnaryOp(UnaryOp::Deref, value, _) => {
                AbstractExprKind::Dereference(Box::new(self.expression(value)?))
            }
            Expr::Index { object, index, .. } => {
                return self.selection(self.index(object, index, &ty)?, ty, expression);
            }
            Expr::Call {
                callee,
                args,
                span,
                input_first,
                ..
            } => {
                if let Some(method) = self.facts.definition_callable_call(span) {
                    return self.callable_call(callee, method, args, span, ty);
                }
                return self.call_or_construction(callee, args, span, ty, *input_first);
            }
            Expr::FieldAccess {
                object,
                field,
                span,
            } => return self.selection(self.field(object, field, span, &ty)?, ty, expression),
            Expr::MethodCall {
                receiver,
                method,
                args,
                span,
                input_first,
                ..
            } => return self.method_or_length(receiver, method, args, span, ty, *input_first),
            Expr::Match(matched) => self.match_expression(matched, &ty)?,
            Expr::PropagateError { expr, span } => self.propagate_error(expr, span)?,
            Expr::Return(_)
            | Expr::If { .. }
            | Expr::Loop { .. }
            | Expr::Break(_)
            | Expr::Continue(_) => self.control_flow(expression, &ty)?,
            _ => self.operator(expression, &ty)?,
        };
        self.finish_expression(ty, kind, expression.span())
    }

    /// The call's arguments in declaration order: a keyword call is bound exactly as inference and
    /// construction bound it (RFC-0223), so a retained argument pairs with the parameter it fills.
    fn positional_call_arguments<'e>(
        &self,
        callee: &Expr,
        args: &'e [Expr],
        span: &Span,
    ) -> Result<BoundArguments<'e>, String> {
        use super::super::super::keyword_binding::{has_keyword, positional_for_call};
        if !has_keyword(args) {
            return Ok((Cow::Borrowed(args), None));
        }
        let names = self
            .identity
            .binding_spans
            .get(callee.span())
            .and_then(|binding| self.identity.binding_spans.callee_params(binding));
        let defaults = self
            .identity
            .binding_spans
            .get(callee.span())
            .and_then(|binding| self.identity.binding_spans.callee_defaults(binding));
        let methods = self.identity.binding_spans.method_params();
        positional_for_call(callee, args, span, names, defaults, &methods)
            .map(|positional| (Cow::Owned(positional.args), positional.written_to_param))
            .map_err(|error| error.to_string())
    }

    /// As [`Self::positional_call_arguments`], for a method call.
    fn positional_method_arguments<'e>(
        &self,
        receiver: &Expr,
        method: &str,
        args: &'e [Expr],
        span: &Span,
    ) -> Result<BoundArguments<'e>, String> {
        use super::super::super::keyword_binding::{has_keyword, positional_for_method};
        if !has_keyword(args) {
            return Ok((Cow::Borrowed(args), None));
        }
        let methods = self.identity.binding_spans.method_params();
        // Methods of one name that declare different names are told apart by the receiver's type.
        let head = if super::super::super::keyword_binding::method_needs_receiver(method, &methods)
        {
            let mut ty = self.expression_type(receiver)?;
            while let AbstractType::Reference(inner) | AbstractType::MutReference(inner) = ty {
                ty = *inner;
            }
            match &ty {
                AbstractType::Concrete(ty) => {
                    let named = match ty {
                        crate::data::types::Type::Named(name, ..) => Some(name.as_str()),
                        _ => None,
                    };
                    super::super::super::keyword_binding::receiver_head(named, &ty.to_string())
                }
                _ => None,
            }
        } else {
            None
        };
        positional_for_method(method, args, span, &methods, head.as_deref())
            .map(|positional| (Cow::Owned(positional.args), positional.written_to_param))
            .map_err(|error| error.to_string())
    }

    fn identifier(&self, name: &str, span: &Span) -> Result<AbstractExprKind, String> {
        if self.facts.definition_path(span).is_some() {
            return self.selected_path(span);
        }
        let binding = self
            .identity
            .binding_spans
            .get(span)
            .ok_or("definition reference has no frozen binding identity")?;
        self.binding_names
            .borrow_mut()
            .entry(binding)
            .or_insert_with(|| name.to_string());
        Ok(AbstractExprKind::Binding(binding))
    }

    fn selected_path(&self, span: &Span) -> Result<AbstractExprKind, String> {
        use super::super::super::type_engine::DefinitionPathFact;
        match self.facts.definition_path(span) {
            Some(DefinitionPathFact::StaticMember { owner, member }) => {
                Ok(AbstractExprKind::StaticMember {
                    owner: *owner,
                    member: member.clone(),
                })
            }
            Some(DefinitionPathFact::UnitVariant(id)) => Ok(AbstractExprKind::UnitVariant(*id)),
            None => Err("value path selection contract is not retained".to_string()),
        }
    }

    /// Records `siblings`, every variant of `identity`'s enum, for the exhaustiveness check; returns `identity`.
    fn retain_variant_siblings(
        &self,
        identity: crate::identity::VariantId,
        siblings: &[crate::identity::VariantId],
    ) -> crate::identity::VariantId {
        if !siblings.is_empty() {
            self.variant_siblings
                .borrow_mut()
                .insert(identity, siblings.to_vec());
        }
        identity
    }

    /// Whether the pattern rows cover every value, column by column (metel-core#2090): a record column is
    /// split into its fields, a variant column into its enum's variants, a boolean column into `true` and
    /// `false`. Conservative: a column it cannot split (a refutable array, another literal) is covered only
    /// by the rows that are irrefutable there, so `false` means "not shown covered", never "shown missing".
    fn arms_cover(&self, rows: &[Vec<&crate::data::abstract_body::AbstractMatchPattern>]) -> bool {
        use crate::data::abstract_body::AbstractMatchPattern;
        let Some(width) = rows.first().map(Vec::len) else {
            return false;
        };
        if width == 0 {
            return true;
        }
        let heads = || rows.iter().map(|row| row[0]);
        if heads().any(|head| matches!(head, AbstractMatchPattern::Record(_))) {
            return self.arms_cover(&split_record_column(rows));
        }
        let specialized = |keep: &dyn Fn(&AbstractMatchPattern) -> bool| {
            rows.iter()
                .filter(|row| row[0].is_irrefutable() || keep(row[0]))
                .map(|row| row[1..].to_vec())
                .collect::<Vec<_>>()
        };
        if let Some(variant) = heads().find_map(|head| match head {
            AbstractMatchPattern::Variant { identity, .. } => Some(*identity),
            _ => None,
        }) {
            let Some(siblings) = self.variant_siblings.borrow().get(&variant).cloned() else {
                return false;
            };
            // A variant pattern binds its payload fields only, so it covers its whole variant.
            return siblings.iter().all(|sibling| {
                self.arms_cover(&specialized(&|head| {
                    matches!(head, AbstractMatchPattern::Variant { identity, .. } if identity == sibling)
                }))
            });
        }
        let boolean = |value: bool| move |head: &AbstractMatchPattern| matches!(head, AbstractMatchPattern::Literal(crate::data::ast::Literal::Boolean(b)) if *b == value);
        if heads().any(|head| boolean(true)(head) || boolean(false)(head)) {
            return self.arms_cover(&specialized(&boolean(true)))
                && self.arms_cover(&specialized(&boolean(false)));
        }
        self.arms_cover(&specialized(&|_| false))
    }

    /// Whether a match the coverage check could not show exhaustive certainly misses a case, so it is
    /// `T0008` at the definition, as it is in a body without type parameters (metel-core#2429). Only the
    /// plain shapes are decided: every arm a variant pattern of one enum, with a missing variant that has no
    /// fields (one with fields may be uninhabited for some type argument), or every arm a `true` or `false`.
    fn note_certain_miss(
        &self,
        scrutinee: &crate::data::abstract_body::AbstractExpr,
        matched: &crate::data::ast::MatchExpr,
        covered: &std::collections::HashSet<crate::identity::VariantId>,
        covers_both_booleans: bool,
    ) {
        if self.certainly_misses_a_case(&scrutinee.ty, &matched.arms, covered, covers_both_booleans)
        {
            self.non_exhaustive.replace(Some(matched.span.clone()));
        }
    }

    fn certainly_misses_a_case(
        &self,
        scrutinee: &AbstractType,
        arms: &[crate::data::ast::MatchArm],
        covered: &std::collections::HashSet<crate::identity::VariantId>,
        covers_both_booleans: bool,
    ) -> bool {
        use super::super::super::type_engine::DefinitionMatchPatternKind;
        let kinds: Option<Vec<_>> = arms
            .iter()
            .map(|arm| {
                self.facts
                    .definition_match_pattern(&arm.span)
                    .map(|fact| &fact.kind)
            })
            .collect();
        let Some(kinds) = kinds else {
            return false;
        };
        let scrutinee = match scrutinee {
            AbstractType::Reference(inner) | AbstractType::MutReference(inner) => inner.as_ref(),
            other => other,
        };
        if *scrutinee == AbstractType::Concrete(crate::data::types::Type::Boolean) {
            return kinds.iter().all(|kind| {
                matches!(
                    kind,
                    DefinitionMatchPatternKind::Literal(crate::data::ast::Literal::Boolean(_))
                )
            }) && !covers_both_booleans;
        }
        let AbstractType::Named { identity, .. } = scrutinee else {
            return false;
        };
        if !kinds
            .iter()
            .all(|kind| matches!(kind, DefinitionMatchPatternKind::Variant(_)))
        {
            return false;
        }
        identity
            .get()
            .and_then(|id| self.registry.enum_info_by_id(id))
            .is_some_and(|info| {
                info.variants.iter().any(|variant| {
                    variant.fields.is_empty() && variant.id.is_some_and(|id| !covered.contains(&id))
                })
            })
    }

    fn match_expression(
        &self,
        matched: &crate::data::ast::MatchExpr,
        result: &AbstractType,
    ) -> Result<AbstractExprKind, String> {
        use super::super::super::type_engine::DefinitionMatchPatternKind;
        use crate::data::abstract_body::AbstractMatchPattern;
        let scrutinee = self.expression(&matched.scrutinee)?;
        let mut covers_true = false;
        let mut covers_false = false;
        let mut catch_all = false;
        let mut variants = std::collections::HashSet::new();
        let mut required_variants = Vec::new();
        let mut arms = Vec::new();
        for arm in &matched.arms {
            if arm.guard.is_some() {
                return Err("match guard flow facts are not yet retained".to_string());
            }
            let fact = self
                .facts
                .definition_match_pattern(&arm.span)
                .ok_or("match selection/binding facts are not yet retained")?;
            let binding = |name: &str, span: &Span, ty| {
                self.binding(
                    name,
                    span,
                    self.types.freeze(ty).map_err(|error| error.to_string())?,
                )
            };
            let pattern = match &fact.kind {
                DefinitionMatchPatternKind::Wildcard => {
                    catch_all = true;
                    AbstractMatchPattern::Wildcard
                }
                DefinitionMatchPatternKind::Literal(literal) => {
                    if let crate::data::ast::Literal::Boolean(value) = literal {
                        covers_true |= *value;
                        covers_false |= !value;
                    }
                    AbstractMatchPattern::Literal(literal.clone())
                }
                DefinitionMatchPatternKind::Binding => {
                    catch_all = true;
                    let (_, name, span, ty) = fact
                        .bindings
                        .first()
                        .ok_or("match binding fact is absent")?;
                    AbstractMatchPattern::Binding(binding(name, span, ty)?)
                }
                DefinitionMatchPatternKind::Array => {
                    catch_all = true;
                    self.array_pattern(&arm.pattern, &scrutinee.ty)?
                }
                DefinitionMatchPatternKind::Record => {
                    let pattern = self.record_match_pattern(&arm.pattern, &scrutinee.ty)?;
                    catch_all = pattern.is_irrefutable();
                    pattern
                }
                DefinitionMatchPatternKind::Struct(identity) => {
                    catch_all = true;
                    AbstractMatchPattern::Record(self.struct_pattern(
                        fact,
                        &scrutinee.ty,
                        *identity,
                    )?)
                }
                DefinitionMatchPatternKind::Variant(identity) => {
                    variants.insert(*identity);
                    required_variants.clone_from(&fact.enum_variants);
                    AbstractMatchPattern::Variant {
                        identity: self.retain_variant_siblings(*identity, &fact.enum_variants),
                        bindings: fact
                            .bindings
                            .iter()
                            .map(|(id, name, span, ty)| {
                                Ok((
                                    id.ok_or("match field identity is absent")?,
                                    binding(name, span, ty)?,
                                ))
                            })
                            .collect::<Result<_, String>>()?,
                    }
                }
            };
            let mut body = self.block(&arm.body)?;
            self.check_branch_type(&mut body, result)?;
            arms.push((pattern, body));
        }
        let rows: Vec<_> = arms.iter().map(|(pattern, _)| vec![pattern]).collect();
        let exhaustive = catch_all
            || (scrutinee.ty == AbstractType::Concrete(crate::data::types::Type::Boolean)
                && covers_true
                && covers_false)
            || (!required_variants.is_empty()
                && required_variants.iter().all(|id| variants.contains(id)))
            || self.arms_cover(&rows);
        if !exhaustive {
            self.note_certain_miss(&scrutinee, matched, &variants, covers_true && covers_false);
            return Err("match exhaustiveness facts are not yet sufficient".to_string());
        }
        Ok(AbstractExprKind::Match {
            scrutinee: Box::new(scrutinee),
            arms,
        })
    }

    /// `operand?` as the match it stands for: the success value, or an early return of the failure.
    ///
    /// `Option` and `Result` are the two core enums `?` accepts. Both arms bind through the one
    /// identity the identity walk gave the `?` (they are exclusive), and the early return builds the
    /// enclosing function's own failure value from what the arm bound. A `Result` whose error type
    /// differs from the enclosing function's is converted through `From`, a dispatch this
    /// translation does not retain yet, so that case stays unanalysed rather than guessed.
    fn propagate_error(&self, operand: &Expr, span: &Span) -> Result<AbstractExprKind, String> {
        use crate::identity::symbols::{SYM_TYPE_OPTION, SYM_TYPE_RESULT};
        let scrutinee = self.expression(operand)?;
        let arms = if core_arguments(&scrutinee.ty, SYM_TYPE_OPTION).is_some() {
            self.propagate_option(&scrutinee.ty, span)?
        } else if core_arguments(&scrutinee.ty, SYM_TYPE_RESULT).is_some() {
            self.propagate_result(&scrutinee.ty, span)?
        } else {
            return Err("`?` operand is not a retained Result or Option".to_string());
        };
        Ok(AbstractExprKind::Match {
            scrutinee: Box::new(scrutinee),
            arms,
        })
    }

    /// The two arms of `?` on an `Option`: `Some { value }` yields it, `None` returns `None`.
    fn propagate_option(
        &self,
        operand: &AbstractType,
        span: &Span,
    ) -> Result<PropagateArms, String> {
        use crate::data::abstract_body::AbstractMatchPattern;
        use crate::identity::symbols::SYM_TYPE_OPTION;
        let members = self.identity.members;
        core_arguments(self.return_type, SYM_TYPE_OPTION)
            .ok_or("`?` on an Option needs the enclosing function to return an Option")?;
        let Some([value]) = core_arguments(operand, SYM_TYPE_OPTION) else {
            return Err("`?` operand has no retained Option argument".to_string());
        };
        let some = members
            .variant(SYM_TYPE_OPTION, "Some")
            .ok_or_else(propagate_incomplete)?;
        let none = members
            .variant(SYM_TYPE_OPTION, "None")
            .ok_or_else(propagate_incomplete)?;
        let value_field = members
            .field(SYM_TYPE_OPTION, "Some::value")
            .ok_or_else(propagate_incomplete)?;
        let bound = self.binding("value", span, value.clone())?;
        let failure_value = AbstractExpr {
            ty: self.return_type.clone(),
            kind: AbstractExprKind::UnitVariant(none),
            span: span.clone(),
        };
        Ok(propagate_arms(
            (
                AbstractMatchPattern::Variant {
                    identity: some,
                    bindings: vec![(value_field, bound.clone())],
                },
                bound,
            ),
            AbstractMatchPattern::Variant {
                identity: none,
                bindings: Vec::new(),
            },
            failure_value,
            span,
        ))
    }

    /// The two arms of `?` on a `Result` whose error type is the enclosing function's own:
    /// `Ok { value }` yields it, `Err { error }` returns `Err { error }`.
    fn propagate_result(
        &self,
        operand: &AbstractType,
        span: &Span,
    ) -> Result<PropagateArms, String> {
        use crate::data::abstract_body::AbstractMatchPattern;
        use crate::identity::symbols::SYM_TYPE_RESULT;
        let members = self.identity.members;
        let target = core_arguments(self.return_type, SYM_TYPE_RESULT)
            .ok_or("`?` on a Result needs the enclosing function to return a Result")?;
        let Some([value, source_error]) = core_arguments(operand, SYM_TYPE_RESULT) else {
            return Err("`?` operand has no retained Result arguments".to_string());
        };
        let target_error = target.get(1).ok_or_else(propagate_incomplete)?;
        let ok = members
            .variant(SYM_TYPE_RESULT, "Ok")
            .ok_or_else(propagate_incomplete)?;
        let err = members
            .variant(SYM_TYPE_RESULT, "Err")
            .ok_or_else(propagate_incomplete)?;
        let value_field = members
            .field(SYM_TYPE_RESULT, "Ok::value")
            .ok_or_else(propagate_incomplete)?;
        let error_field = members
            .field(SYM_TYPE_RESULT, "Err::error")
            .ok_or_else(propagate_incomplete)?;
        let bound = self.binding("value", span, value.clone())?;
        let error_binding = self.binding("error", span, source_error.clone())?;
        let error = AbstractExpr {
            ty: source_error.clone(),
            kind: AbstractExprKind::Binding(error_binding.identity),
            span: span.clone(),
        };
        let error = if target_error == source_error {
            error
        } else {
            Self::converted_error(error, target_error, span)?
        };
        let failure_value = AbstractExpr {
            ty: self.return_type.clone(),
            kind: AbstractExprKind::StructLiteral {
                fields: vec![("error".to_string(), error)],
            },
            span: span.clone(),
        };
        Ok(propagate_arms(
            (
                AbstractMatchPattern::Variant {
                    identity: ok,
                    bindings: vec![(value_field, bound.clone())],
                },
                bound,
            ),
            AbstractMatchPattern::Variant {
                identity: err,
                bindings: vec![(error_field, error_binding)],
            },
            failure_value,
            span,
        ))
    }

    /// `Target::from(error)`: the conversion `?` applies to an error whose type is not the enclosing function's
    /// (metel-core#1770). It is the call an explicit `E2::from(error)` is: the target's static `from`, a function
    /// item, taking the bound error by value. A type-parameter target has no declaration of its own: the
    /// conversion is `From::from` reached through the bound the typechecker proved (`E: From<E1>`), with the
    /// same contract, so the error is still taken by value (metel-core#2431).
    fn converted_error(
        error: AbstractExpr,
        target: &AbstractType,
        span: &Span,
    ) -> Result<AbstractExpr, String> {
        use crate::data::types::{CallMultiplicity, CallMutation, UseMultiplicity};
        let unsupported = || "`?` error conversion contracts are not yet retained".to_string();
        let owner = match target {
            AbstractType::Named { identity, .. } => identity.get().ok_or_else(unsupported)?,
            AbstractType::Parameter(_) => crate::identity::symbols::SYM_ASPECT_FROM,
            _ => return Err(unsupported()),
        };
        let signature = AbstractType::Function {
            parameters: vec![error.ty.clone()],
            result: Box::new(target.clone()),
            call: CallMultiplicity::Many,
            usage: UseMultiplicity::Copy,
            mutation: CallMutation::Reading,
        };
        let callee = AbstractExpr {
            ty: signature.clone(),
            kind: AbstractExprKind::StaticMember {
                owner,
                member: "from".to_string(),
            },
            span: span.clone(),
        };
        Ok(AbstractExpr {
            ty: target.clone(),
            kind: AbstractExprKind::Call(AbstractCall {
                order: CallOrder::CalleeFirst,
                callee: Box::new(callee),
                signature,
                arguments: vec![AbstractArgument {
                    value: error,
                    mode: AbstractPassingMode::Value,
                }],
                auto_dereference: false,
            }),
            span: span.clone(),
        })
    }

    fn finish_expression(
        &self,
        mut ty: AbstractType,
        kind: AbstractExprKind,
        span: &Span,
    ) -> Result<AbstractExpr, String> {
        if let AbstractExprKind::Closure(closure) = &kind {
            // The type the typechecker kept for the literal does not carry a `once` inferred from its body
            // (the unifier leaves the capability alone while a type variable is in it): the value does.
            if closure.call == crate::data::types::CallMultiplicity::Once
                && let AbstractType::Function { call, .. } = &mut ty
            {
                *call = crate::data::types::CallMultiplicity::Once;
            }
            ty = AbstractType::Closure {
                signature: Box::new(ty),
                owned_captures: closure
                    .captures
                    .iter()
                    .filter(|capture| {
                        matches!(
                            capture.mode,
                            AbstractCaptureMode::Owned
                                | AbstractCaptureMode::Clone
                                | AbstractCaptureMode::ImplicitCopy,
                        )
                    })
                    .map(|capture| capture.ty.clone())
                    .collect(),
            };
        }
        if let Some(refined) = self.retain_aggregate_closures(&ty, &kind)? {
            ty = refined;
        }
        Ok(AbstractExpr {
            ty,
            kind,
            span: span.clone(),
        })
    }

    /// An aggregate literal that holds a closure: its type, from the typechecker, writes the closure as a
    /// function type, which has lost the captures the closure owns, so whether the aggregate is `Copy` could
    /// not be decided. The closure's own contract (`AbstractType::Closure`, its owned captures) is put back at
    /// the position that holds it: a tuple item, a record field, an array element, or the type argument a struct
    /// field's declared type carries, however deeply nested (metel-core#1960, #1982). Where several elements
    /// share one type (the elements of an array, two fields of one parameter's type), the contract is the
    /// conjunction: the owned captures of each, so the aggregate is `Copy` only when every capture is. `None`
    /// when no element holds a closure.
    fn retain_aggregate_closures(
        &self,
        ty: &AbstractType,
        kind: &AbstractExprKind,
    ) -> Result<Option<AbstractType>, String> {
        let holds = |value: &AbstractExpr| holds_closure(&value.ty);
        let unsupported =
            || "aggregate closure ownership contracts are not yet retained".to_string();
        match kind {
            AbstractExprKind::RecordLiteral { fields, .. }
                if fields.iter().any(|(_, value)| holds(value)) =>
            {
                let AbstractType::Record(types) = ty else {
                    return Err(unsupported());
                };
                Ok(Some(AbstractType::Record(
                    types
                        .iter()
                        .map(|(name, ty)| {
                            let replaced = fields
                                .iter()
                                .find(|(field, value)| field == name && holds(value))
                                .map(|(_, value)| value.ty.clone());
                            (name.clone(), replaced.unwrap_or_else(|| ty.clone()))
                        })
                        .collect(),
                )))
            }
            AbstractExprKind::Array(items) if items.iter().any(holds) => {
                let merged = items
                    .iter()
                    .try_fold(None, |merged: Option<AbstractType>, item| {
                        merge_contracts(merged, &item.ty)
                    })?
                    .ok_or_else(unsupported)?;
                Ok(Some(with_element(ty, merged).ok_or_else(unsupported)?))
            }
            AbstractExprKind::RepeatArray { value, .. } if holds(value) => Ok(Some(
                with_element(ty, value.ty.clone()).ok_or_else(unsupported)?,
            )),
            AbstractExprKind::StructLiteral { fields }
                if fields.iter().any(|(_, value)| holds(value)) =>
            {
                let AbstractType::Named {
                    name,
                    arguments,
                    identity,
                } = ty
                else {
                    return Err(unsupported());
                };
                let id = identity.get().ok_or_else(unsupported)?;
                let (templates, params) = self
                    .construction_templates(id, fields)
                    .ok_or_else(unsupported)?;
                let mut bound: Vec<Option<AbstractType>> = vec![None; params.len()];
                for (field, value) in fields.iter().filter(|(_, value)| holds(value)) {
                    let template = templates
                        .iter()
                        .find(|entry| &entry.name == field)
                        .ok_or_else(unsupported)?;
                    bind_template(&template.ty, &value.ty, params, &mut bound)?;
                }
                let mut refined = arguments.clone();
                for (position, replacement) in bound.into_iter().enumerate() {
                    if let (Some(replacement), Some(slot)) =
                        (replacement, refined.get_mut(position))
                    {
                        *slot = replacement;
                    }
                }
                Ok(Some(AbstractType::Named {
                    name: name.clone(),
                    arguments: refined,
                    identity: identity.clone(),
                }))
            }
            _ => Ok(None),
        }
    }

    /// The declared fields and type parameters of what a struct literal builds: the struct `id`, or the one variant
    /// of the enum `id` whose fields are exactly the literal's (metel-core#2307). `None` when neither is retained or
    /// more than one variant has those fields. A struct without type parameters has no parameter entry: its fields'
    /// declared types are the contracts.
    fn construction_templates(
        &self,
        id: crate::identity::symbols::SymbolId,
        fields: &[(String, AbstractExpr)],
    ) -> Option<(
        &[super::super::super::type_engine::FieldEntry],
        &[crate::pipeline::type_checking::TypeVar],
    )> {
        if let Some(templates) = self.registry.struct_fields_by_id(id) {
            let params = self
                .registry
                .struct_type_params_by_id(id)
                .map_or(&[][..], Vec::as_slice);
            return Some((templates, params));
        }
        let info = self.registry.enum_info_by_id(id)?;
        let mut matching = info.variants.iter().filter(|variant| {
            variant.fields.len() == fields.len()
                && fields
                    .iter()
                    .all(|(name, _)| variant.fields.iter().any(|field| &field.name == name))
        });
        let variant = matching.next()?;
        if matching.next().is_some() {
            return None;
        }
        Some((&variant.fields, &info.type_params))
    }

    fn items(&self, items: &[Expr]) -> Result<Vec<AbstractExpr>, String> {
        items.iter().map(|item| self.expression(item)).collect()
    }

    fn numeric_cast(
        &self,
        expression: &Expr,
        result: &AbstractType,
    ) -> Result<AbstractExprKind, String> {
        let operand = self.expression(expression)?;
        let (AbstractType::Concrete(source), AbstractType::Concrete(target)) =
            (&operand.ty, result)
        else {
            return Err("cast dispatch and ownership contracts are not yet retained".to_string());
        };
        if !source.is_numeric() || !target.is_numeric() {
            return Err("cast dispatch and ownership contracts are not yet retained".to_string());
        }
        Ok(AbstractExprKind::NumericCast(Box::new(operand)))
    }

    fn operator(
        &self,
        expression: &Expr,
        result: &AbstractType,
    ) -> Result<AbstractExprKind, String> {
        match expression {
            Expr::BinOp(left, operator, right, _) => {
                self.binary_operator(left, operator, right, result)
            }
            Expr::UnaryOp(operator @ (UnaryOp::Neg | UnaryOp::Not), operand, _) => {
                let operand = self.expression(operand)?;
                let legal = match (&operand.ty, operator) {
                    (AbstractType::Concrete(ty), UnaryOp::Neg) => ty.is_numeric(),
                    (AbstractType::Concrete(crate::data::types::Type::Boolean), UnaryOp::Not) => {
                        true
                    }
                    _ => false,
                };
                if !legal || &operand.ty != result {
                    return Err("unary operator legality facts are not yet retained".to_string());
                }
                Ok(AbstractExprKind::Unary {
                    operator: operator.clone(),
                    operand: Box::new(operand),
                })
            }
            _ => Err(
                "expression selection/control-flow facts are not yet retained in abstract bodies"
                    .to_string(),
            ),
        }
    }

    // arch-implements: ["arch.move-check.requirement-9"]
    fn binary_operator(
        &self,
        left: &Expr,
        operator: &crate::data::ast::BinOp,
        right: &Expr,
        result: &AbstractType,
    ) -> Result<AbstractExprKind, String> {
        use crate::data::ast::BinOp;
        use crate::data::types::Type;
        let left = self.expression(left)?;
        let right = self.expression(right)?;
        let (AbstractType::Concrete(left_type), AbstractType::Concrete(right_type)) =
            (&left.ty, &right.ty)
        else {
            // Arithmetic and ordering operators on a *declared* type parameter are
            // rejected during inference (RFC-0173 D5), so a shared parameter operand
            // here is an inferred signature variable. Operand agreement constrains
            // it, and each instantiation re-checks operator legality; the operation
            // only observes its operands, so no sample type is needed.
            let inferred_operand = matches!(
                (&left.ty, &right.ty),
                (AbstractType::Parameter(left), AbstractType::Parameter(right)) if left == right
            ) && matches!(
                operator,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
            );
            let result_agrees = match operator {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    result == &left.ty
                }
                _ => *result == AbstractType::Concrete(Type::Boolean),
            };
            if !inferred_operand || !result_agrees {
                return Err("abstract operator selection facts are not yet retained".to_string());
            }
            return Ok(AbstractExprKind::Binary {
                operator: operator.clone(),
                left: Box::new(left),
                right: Box::new(right),
            });
        };
        // Only built-in selections established by the solved operand types are
        // retained here. A parameter must not acquire an operator from a sample.
        let legal = left_type == right_type
            && match operator {
                BinOp::Add => left_type.is_numeric() || *left_type == Type::Str,
                BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => left_type.is_numeric(),
                BinOp::Eq | BinOp::Ne => {
                    left_type.is_numeric()
                        || matches!(left_type, Type::Str | Type::Char | Type::Boolean)
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    left_type.is_numeric() || matches!(left_type, Type::Str | Type::Char)
                }
                BinOp::And | BinOp::Or => *left_type == Type::Boolean,
                BinOp::Range | BinOp::RangeInclusive => *left_type == Type::I64,
            };
        let result_agrees = match operator {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => result == &left.ty,
            BinOp::Range | BinOp::RangeInclusive => {
                matches!(result, AbstractType::Named { name, arguments, .. } if name == "Range" && arguments == &[AbstractType::Concrete(Type::I64)])
            }
            _ => *result == AbstractType::Concrete(Type::Boolean),
        };
        if !legal || !result_agrees {
            return Err("binary operator legality facts are not yet retained".to_string());
        }
        Ok(AbstractExprKind::Binary {
            operator: operator.clone(),
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    fn record_literal(
        &self,
        fields: &[(String, Expr)],
        spread: Option<&(Box<Expr>, usize, Span)>,
    ) -> Result<AbstractExprKind, String> {
        Ok(AbstractExprKind::RecordLiteral {
            fields: self.named_items(fields)?,
            spread: spread
                .map(|(value, position, _)| {
                    self.expression(value)
                        .map(|value| (Box::new(value), *position))
                })
                .transpose()?,
        })
    }

    fn call_or_construction(
        &self,
        callee: &Expr,
        args: &[Expr],
        span: &Span,
        ty: AbstractType,
        input_first: bool,
    ) -> Result<AbstractExpr, String> {
        if let Some(fields) = self.construction_call(callee, args, span, &ty)? {
            let kind = self.struct_literal(&fields, &ty)?;
            return self.finish_expression(ty, kind, span);
        }
        let (kind, retained) = self.call_expression(callee, args, span, &ty, input_first)?;
        self.finish_expression(retained.unwrap_or(ty), kind, span)
    }

    /// RFC-0248's two forms: a defaults prologue's test of whether a parameter received an argument,
    /// whose operand borrows the parameter for the test only, and an argument left to its default,
    /// which moves and borrows nothing at the call.
    fn default_parameter_form(&self, expression: &Expr) -> Result<AbstractExprKind, String> {
        Ok(match expression {
            Expr::ParamAbsent { operand, .. } => AbstractExprKind::Unary {
                operator: UnaryOp::Absent,
                operand: Box::new(self.expression(operand)?),
            },
            _ => AbstractExprKind::Literal(crate::data::ast::Literal::Unit),
        })
    }

    /// A call `e(args)` that inference checked as the method call of a callable aspect
    /// (metel-core#2136), frozen as that method call.
    fn callable_call(
        &self,
        callee: &Expr,
        method: &str,
        args: &[Expr],
        span: &Span,
        ty: AbstractType,
    ) -> Result<AbstractExpr, String> {
        let row = crate::pipeline::type_checking::callable_call::row(callee, args, span);
        self.method_or_length(callee, method, std::slice::from_ref(&row), span, ty, false)
    }

    fn method_or_length(
        &self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
        span: &Span,
        ty: AbstractType,
        input_first: bool,
    ) -> Result<AbstractExpr, String> {
        if self.facts.definition_array_length(span) {
            let kind = AbstractExprKind::ArrayLength(Box::new(self.expression(receiver)?));
            return self.finish_expression(ty, kind, span);
        }
        let (kind, retained) =
            self.method_expression(receiver, method, args, span, &ty, input_first)?;
        self.finish_expression(retained.unwrap_or(ty), kind, span)
    }

    /// A call that constructs a struct or enum variant (RFC-0100, metel-core#2199/#2201) as the brace
    /// literal it is equivalent to, its arguments bound to fields exactly as inference bound them.
    /// Inference retains a callable contract for every real call and none for a construction, so a
    /// call without one whose type is a nominal struct or enum is a construction. `None` otherwise.
    fn construction_call(
        &self,
        callee: &Expr,
        args: &[Expr],
        span: &Span,
        ty: &AbstractType,
    ) -> Result<Option<Vec<(String, Expr)>>, String> {
        use super::super::super::construction_call::{CalleeShape, callee_shape};
        use super::super::super::keyword_binding::{ConstructionFields, construction_fields};
        if self.facts.definition_call_types().get(span).is_some() {
            return Ok(None);
        }
        let identity = match ty {
            AbstractType::Named { identity, .. }
            | AbstractType::Concrete(crate::data::types::Type::Named(_, _, identity)) => identity.0,
            _ => None,
        };
        let Some(id) = identity else {
            return Ok(None);
        };
        // The constructed type is read off the call's own solved type; the callee only names the
        // variant, in whichever shape path normalization left it.
        let shape = callee_shape(callee);
        let (name, field_names): (&str, Vec<String>) =
            if let Some(fields) = self.registry.raw_struct_env().get(&id) {
                let name = match shape {
                    Some(CalleeShape::Name { name, .. }) => name,
                    _ => "",
                };
                (
                    name,
                    fields.iter().map(|field| field.name.clone()).collect(),
                )
            } else if let Some(
                CalleeShape::Name { name: variant, .. }
                | CalleeShape::Member {
                    member: variant, ..
                }
                | CalleeShape::UnitVariant { variant, .. },
            ) = shape
                && let Some(info) = self.registry.enum_info_by_id(id)
                && let Some(found) = info.variants.iter().find(|v| v.name == variant)
            {
                (
                    variant,
                    found
                        .fields
                        .iter()
                        .map(|field| field.name.clone())
                        .collect(),
                )
            } else {
                return Ok(None);
            };
        construction_fields(
            name,
            &ConstructionFields::Declared(&field_names),
            args,
            span,
        )
        .map(Some)
        .map_err(|error| error.to_string())
    }

    fn struct_literal(
        &self,
        fields: &[(String, Expr)],
        ty: &AbstractType,
    ) -> Result<AbstractExprKind, String> {
        let mut fields = self.named_items(fields)?;
        for (name, value) in &mut fields {
            if let AbstractExprKind::Closure(closure) = &mut value.kind {
                closure.used_once |= self.is_once_field(ty, name);
            }
        }
        Ok(AbstractExprKind::StructLiteral { fields })
    }

    /// Whether the field `name` of the constructed type `ty` is declared as a `once` function, in
    /// every variant that has it.
    fn is_once_field(&self, ty: &AbstractType, name: &str) -> bool {
        let AbstractType::Named { identity, .. } = ty else {
            return false;
        };
        let Some(id) = identity.0 else {
            return false;
        };
        let of_struct = self
            .registry
            .raw_struct_env()
            .get(&id)
            .into_iter()
            .flatten();
        let of_variants = self
            .registry
            .enum_info_by_id(id)
            .into_iter()
            .flat_map(|info| info.variants.iter().flat_map(|variant| &variant.fields));
        let mut declared = of_struct
            .chain(of_variants)
            .filter(|field| field.name == name)
            .peekable();
        declared.peek().is_some()
            && declared.all(|field| {
                matches!(
                    field.ty,
                    InferType::Fun(_, _, crate::data::types::CallMultiplicity::Once, ..)
                )
            })
    }

    fn named_items(&self, items: &[(String, Expr)]) -> Result<Vec<(String, AbstractExpr)>, String> {
        items
            .iter()
            .map(|(name, value)| Ok((name.clone(), self.expression(value)?)))
            .collect()
    }

    fn record_projection(
        &self,
        path_span: &Span,
        fields: &[String],
    ) -> Result<AbstractExprKind, String> {
        let inferred = self
            .facts
            .definition_expression_types()
            .get(path_span)
            .ok_or("record projection source has no solved type fact")?;
        let source = AbstractExpr {
            ty: self
                .types
                .freeze(inferred)
                .map_err(|error| error.to_string())?,
            kind: AbstractExprKind::Binding(
                self.identity
                    .binding_spans
                    .get(path_span)
                    .ok_or("record projection source has no frozen binding identity")?,
            ),
            span: path_span.clone(),
        };
        Ok(AbstractExprKind::RecordProjection {
            source: Box::new(source),
            fields: fields.to_vec(),
        })
    }

    fn assignment(
        &self,
        target: &AssignTarget,
        operator: &AssignOp,
        value: &Expr,
    ) -> Result<AbstractExprKind, String> {
        let target_span = assignment_target_span(target);
        let target_type = self
            .facts
            .definition_expression_types()
            .get(target_span)
            .ok_or("assignment target has no solved type fact")?;
        let target_type = self
            .types
            .freeze(target_type)
            .map_err(|error| error.to_string())?;
        if !matches!(operator, AssignOp::Assign)
            && !matches!(&target_type, AbstractType::Concrete(ty) if ty.is_numeric())
        {
            return Err("compound assignment operator contract is not yet retained".to_string());
        }
        let FrozenAssignmentPlace {
            binding: target,
            projections,
            selection,
            inputs,
        } = self.assignment_place(target, target_span, &target_type)?;
        let held = self.closure_types.borrow().get(&target).cloned();
        let previous = self.assigning.replace(Some(target));
        let value = self.expression(value);
        *self.assigning.borrow_mut() = previous;
        let mut value = value?;
        if let Some(held) = held {
            // A closure stored in a closure-holding binding, or at a position of an aggregate that holds one: its
            // contract joins the contract the binding, or that position, already has (metel-core#2011).
            let unsupported =
                || "closure reassignment ownership contracts are not yet retained".to_string();
            if !matches!(operator, AssignOp::Assign) {
                return Err(unsupported());
            }
            let slot = type_at(&held, &projections).ok_or_else(unsupported)?;
            if holds_closure(&slot) {
                let assigned = closure_contract(&value.ty)
                    .filter(|_| matches!(slot, AbstractType::Closure { .. }))
                    .ok_or_else(unsupported)?;
                let widened = replace_at(&held, &projections, &assigned).ok_or_else(unsupported)?;
                let merged = match self.reassigned.borrow().get(&target) {
                    Some(previous) => merge_shape(previous, &widened).ok_or_else(unsupported)?,
                    None => widened,
                };
                self.reassigned.borrow_mut().insert(target, merged);
                value = Self::coerce_callable(value, &target_type).map_err(|_| unsupported())?;
            }
        }
        // A closure stored in a slot of a written function type (a field, an element, a tuple item) goes in as the
        // slot's move-only type (RFC-0166); its own contract stays with the closure-holding binding, if any.
        if value.ty != target_type && value.ty != AbstractType::Never {
            value = Self::coerce_callable(value, &target_type)
                .map_err(|_| "assignment storage contract is not yet retained".to_string())?;
        }
        if value.ty != target_type && value.ty != AbstractType::Never {
            return Err("assignment storage contract is not yet retained".to_string());
        }
        Ok(AbstractExprKind::Assign {
            operator: operator.clone(),
            target,
            projections,
            target_type,
            selection,
            inputs,
            value: Box::new(value),
        })
    }

    fn assignment_place(
        &self,
        target: &AssignTarget,
        target_span: &Span,
        target_type: &AbstractType,
    ) -> Result<FrozenAssignmentPlace, String> {
        match target {
            AssignTarget::Ident(_, span) => Ok(FrozenAssignmentPlace {
                binding: self
                    .identity
                    .binding_spans
                    .get(span)
                    .ok_or("assignment target has no frozen binding identity")?,
                projections: Vec::new(),
                selection: None,
                inputs: Vec::new(),
            }),
            AssignTarget::FieldAccess { object, field, .. } => {
                let object = self.expression(object)?;
                let mut place = object
                    .place()
                    .ok_or("field assignment base is not a retained place")?;
                let (base, dereferences) = peel_references(&object.ty);
                place
                    .projections
                    .extend(std::iter::repeat_n(Projection::Deref, dereferences));
                let selection =
                    self.assignment_field_selection(base, field, target_span, target_type)?;
                let field_id = match &selection {
                    AbstractFieldSelection::Nominal { field, .. } => Some(*field),
                    AbstractFieldSelection::Structural { .. }
                    | AbstractFieldSelection::Granted { .. } => None,
                };
                place
                    .projections
                    .push(Projection::field_with_id(field.clone(), field_id));
                let inputs = Self::assignment_inputs(&object)?;
                Ok(FrozenAssignmentPlace {
                    binding: place.binding,
                    projections: place.projections,
                    selection: Some(selection),
                    inputs,
                })
            }
            AssignTarget::Deref { object, .. } => {
                let object = self.expression(object)?;
                let mut place = object
                    .place()
                    .ok_or("dereference assignment base is not a retained place")?;
                place.projections.push(Projection::Deref);
                let inputs = Self::assignment_inputs(&object)?;
                Ok(FrozenAssignmentPlace {
                    binding: place.binding,
                    projections: place.projections,
                    selection: None,
                    inputs,
                })
            }
            AssignTarget::Index { object, index, .. } => {
                let indexed = AbstractExpr {
                    ty: target_type.clone(),
                    kind: self.index(object, index, target_type)?.0,
                    span: target_span.clone(),
                };
                let place = indexed
                    .place()
                    .ok_or("indexed assignment base is not a retained place")?;
                let inputs = Self::assignment_inputs(&indexed)?;
                Ok(FrozenAssignmentPlace {
                    binding: place.binding,
                    projections: place.projections,
                    selection: None,
                    inputs,
                })
            }
        }
    }

    fn assignment_inputs(expression: &AbstractExpr) -> Result<Vec<AbstractExpr>, String> {
        match &expression.kind {
            AbstractExprKind::Binding(_) => Ok(Vec::new()),
            AbstractExprKind::Index { object, index, .. } => {
                let mut inputs = Self::assignment_inputs(object)?;
                inputs.push(index.as_ref().clone());
                Ok(inputs)
            }
            AbstractExprKind::Dereference(object)
            | AbstractExprKind::FieldAccess { object, .. } => Self::assignment_inputs(object),
            _ => Err("assignment input operations are not retained".to_string()),
        }
    }

    fn assignment_field_selection(
        &self,
        base: &AbstractType,
        label: &str,
        span: &Span,
        field_type: &AbstractType,
    ) -> Result<AbstractFieldSelection, String> {
        if let Some(field) = self.facts.definition_nominal_fields().get(span) {
            return Ok(AbstractFieldSelection::Nominal {
                label: label.to_string(),
                field: *field,
            });
        }
        // Assigning a field that a move took out of a structural value reinitialises it and widens the value's row
        // back (RFC-0137 slice 2): the narrowed row no longer lists the label, the assignment's own type does.
        if matches!(base, AbstractType::Record(fields) | AbstractType::Residual { fields, .. }
            if !fields.iter().any(|(name, _)| name == label))
        {
            return Ok(AbstractFieldSelection::Structural {
                label: label.to_string(),
            });
        }
        // A field that holds a closure is written through with its contract (metel-core#2011).
        let held = match base {
            AbstractType::Record(fields) => fields
                .iter()
                .find(|(name, _)| name == label)
                .map(|(_, field)| field)
                .filter(|field| holds_closure(field) && erase_contracts(field) == *field_type),
            _ => None,
        };
        self.field_selection(base, label, span, held.unwrap_or(field_type))
    }

    fn closure(
        &self,
        captures: &[crate::data::ast::CaptureSpec],
        axes: (
            crate::data::types::CallMultiplicity,
            crate::data::types::CallMutation,
        ),
        parameters: &[crate::data::ast::Param],
        body: &crate::data::ast::Block,
        ty: &AbstractType,
        span: &Span,
    ) -> Result<AbstractExprKind, String> {
        // A literal whose capability was inferred, not written, keeps the written axes in its syntax and
        // the capability the inference gave it in the facts (legality-8, legality-25).
        let (written_call, written_mutation) = axes;
        let inferred_once = self.facts.closure_is_inferred_once(span);
        let inferred_var = self.facts.closure_is_inferred_var(span);
        let (call, mutation) = if inferred_once {
            (
                crate::data::types::CallMultiplicity::Once,
                crate::data::types::CallMutation::Reading,
            )
        } else if inferred_var {
            (written_call, crate::data::types::CallMutation::Mutating)
        } else {
            (written_call, written_mutation)
        };
        let AbstractType::Function {
            parameters: parameter_types,
            result,
            call: inferred_call,
            mutation: inferred_mutation,
            ..
        } = ty
        else {
            return Err("closure has no retained function type".to_string());
        };
        let inferred = inferred_once || inferred_var;
        if parameter_types.len() != parameters.len()
            || (!inferred && (*inferred_call != call || *inferred_mutation != mutation))
        {
            return Err("closure syntax disagrees with its retained function type".to_string());
        }
        let implicit_captures = if captures.is_empty() {
            self.facts
                .definition_implicit_captures(span)
                .ok_or("implicit closure captures have no retained entry facts")?
                .iter()
                .map(|capture| {
                    self.capture_entry(
                        &capture.name,
                        &capture.span,
                        AbstractCaptureMode::ImplicitCopy,
                        &capture.ty,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            Vec::new()
        };
        let parameters = parameters
            .iter()
            .zip(parameter_types)
            .map(|(parameter, ty)| self.binding(&parameter.name, &parameter.span, ty.clone()))
            .collect::<Result<_, _>>()?;
        let mut captures: Vec<_> = captures
            .iter()
            .map(|capture| self.capture(capture))
            .collect::<Result<_, _>>()?;
        captures.extend(implicit_captures);
        let nested = BodyFreezer {
            types: self.types.clone(),
            facts: self.facts,
            signature: self.signature,
            identity: self.identity,
            return_type: result,
            binding_names: self.binding_names,
            closure_types: self.closure_types,
            declared_closure_types: self.declared_closure_types,
            assigning: self.assigning,
            reassigned: self.reassigned,
            widened: self.widened,
            loop_results: RefCell::new(Vec::new()),
            variant_siblings: RefCell::new(HashMap::new()),
            registry: self.registry,
            nominal_ownership: self.nominal_ownership,
            non_exhaustive: self.non_exhaustive,
        };
        let mut body = nested.block(body)?;
        nested.check_branch_type(&mut body, result)?;
        Ok(AbstractExprKind::Closure(AbstractClosure {
            captures,
            call,
            used_once: false,
            mutation,
            parameters,
            body,
        }))
    }

    fn capture(&self, capture: &crate::data::ast::CaptureSpec) -> Result<AbstractCapture, String> {
        let (name, span, mode) = match capture {
            crate::data::ast::CaptureSpec::Owned { name, span } => {
                (name, span, AbstractCaptureMode::Owned)
            }
            crate::data::ast::CaptureSpec::SharedRef { name, span } => {
                (name, span, AbstractCaptureMode::SharedReference)
            }
            crate::data::ast::CaptureSpec::MutRef { name, span } => {
                (name, span, AbstractCaptureMode::MutableReference)
            }
            crate::data::ast::CaptureSpec::Clone { name, span } => {
                (name, span, AbstractCaptureMode::Clone)
            }
            // RFC-0273: the initializer is an expression of the enclosing scope, frozen where the closure is.
            crate::data::ast::CaptureSpec::Init { name, value, span } => {
                let value = self.expression(value)?;
                let binding = self
                    .identity
                    .binding_spans
                    .get(span)
                    .ok_or("closure capture has no frozen binding identity")?;
                return Ok(AbstractCapture {
                    binding,
                    name: name.clone(),
                    span: span.clone(),
                    mode: AbstractCaptureMode::Owned,
                    ty: value.ty.clone(),
                    init: Some(Box::new(value)),
                });
            }
        };
        self.capture_entry(
            name,
            span,
            mode,
            self.facts
                .definition_capture_type(span)
                .ok_or("closure capture has no retained entry type")?,
        )
    }

    fn capture_entry(
        &self,
        name: &str,
        span: &Span,
        mode: AbstractCaptureMode,
        ty: &crate::pipeline::type_checking::type_engine::InferType,
    ) -> Result<AbstractCapture, String> {
        let binding = self
            .identity
            .binding_spans
            .get(span)
            .ok_or("closure capture has no frozen binding identity")?;
        // A closure that captures the binding it is being assigned to moves the old value in. The old value's
        // contract is the declared one: the widened contract already holds this assignment's own result, so
        // reading it here would grow it on every rebuild (metel-core#2010).
        let ty = if *self.assigning.borrow() == Some(binding) {
            self.declared_closure_types.borrow().get(&binding).cloned()
        } else {
            self.closure_types.borrow().get(&binding).cloned()
        }
        .map_or_else(
            || self.types.freeze(ty).map_err(|error| error.to_string()),
            Ok,
        )?;
        Ok(AbstractCapture {
            binding,
            name: name.to_string(),
            span: span.clone(),
            mode,
            ty,
            init: None,
        })
    }

    fn return_expr(&self, ret: &crate::data::ast::ReturnExpr) -> Result<AbstractExprKind, String> {
        let value = ret
            .value
            .as_deref()
            .map(|value| {
                self.coerce_boundary(self.expression(value)?, self.return_type, &ret.span)
                    .map(Box::new)
            })
            .transpose()?;
        if let Some(value) = &value {
            Self::check_value_type(&value.ty, self.return_type)?;
        }
        Ok(AbstractExprKind::Return(value))
    }

    fn control_flow(
        &self,
        expression: &Expr,
        ty: &AbstractType,
    ) -> Result<AbstractExprKind, String> {
        match expression {
            Expr::Return(ret) => self.return_expr(ret),
            Expr::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => self.conditional(condition, then_branch, else_branch.as_ref(), ty),
            Expr::Loop { body, .. } => {
                Ok(AbstractExprKind::Loop(self.loop_block(body, ty.clone())?))
            }
            Expr::Break(exit) => {
                let mut value = exit
                    .value
                    .as_deref()
                    .map(|value| self.expression(value).map(Box::new))
                    .transpose()?;
                let results = self.loop_results.borrow();
                let result = results
                    .last()
                    .ok_or("break has no retained enclosing loop result")?;
                if let Some(source) = value.take() {
                    value = Some(Box::new(self.coerce_boundary(*source, result, &exit.span)?));
                }
                let unit = AbstractType::unit();
                Self::check_value_type(value.as_ref().map_or(&unit, |value| &value.ty), result)?;
                Ok(AbstractExprKind::Break(value))
            }
            Expr::Continue(_) => Ok(AbstractExprKind::Continue),
            _ => Err("unsupported abstract control-flow expression".to_string()),
        }
    }

    fn index(
        &self,
        object: &Expr,
        index: &Expr,
        ty: &AbstractType,
    ) -> Result<(AbstractExprKind, Option<AbstractType>), String> {
        let object = self.expression(object)?;
        let mut retained_index = self.expression(index)?;
        // Construction applies the u64 expectation to an unsuffixed literal,
        // not to an arbitrary i64 expression. Retain that same contextual
        // literal contract without changing the solved type of any binding.
        if matches!(index, Expr::Literal(crate::data::ast::Literal::Int(value), _) if *value >= 0) {
            retained_index.ty = AbstractType::Concrete(crate::data::types::Type::U64);
        }
        if retained_index.ty != AbstractType::Concrete(crate::data::types::Type::U64) {
            return Err("array index coercion facts are not yet retained".to_string());
        }
        let (base, auto_dereferences) = peel_references(&object.ty);
        let item = match base {
            AbstractType::SizedArray(_, 0)
                if matches!(
                    index,
                    Expr::Literal(
                        crate::data::ast::Literal::Int(_)
                            | crate::data::ast::Literal::SizedInt { .. },
                        _
                    )
                ) =>
            {
                return Err("empty array index validation is not yet retained".to_string());
            }
            AbstractType::Array(item) | AbstractType::SizedArray(item, _) => item,
            _ => return Err("array index has no retained array shape".to_string()),
        };
        // An element that holds a closure keeps its contract; the typechecker writes it as a function type.
        let retained = if holds_closure(item) && erase_contracts(item) == *ty {
            Some(item.as_ref().clone())
        } else {
            Self::check_value_type(item, ty)?;
            None
        };
        Ok((
            AbstractExprKind::Index {
                object: Box::new(object),
                index: Box::new(retained_index),
                auto_dereferences,
            },
            retained,
        ))
    }

    fn conditional(
        &self,
        condition: &Expr,
        then_branch: &crate::data::ast::Block,
        else_branch: Option<&crate::data::ast::Block>,
        ty: &AbstractType,
    ) -> Result<AbstractExprKind, String> {
        let mut then_branch = self.block(then_branch)?;
        let mut else_branch = else_branch.map(|block| self.block(block)).transpose()?;
        self.check_branch_type(&mut then_branch, ty)?;
        if let Some(branch) = &mut else_branch {
            self.check_branch_type(branch, ty)?;
        }
        Ok(AbstractExprKind::If {
            condition: Box::new(self.expression(condition)?),
            then_branch,
            else_branch,
        })
    }

    /// A call and, when a closure passed through a generic parameter comes back, its type with the contract it
    /// had (metel-core#2000).
    fn call_expression(
        &self,
        callee: &Expr,
        args: &[Expr],
        span: &Span,
        ty: &AbstractType,
        input_first: bool,
    ) -> Result<(AbstractExprKind, Option<AbstractType>), String> {
        let (args, written_order) = self.positional_call_arguments(callee, args, span)?;
        let (mut call, supplied) = self.call(callee, &args, span, ty)?;
        if input_first {
            call.order = CallOrder::Pipeline(written_order);
        }
        let retained = self.retained_call_result(span, &supplied);
        Ok((AbstractExprKind::Call(call), retained))
    }

    fn call(
        &self,
        callee: &Expr,
        args: &[Expr],
        span: &Span,
        result: &AbstractType,
    ) -> Result<(AbstractCall, Vec<AbstractType>), String> {
        let contract = self
            .facts
            .definition_call_types()
            .get(span)
            .ok_or("call selection contract is not retained")?;
        let signature = self
            .types
            .freeze(contract)
            .map_err(|error| error.to_string())?;
        let AbstractType::Function {
            parameters,
            result: returned,
            ..
        } = &signature
        else {
            return Err("call has no retained callable contract".to_string());
        };
        Self::check_value_type(returned, result)?;
        if parameters.len() != args.len() {
            return Err("call argument count disagrees with its retained contract".to_string());
        }
        let mut supplied = Vec::with_capacity(args.len());
        let arguments = args
            .iter()
            .zip(parameters)
            .map(|(arg, parameter)| {
                let value = self.expression(arg)?;
                supplied.push(value.ty.clone());
                let value = Self::coerce_call_argument(value, parameter)?;
                let mode = match parameter {
                    AbstractType::Reference(_) => AbstractPassingMode::SharedReference,
                    AbstractType::MutReference(_) => AbstractPassingMode::MutableReference,
                    _ => AbstractPassingMode::Value,
                };
                Ok(AbstractArgument { value, mode })
            })
            .collect::<Result<_, String>>()?;
        let callee = if self
            .facts
            .definition_expression_types()
            .contains_key(callee.span())
        {
            self.expression(callee)?
        } else {
            // Named generic calls bypass ordinary expression inference. Their
            // instantiated contract belongs to this use, while lexical resolution
            // still supplies the declaration identity (including recursive calls).
            if !matches!(callee, Expr::Ident(..) | Expr::ResolvedPath { .. }) {
                return Err("call target selection is not fully retained".to_string());
            }
            let binding = self
                .identity
                .binding_spans
                .get(callee.span())
                .ok_or("call target has no frozen identity")?;
            // The contract was instantiated from the scheme of the innermost binding of the
            // callee's name, which is the binding the identity walk resolved here (a local
            // monomorphic binding shadows an outer generic in that lookup), so its ownership axes
            // are the callee's own: a nested generic function or a polymorphic local closure.
            AbstractExpr {
                ty: signature.clone(),
                kind: AbstractExprKind::Binding(binding),
                span: callee.span().clone(),
            }
        };
        let auto_dereference = matches!(
            callee.ty,
            AbstractType::Reference(_) | AbstractType::MutReference(_)
        );
        let (callable, dereferences) = peel_references(&callee.ty);
        let callable = if let AbstractType::Closure { signature, .. } = callable {
            signature.as_ref()
        } else {
            callable
        };
        let signature = Self::callee_own_capability(callable, signature);
        if dereferences > 1 || *callable != signature {
            return Err("call target coercion facts are not fully retained".to_string());
        }
        Ok((
            AbstractCall {
                order: CallOrder::CalleeFirst,
                callee: Box::new(callee),
                signature,
                arguments,
                auto_dereference,
            },
            supplied,
        ))
    }

    /// A closure inferred `once` is typed so here, while the call's contract was solved without it: the call
    /// is of the closure's own capability, which consumes it (legality-8).
    fn callee_own_capability(callable: &AbstractType, signature: AbstractType) -> AbstractType {
        use crate::data::types::CallMultiplicity;
        let (
            AbstractType::Function {
                call: CallMultiplicity::Once,
                ..
            },
            AbstractType::Function {
                call: CallMultiplicity::Many,
                ..
            },
        ) = (callable, &signature)
        else {
            return signature;
        };
        let mut held = callable.clone();
        if let AbstractType::Function { call, .. } = &mut held {
            *call = CallMultiplicity::Many;
        }
        if held == signature {
            callable.clone()
        } else {
            signature
        }
    }

    /// The type of a call to a named generic function when an argument holds a closure: the callee's declared
    /// result with each type variable that a parameter binds replaced by the type of the argument supplied
    /// there, so a closure that comes back through `T` (or an `Option<T>`, a tuple, an array of it) keeps the
    /// captures it owns (metel-core#2000). The typechecker's result type writes a closure as a function type,
    /// which would make the value move-only.
    ///
    /// `None` where the result is not tied to the arguments by the signature: a closure the callee creates
    /// has no variable of a parameter in its type, and keeps the typechecker's move-only type. `None` as well
    /// for any shape this does not follow, which is always sound (it only moves too much): a variable under a
    /// function-typed parameter (the callee may return a closure of its own), two arguments of one variable
    /// that disagree, a result position other than a tuple, array, reference or type argument.
    fn retained_call_result(
        &self,
        span: &Span,
        arguments: &[AbstractType],
    ) -> Option<AbstractType> {
        self.retain_result(self.facts.definition_call_origins().get(span)?, arguments)
    }

    /// [`Self::retained_call_result`] for a callee's unsolved instantiated contract, whichever call form it
    /// came from: the first argument of a method call is its receiver (metel-core#2013).
    fn retain_result(
        &self,
        origin: &crate::pipeline::type_checking::type_engine::InferType,
        arguments: &[AbstractType],
    ) -> Option<AbstractType> {
        use crate::pipeline::type_checking::type_engine::InferType;
        if !arguments.iter().any(holds_closure) {
            return None;
        }
        let InferType::Fun(parameters, result, ..) = origin else {
            return None;
        };
        if parameters.len() != arguments.len() {
            return None;
        }
        let mut bound = HashMap::new();
        for (parameter, argument) in parameters.iter().zip(arguments) {
            bind_call_variables(parameter, argument, &mut bound)?;
        }
        // A variable bound to a type with no closure keeps the typechecker's solved type, which also accounts
        // for any coercion the argument went through.
        bound.retain(|_, ty| holds_closure(ty));
        if bound.is_empty() {
            return None;
        }
        self.refine_call_result(result, &bound)
    }

    fn refine_call_result(
        &self,
        template: &crate::pipeline::type_checking::type_engine::InferType,
        bound: &HashMap<crate::pipeline::type_checking::TypeVar, AbstractType>,
    ) -> Option<AbstractType> {
        use crate::pipeline::type_checking::type_engine::{InferType, free_vars};
        if let InferType::Var(var) = template
            && let Some(ty) = bound.get(var)
        {
            return Some(ty.clone());
        }
        if !free_vars(template)
            .iter()
            .any(|var| bound.contains_key(var))
        {
            return self
                .types
                .freeze(&self.facts.substitution().apply(template))
                .ok();
        }
        let items = |items: &[InferType]| -> Option<Vec<AbstractType>> {
            items
                .iter()
                .map(|item| self.refine_call_result(item, bound))
                .collect()
        };
        Some(match template {
            InferType::Record(fields) => AbstractType::Record(
                fields
                    .iter()
                    .map(|(label, ty)| Some((label.clone(), self.refine_call_result(ty, bound)?)))
                    .collect::<Option<Vec<_>>>()?,
            ),
            InferType::Array(inner) => {
                AbstractType::Array(Box::new(self.refine_call_result(inner, bound)?))
            }
            InferType::SizedArray(inner, length) => {
                AbstractType::SizedArray(Box::new(self.refine_call_result(inner, bound)?), *length)
            }
            InferType::Reference(inner) => {
                AbstractType::Reference(Box::new(self.refine_call_result(inner, bound)?))
            }
            InferType::MutReference(inner) => {
                AbstractType::MutReference(Box::new(self.refine_call_result(inner, bound)?))
            }
            InferType::Named(name, arguments, identity) => AbstractType::Named {
                name: name.clone(),
                arguments: items(arguments)?,
                identity: identity.clone(),
            },
            _ => return None,
        })
    }

    fn check_branch_type(
        &self,
        block: &mut AbstractBlock,
        result: &AbstractType,
    ) -> Result<(), String> {
        // Unequal branch types may require ownership-affecting row coercions.
        // Their proof must be retained before lowering, not recovered here.
        if let Some(tail) = block.tail.take() {
            block.tail = Some(Box::new(self.coerce_boundary(
                *tail,
                result,
                &block.span,
            )?));
        }
        Ok(())
    }

    fn field(
        &self,
        object: &Expr,
        label: &str,
        span: &Span,
        ty: &AbstractType,
    ) -> Result<(AbstractExprKind, Option<AbstractType>), String> {
        let object = self.expression(object)?;
        let (base, auto_dereferences) = peel_references(&object.ty);
        // A field that holds a closure keeps its contract; the typechecker writes it as a function type.
        let retained = match base {
            AbstractType::Record(fields) => fields
                .iter()
                .find(|(name, _)| name == label)
                .map(|(_, field)| field)
                .filter(|field| holds_closure(field) && erase_contracts(field) == *ty)
                .cloned(),
            _ => None,
        };
        let selection = self.field_selection(base, label, span, retained.as_ref().unwrap_or(ty))?;
        Ok((
            AbstractExprKind::FieldAccess {
                object: Box::new(object),
                selection,
                auto_dereferences,
            },
            retained,
        ))
    }

    /// A method call and, when a closure comes back through the receiver's or an argument's type, its type
    /// with the contract it had (metel-core#2013).
    fn method_expression(
        &self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
        span: &Span,
        ty: &AbstractType,
        input_first: bool,
    ) -> Result<(AbstractExprKind, Option<AbstractType>), String> {
        let (args, written_order) =
            self.positional_method_arguments(receiver, method, args, span)?;
        let (mut call, supplied) = self.method_call(receiver, method, &args, span, ty)?;
        if input_first {
            call.order = CallOrder::Pipeline(written_order);
        }
        let retained = self
            .facts
            .definition_method_facts()
            .get(span)
            .and_then(|fact| fact.unsolved.as_ref())
            .and_then(|origin| self.retain_result(origin, &supplied));
        Ok((AbstractExprKind::MethodCall(call), retained))
    }

    fn method_call(
        &self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
        span: &Span,
        result: &AbstractType,
    ) -> Result<(AbstractMethodCall, Vec<AbstractType>), String> {
        let fact = self
            .facts
            .definition_method_facts()
            .get(span)
            .ok_or("method dispatch contract is not retained")?;
        let signature = self
            .types
            .freeze(&fact.contract)
            .map_err(|error| error.to_string())?;
        let AbstractType::Function {
            parameters,
            result: returned,
            ..
        } = &signature
        else {
            return Err("method dispatch has no retained callable contract".to_string());
        };
        let (receiver_parameter, parameters) = parameters
            .split_first()
            .ok_or("method dispatch has no receiver contract")?;
        Self::check_value_type(returned, result)?;
        if parameters.len() != args.len() {
            return Err("method argument count disagrees with its retained contract".to_string());
        }
        let receiver = self.expression(receiver)?;
        let (receiver_base, _) = peel_references(&receiver.ty);
        let mut supplied = vec![receiver_base.clone()];
        let receiver = if Self::is_array_view_coercion(receiver_base, receiver_parameter) {
            AbstractExpr {
                ty: receiver_parameter.clone(),
                span: receiver.span.clone(),
                kind: AbstractExprKind::ArrayView(Box::new(receiver)),
            }
        } else {
            // A receiver that holds a closure carries the closure's contract where the method's own type
            // writes a function type: the same value, seen at two levels of detail.
            Self::check_value_type(&erase_contracts(receiver_base), receiver_parameter)?;
            receiver
        };
        let arguments = args
            .iter()
            .zip(parameters)
            .map(|(arg, parameter)| {
                let value = self.expression(arg)?;
                supplied.push(value.ty.clone());
                let value = Self::coerce_call_argument(value, parameter)?;
                let mode = match parameter {
                    AbstractType::Reference(_) => AbstractPassingMode::SharedReference,
                    AbstractType::MutReference(_) => AbstractPassingMode::MutableReference,
                    _ => AbstractPassingMode::Value,
                };
                Ok(AbstractArgument { value, mode })
            })
            .collect::<Result<_, String>>()?;
        let receiver_mode = match fact.receiver {
            crate::data::ast::ReceiverKind::Value => AbstractReceiverMode::Value,
            crate::data::ast::ReceiverKind::Ref => AbstractReceiverMode::SharedReference,
            crate::data::ast::ReceiverKind::RefMut => AbstractReceiverMode::MutableReference,
        };
        Ok((
            AbstractMethodCall {
                order: CallOrder::CalleeFirst,
                receiver: Box::new(receiver),
                receiver_mode,
                method: method.to_string(),
                origin: fact.origin.clone(),
                signature,
                arguments,
            },
            supplied,
        ))
    }

    fn field_selection(
        &self,
        base: &AbstractType,
        label: &str,
        span: &Span,
        ty: &AbstractType,
    ) -> Result<AbstractFieldSelection, String> {
        match base {
            AbstractType::Named { .. } => {
                let field = self
                    .facts
                    .definition_nominal_fields()
                    .get(span)
                    .ok_or("nominal field selection identity is not retained")?;
                Ok(AbstractFieldSelection::Nominal {
                    label: label.to_string(),
                    field: *field,
                })
            }
            AbstractType::Record(fields) | AbstractType::Residual { fields, .. } => {
                let (_, field_ty) = fields
                    .iter()
                    .find(|(name, _)| name == label)
                    .ok_or("structural field selection is not retained")?;
                Self::check_value_type(field_ty, ty)?;
                Ok(AbstractFieldSelection::Structural {
                    label: label.to_string(),
                })
            }
            AbstractType::OpenRecord { fields, tail } => {
                if let Some((_, field_ty)) = fields.iter().find(|(name, _)| name == label) {
                    Self::check_value_type(field_ty, ty)?;
                    Ok(AbstractFieldSelection::Structural {
                        label: label.to_string(),
                    })
                } else {
                    self.field_selection(tail, label, span, ty)
                }
            }
            AbstractType::Parameter(parameter) => {
                let facts = self
                    .signature
                    .facts
                    .as_ref()
                    .ok_or("field grant facts are not retained")?;
                let equivalent =
                    crate::data::abstract_body::equal_parameter_facts(facts, *parameter);
                let field_types: Vec<_> = equivalent
                    .iter()
                    .flat_map(|fact| &fact.positive)
                    .filter_map(|bound| match bound {
                        AbstractBound::Row { fields, .. } => fields
                            .iter()
                            .find(|(name, _)| name == label)
                            .map(|(_, ty)| ty.as_ref()),
                        _ => None,
                    })
                    .collect();
                if field_types.is_empty() {
                    return Err("typed field grant is not retained".to_string());
                }
                // An unannotated row field still grants the label. Its inferred
                // type is the solved expression type above; typed row bounds
                // must additionally agree with that retained type.
                for field_ty in field_types.into_iter().flatten() {
                    Self::check_value_type(field_ty, ty)?;
                }
                Ok(AbstractFieldSelection::Granted {
                    label: label.to_string(),
                    parameter: *parameter,
                })
            }
            _ => Err("field selection contract is not fully retained".to_string()),
        }
    }

    /// A closure literal takes the capability of the slot it fills (legality-18): one that consumes its
    /// environment, put where a reusable function is asked for, is a reusable closure whose body the move
    /// check then finds consuming a capture without `once` (legality-8).
    fn take_slot_capability(value: &mut AbstractExpr, slot: &AbstractType) {
        let AbstractType::Function {
            parameters: slot_parameters,
            result: slot_result,
            call: slot_call,
            ..
        } = slot
        else {
            return;
        };
        let (AbstractExprKind::Closure(closure), AbstractType::Closure { signature, .. }) =
            (&mut value.kind, &mut value.ty)
        else {
            return;
        };
        let AbstractType::Function {
            parameters,
            result,
            call,
            ..
        } = signature.as_mut()
        else {
            return;
        };
        if parameters == slot_parameters
            && result == slot_result
            && *call == crate::data::types::CallMultiplicity::Once
            && *slot_call == crate::data::types::CallMultiplicity::Many
        {
            *call = crate::data::types::CallMultiplicity::Many;
            closure.call = crate::data::types::CallMultiplicity::Many;
        }
    }

    fn coerce_callable(
        mut value: AbstractExpr,
        result: &AbstractType,
    ) -> Result<AbstractExpr, String> {
        Self::take_slot_capability(&mut value, result);
        if value.ty == *result || value.ty == AbstractType::Never {
            return Ok(value);
        }
        let source = match &value.ty {
            AbstractType::Closure { signature, .. } => signature.as_ref(),
            other => other,
        };
        if let AbstractType::Function {
            call: expected_call,
            mutation: expected_mutation,
            ..
        } = result
            && Self::function_widens(source, result)
        {
            use crate::data::types::{CallMultiplicity, CallMutation};
            let mut value = value;
            if let AbstractExprKind::Closure(closure) = &mut value.kind {
                closure.used_once |= *expected_call == CallMultiplicity::Once;
                // A literal passed where `var` is asked for is `var` (legality-9, legality-25).
                if *expected_mutation == CallMutation::Mutating {
                    closure.mutation = CallMutation::Mutating;
                }
            }
            return Ok(AbstractExpr {
                ty: result.clone(),
                span: value.span.clone(),
                kind: AbstractExprKind::CallableView(Box::new(value)),
            });
        }
        if let (
            AbstractType::Function {
                parameters,
                result: returned,
                ..
            },
            AbstractType::Function {
                parameters: expected_parameters,
                result: expected_result,
                ..
            },
        ) = (source, result)
            && parameters == expected_parameters
            && returned == expected_result
        {
            return Err(format!(
                "{}{}:{}:this function value needs more of the capability chain (reusable, `var`, `once`) \
                 than the type it flows to allows",
                crate::data::abstract_body::CAPABILITY_MISMATCH,
                value.span.line,
                value.span.col,
            ));
        }
        // A closure held inside another value -- a struct or enum field, an array element, a record
        // field, behind `&` -- flows to the same shape with a function type in its place, as a bare
        // closure does above. The value is already built, so only its static type changes
        // (metel-core#2425, metel-core#2430).
        if Self::widens_through(&value.ty, result) {
            return Ok(AbstractExpr {
                ty: result.clone(),
                span: value.span.clone(),
                kind: AbstractExprKind::CallableView(Box::new(value)),
            });
        }
        Self::check_value_type(&value.ty, result)?;
        Ok(value)
    }

    /// `spec.functions.closures.legality-9`: a function value may be used where a less permissive one is
    /// expected -- `many` where `once`, `reading` where `var`, `Copy` where not `Copy`. Parameters and result
    /// are invariant. The widening changes only the static type, so it is recorded as a view of the value
    /// (metel-core#1690).
    fn function_widens(source: &AbstractType, target: &AbstractType) -> bool {
        use crate::data::types::{CallMultiplicity, CallMutation, UseMultiplicity};
        let (
            AbstractType::Function {
                parameters,
                result: returned,
                call,
                usage,
                mutation,
            },
            AbstractType::Function {
                parameters: expected_parameters,
                result: expected_result,
                call: expected_call,
                usage: expected_usage,
                mutation: expected_mutation,
            },
        ) = (source, target)
        else {
            return false;
        };
        let widens_call = call == expected_call
            || (*call == CallMultiplicity::Many && *expected_call == CallMultiplicity::Once);
        let widens_mutation = mutation == expected_mutation
            || (*mutation == CallMutation::Reading && *expected_mutation == CallMutation::Mutating);
        let widens_usage = usage == expected_usage
            || (*usage == UseMultiplicity::Copy && *expected_usage == UseMultiplicity::Move);
        parameters == expected_parameters
            && returned == expected_result
            && widens_call
            && widens_mutation
            && widens_usage
    }

    /// Whether `source` is `target` except where a closure or a function value stands for a function type it
    /// widens to (`function_widens`), through the type arguments of a struct or enum, array elements, record
    /// fields and shared references. An exclusive reference and an aspect object's arguments match exactly.
    fn widens_through(source: &AbstractType, target: &AbstractType) -> bool {
        if source == target || *source == AbstractType::Never {
            return true;
        }
        match (source, target) {
            (AbstractType::Closure { signature, .. }, AbstractType::Function { .. }) => {
                Self::function_widens(signature, target)
            }
            (AbstractType::Function { .. }, AbstractType::Function { .. }) => {
                Self::function_widens(source, target)
            }
            (
                AbstractType::Named {
                    arguments,
                    identity,
                    ..
                },
                AbstractType::Named {
                    arguments: expected,
                    identity: expected_identity,
                    ..
                },
            ) => {
                identity == expected_identity
                    && arguments.len() == expected.len()
                    && arguments
                        .iter()
                        .zip(expected)
                        .all(|(source, target)| Self::widens_through(source, target))
            }
            (AbstractType::SizedArray(item, length), AbstractType::SizedArray(expected, size)) => {
                length == size && Self::widens_through(item, expected)
            }
            (AbstractType::Array(item), AbstractType::Array(expected))
            | (AbstractType::Reference(item), AbstractType::Reference(expected)) => {
                Self::widens_through(item, expected)
            }
            (AbstractType::Record(fields), AbstractType::Record(expected)) => {
                fields.len() == expected.len()
                    && fields
                        .iter()
                        .zip(expected)
                        .all(|((label, source), (name, target))| {
                            label == name && Self::widens_through(source, target)
                        })
            }
            _ => false,
        }
    }

    fn coerce_boundary(
        &self,
        value: AbstractExpr,
        target: &AbstractType,
        span: &Span,
    ) -> Result<AbstractExpr, String> {
        if value.ty == *target || value.ty == AbstractType::Never {
            return Ok(value);
        }
        let value = Self::coerce_array_literal_elements(value, target)?;
        if value.ty == *target {
            return Ok(value);
        }
        if let (
            AbstractExprKind::RecordLiteral {
                fields,
                spread: None,
            },
            AbstractType::Record(target_fields),
        ) = (&value.kind, target)
            && fields.len() == target_fields.len()
            && fields
                .iter()
                .zip(target_fields)
                .all(|((label, _), (target_label, _))| label == target_label)
        {
            let fields = fields
                .iter()
                .cloned()
                .zip(target_fields)
                .map(|((label, item), (_, target))| {
                    Ok((label, self.coerce_boundary(item, target, span)?))
                })
                .collect::<Result<Vec<_>, String>>()?;
            return Ok(AbstractExpr {
                ty: target.clone(),
                span: value.span,
                kind: AbstractExprKind::RecordLiteral {
                    fields,
                    spread: None,
                },
            });
        }
        if matches!(target, AbstractType::OpenRecord { fields, tail } if fields.is_empty() && tail.as_ref() == &value.ty)
        {
            return Ok(AbstractExpr {
                ty: target.clone(),
                span: value.span.clone(),
                kind: AbstractExprKind::RowView(Box::new(value)),
            });
        }
        if !matches!(
            value.ty,
            AbstractType::Reference(_)
                | AbstractType::MutReference(_)
                | AbstractType::SizedArray(_, _)
        ) {
            return Self::coerce_callable(value, target);
        }
        let mut retained = false;
        for (source, destination) in self
            .facts
            .definition_value_boundaries(span)
            .iter()
            .chain(self.facts.definition_value_boundaries(&value.span))
        {
            let source = self
                .types
                .freeze(source)
                .map_err(|error| error.to_string())?;
            let destination = self
                .types
                .freeze(destination)
                .map_err(|error| error.to_string())?;
            retained |= source == value.ty && destination == *target;
        }
        if retained {
            let shared_view = matches!((&value.ty, target), (AbstractType::MutReference(source), AbstractType::Reference(destination)) if source == destination);
            let array_view = Self::is_array_view_coercion(&value.ty, target);
            if shared_view || array_view {
                let span = value.span.clone();
                let value = Box::new(value);
                let kind = if shared_view {
                    AbstractExprKind::SharedReferenceView(value)
                } else {
                    AbstractExprKind::ArrayView(value)
                };
                return Ok(AbstractExpr {
                    ty: target.clone(),
                    span,
                    kind,
                });
            }
        }
        Self::coerce_callable(value, target)
    }

    /// An array literal that flows to an array of a written function type (`[fun(): (); 1]`, `[once fun(): ()]`,
    /// RFC-0232 rule 5): each element flows to that function type as it would to a parameter, so a literal takes the
    /// slot's capability, and the literal is typed with it at its own length (metel-core#2306). The `[T; N]` to `[T]`
    /// view, where one is needed, is left to the caller. Any other value is returned unchanged.
    fn coerce_array_literal_elements(
        value: AbstractExpr,
        target: &AbstractType,
    ) -> Result<AbstractExpr, String> {
        let (AbstractType::Array(element) | AbstractType::SizedArray(element, _)) = target else {
            return Ok(value);
        };
        let (AbstractExprKind::Array(_), AbstractType::SizedArray(_, length)) =
            (&value.kind, &value.ty)
        else {
            return Ok(value);
        };
        if !matches!(element.as_ref(), AbstractType::Function { .. }) {
            return Ok(value);
        }
        let length = *length;
        let AbstractExprKind::Array(items) = value.kind else {
            return Ok(value);
        };
        let items = items
            .into_iter()
            .map(|item| Self::coerce_callable(item, element))
            .collect::<Result<_, _>>()?;
        Ok(AbstractExpr {
            ty: AbstractType::SizedArray(element.clone(), length),
            span: value.span,
            kind: AbstractExprKind::Array(items),
        })
    }

    fn is_array_view_coercion(source: &AbstractType, target: &AbstractType) -> bool {
        matches!((source, target),
            (AbstractType::SizedArray(source, length), AbstractType::Array(destination))
                if source == destination || (*length == 0 && **source == AbstractType::Never))
    }

    fn coerce_call_argument(
        value: AbstractExpr,
        parameter: &AbstractType,
    ) -> Result<AbstractExpr, String> {
        let value = Self::coerce_array_literal_elements(value, parameter)?;
        // The selected call's frozen signature supplies the expected type;
        // borrowing does not require or invent Copy for the owner's elements.
        if Self::is_array_view_coercion(&value.ty, parameter) {
            return Ok(AbstractExpr {
                ty: parameter.clone(),
                span: value.span.clone(),
                kind: AbstractExprKind::ArrayView(Box::new(value)),
            });
        }
        Self::coerce_callable(value, parameter)
    }

    fn check_value_type(value: &AbstractType, result: &AbstractType) -> Result<(), String> {
        if value != result && *value != AbstractType::Never {
            return Err(
                "branch/return coercion facts are not yet retained in abstract bodies".to_string(),
            );
        }
        Ok(())
    }
}

/// The two arms of a `?` match, success first.
type PropagateArms = Vec<(
    crate::data::abstract_body::AbstractMatchPattern,
    AbstractBlock,
)>;

/// The arguments of `ty` when it is the core enum `symbol`.
fn core_arguments(
    ty: &AbstractType,
    symbol: crate::identity::symbols::SymbolId,
) -> Option<&[AbstractType]> {
    match ty {
        AbstractType::Named {
            arguments,
            identity,
            ..
        } if identity.get() == Some(symbol) => Some(arguments.as_slice()),
        _ => None,
    }
}

fn propagate_incomplete() -> String {
    "`?` variant and field identities are not retained".to_string()
}

/// Build the arms of a `?` match: the success pattern yields the binding it introduced, the
/// failure pattern returns `failure_value` early.
fn propagate_arms(
    success: (
        crate::data::abstract_body::AbstractMatchPattern,
        AbstractBinding,
    ),
    failure: crate::data::abstract_body::AbstractMatchPattern,
    failure_value: AbstractExpr,
    span: &Span,
) -> PropagateArms {
    let (success_pattern, bound) = success;
    let value = AbstractExpr {
        ty: bound.ty.clone(),
        kind: AbstractExprKind::Binding(bound.identity),
        span: span.clone(),
    };
    let success_arm = AbstractBlock {
        statements: Vec::new(),
        tail: Some(Box::new(value)),
        span: span.clone(),
    };
    let early_return = AbstractExpr {
        ty: AbstractType::Never,
        kind: AbstractExprKind::Return(Some(Box::new(failure_value))),
        span: span.clone(),
    };
    let failure_arm = AbstractBlock {
        statements: vec![AbstractStatement::Expr(early_return)],
        tail: None,
        span: span.clone(),
    };
    vec![(success_pattern, success_arm), (failure, failure_arm)]
}

/// What the body is known to hold of a type variable its signature does not quantify: nothing. It is
/// no `Copy`, carries no bound and has no row or record kind, so the analysis treats a value of it
/// as an owned value of an unknown type, which can only make it reject more.
fn unconstrained_parameter(
    parameter: crate::data::abstract_body::AbstractParameterId,
) -> crate::data::abstract_body::AbstractParameterFacts {
    crate::data::abstract_body::AbstractParameterFacts {
        parameter,
        record_kind: false,
        row_kind: false,
        open_row_parameter: false,
        positive: Vec::new(),
        negative: Vec::new(),
        associated_equalities: Vec::new(),
        projection: None,
        projection_origins: Vec::new(),
        opaque_return: None,
        remainders: Vec::new(),
    }
}

fn peel_references(mut ty: &AbstractType) -> (&AbstractType, usize) {
    let mut depth = 0;
    while let AbstractType::Reference(inner) | AbstractType::MutReference(inner) = ty {
        ty = inner;
        depth += 1;
    }
    (ty, depth)
}

fn assignment_target_span(target: &AssignTarget) -> &Span {
    match target {
        AssignTarget::Ident(_, span)
        | AssignTarget::Deref { span, .. }
        | AssignTarget::Index { span, .. }
        | AssignTarget::FieldAccess { span, .. } => span,
    }
}

/// Whether `ty` is a closure, or holds one in a tuple item, a record field or a type argument.
fn holds_closure(ty: &AbstractType) -> bool {
    match ty {
        AbstractType::Closure { .. } => true,
        AbstractType::Record(fields) => fields.iter().any(|(_, ty)| holds_closure(ty)),
        AbstractType::Named { arguments, .. } => arguments.iter().any(holds_closure),
        AbstractType::Array(element) | AbstractType::SizedArray(element, _) => {
            holds_closure(element)
        }
        _ => false,
    }
}

/// The contract two closures of one type share: the signature they agree on and every capture either owns. A
/// function item is a closure that owns nothing: it is `Copy`, and has no capture to own (metel-core#2000).
fn merge_contracts(
    merged: Option<AbstractType>,
    next: &AbstractType,
) -> Result<Option<AbstractType>, String> {
    let unsupported = || "aggregate closure ownership contracts are not yet retained".to_string();
    // A move-only function value has an unknown capture set, so what it joins is move-only: its own type is the
    // contract, which is the typechecker's and the sound answer (metel-core#2012).
    if let AbstractType::Function {
        usage: crate::data::types::UseMultiplicity::Move,
        ..
    } = next
    {
        return Ok(Some(next.clone()));
    }
    if let Some(
        move_only @ AbstractType::Function {
            usage: crate::data::types::UseMultiplicity::Move,
            ..
        },
    ) = merged.as_ref()
    {
        return Ok(Some(move_only.clone()));
    }
    let next = closure_contract(next).ok_or_else(unsupported)?;
    let Some(merged) = merged else {
        return Ok(Some(next));
    };
    let (
        AbstractType::Closure {
            signature,
            mut owned_captures,
        },
        AbstractType::Closure {
            signature: other,
            owned_captures: more,
        },
    ) = (closure_contract(&merged).ok_or_else(unsupported)?, next)
    else {
        return Err(unsupported());
    };
    if !same_callable(&signature, &other) {
        return Err(unsupported());
    }
    owned_captures.extend(more);
    Ok(Some(AbstractType::Closure {
        signature: if matches!(merged, AbstractType::Closure { .. }) {
            signature
        } else {
            other
        },
        owned_captures,
    }))
}

/// The type at the end of a place's projections: an array element, a record field. `None` for a dereference or a
/// shape the walk does not follow.
fn type_at(
    ty: &AbstractType,
    projections: &[crate::ownership::place::Projection],
) -> Option<AbstractType> {
    use crate::ownership::place::Projection;
    let Some((first, rest)) = projections.split_first() else {
        return Some(ty.clone());
    };
    let next = match (first, ty) {
        (
            Projection::OpaqueIndex,
            AbstractType::Array(item) | AbstractType::SizedArray(item, _),
        ) => item.as_ref().clone(),
        (Projection::Field { name, .. }, AbstractType::Record(fields)) => fields
            .iter()
            .find(|(label, _)| label == name)
            .map(|(_, field)| field.clone())?,
        _ => return None,
    };
    type_at(&next, rest)
}

/// `ty` with the type at the end of `projections` replaced by `replacement`.
fn replace_at(
    ty: &AbstractType,
    projections: &[crate::ownership::place::Projection],
    replacement: &AbstractType,
) -> Option<AbstractType> {
    use crate::ownership::place::Projection;
    let Some((first, rest)) = projections.split_first() else {
        return Some(replacement.clone());
    };
    match (first, ty) {
        (Projection::OpaqueIndex, AbstractType::Array(item)) => Some(AbstractType::Array(
            Box::new(replace_at(item, rest, replacement)?),
        )),
        (Projection::OpaqueIndex, AbstractType::SizedArray(item, length)) => Some(
            AbstractType::SizedArray(Box::new(replace_at(item, rest, replacement)?), *length),
        ),
        (Projection::Field { name, .. }, AbstractType::Record(fields)) => {
            let mut fields = fields.clone();
            let field = fields.iter_mut().find(|(label, _)| label == name)?;
            field.1 = replace_at(&field.1, rest, replacement)?;
            Some(AbstractType::Record(fields))
        }
        _ => None,
    }
}

/// The conjunction of two contracts of one shape: the closure contracts at each position merged, everything else
/// equal. `None` when the shapes differ.
fn merge_shape(left: &AbstractType, right: &AbstractType) -> Option<AbstractType> {
    if left == right {
        return Some(left.clone());
    }
    match (left, right) {
        (AbstractType::Closure { .. }, AbstractType::Closure { .. }) => {
            merge_contracts(Some(left.clone()), right).ok().flatten()
        }
        (AbstractType::Array(item), AbstractType::Array(other)) => {
            Some(AbstractType::Array(Box::new(merge_shape(item, other)?)))
        }
        (AbstractType::SizedArray(item, length), AbstractType::SizedArray(other, other_length))
            if length == other_length =>
        {
            Some(AbstractType::SizedArray(
                Box::new(merge_shape(item, other)?),
                *length,
            ))
        }
        (AbstractType::Record(fields), AbstractType::Record(others))
            if fields.len() == others.len() =>
        {
            let merged = fields
                .iter()
                .zip(others)
                .map(|((label, field), (other_label, other))| {
                    (label == other_label)
                        .then(|| Some((label.clone(), merge_shape(field, other)?)))?
                })
                .collect::<Option<Vec<_>>>()?;
            Some(AbstractType::Record(merged))
        }
        _ => None,
    }
}

/// A closure's own contract, or the contract of a function item: its function type owning no capture. `None`
/// for a function type that is not `Copy`, which a function item always is.
fn closure_contract(ty: &AbstractType) -> Option<AbstractType> {
    use crate::data::types::UseMultiplicity;
    match ty {
        AbstractType::Closure { .. } => Some(ty.clone()),
        AbstractType::Function {
            usage: UseMultiplicity::Copy,
            ..
        } => Some(AbstractType::Closure {
            signature: Box::new(ty.clone()),
            owned_captures: Vec::new(),
        }),
        _ => None,
    }
}

/// Two function types that differ at most in their `usage`: the `Copy` of a closure is its captures', of a
/// function item its own, so the axis is what the contract replaces.
fn same_callable(a: &AbstractType, b: &AbstractType) -> bool {
    match (a, b) {
        (
            AbstractType::Function {
                parameters,
                result,
                call,
                mutation,
                ..
            },
            AbstractType::Function {
                parameters: other_parameters,
                result: other_result,
                call: other_call,
                mutation: other_mutation,
                ..
            },
        ) => {
            parameters == other_parameters
                && result == other_result
                && call == other_call
                && mutation == other_mutation
        }
        _ => a == b,
    }
}

/// `ty` (an array type) with its element type replaced.
fn with_element(ty: &AbstractType, element: AbstractType) -> Option<AbstractType> {
    match ty {
        AbstractType::SizedArray(_, length) => {
            Some(AbstractType::SizedArray(Box::new(element), *length))
        }
        AbstractType::Array(_) => Some(AbstractType::Array(Box::new(element))),
        _ => None,
    }
}

/// Walk a struct field's declared type against the type of the value stored in it, and record at each type
/// parameter's position the closure-holding type found there. Two fields that meet in one parameter keep the
/// conjunction of their contracts. A shape the walk does not follow, where the value holds a closure, is
/// not retained.
fn bind_template(
    template: &crate::pipeline::type_checking::type_engine::InferType,
    value: &AbstractType,
    params: &[crate::pipeline::type_checking::TypeVar],
    bound: &mut [Option<AbstractType>],
) -> Result<(), String> {
    use crate::pipeline::type_checking::type_engine::InferType;
    let unsupported = || "aggregate closure ownership contracts are not yet retained".to_string();
    if !holds_closure(value) {
        return Ok(());
    }
    // A template with no type variable has nothing to bind: the slot's declared type is the contract, and a written
    // function type is move-only (RFC-0166), whatever closure is stored in it (metel-core#2012).
    if crate::pipeline::type_checking::type_engine::free_vars(template).is_empty() {
        return Ok(());
    }
    match (template, value) {
        (InferType::Var(var), value) => {
            let position = params
                .iter()
                .position(|param| param == var)
                .ok_or_else(unsupported)?;
            let slot = bound.get_mut(position).ok_or_else(unsupported)?;
            *slot = match slot.take() {
                None => Some(value.clone()),
                Some(previous) if previous == *value => Some(previous),
                Some(previous) => merge_contracts(Some(previous), value)?,
            };
            Ok(())
        }
        (InferType::Record(templates), AbstractType::Record(values))
            if templates.len() == values.len()
                && templates
                    .iter()
                    .zip(values)
                    .all(|((template, _), (value, _))| template == value) =>
        {
            templates
                .iter()
                .zip(values)
                .try_for_each(|((_, template), (_, value))| {
                    bind_template(template, value, params, bound)
                })
        }
        (InferType::Named(_, templates, _), AbstractType::Named { arguments, .. })
            if templates.len() == arguments.len() =>
        {
            templates
                .iter()
                .zip(arguments)
                .try_for_each(|(template, value)| bind_template(template, value, params, bound))
        }
        (InferType::Array(template), AbstractType::Array(value))
        | (InferType::SizedArray(template, _), AbstractType::SizedArray(value, _))
        | (InferType::Reference(template), AbstractType::Reference(value)) => {
            bind_template(template, value, params, bound)
        }
        _ => Err(unsupported()),
    }
}

/// Bind each type variable of a callee's parameter type to the type of the argument supplied at its position.
/// Every argument of a variable takes part, not only those that hold a closure: a variable met twice keeps the
/// conjunction of two closure contracts, and an argument that is not a closure beside one that is leaves the
/// result unrelated to either. `None` for a shape that is not followed while it mentions a variable.
fn bind_call_variables(
    parameter: &crate::pipeline::type_checking::type_engine::InferType,
    argument: &AbstractType,
    bound: &mut HashMap<crate::pipeline::type_checking::TypeVar, AbstractType>,
) -> Option<()> {
    use crate::pipeline::type_checking::type_engine::{InferType, free_vars};
    match (parameter, argument) {
        (InferType::Var(var), argument) => {
            let merged = match bound.remove(var) {
                None => argument.clone(),
                Some(previous) if previous == *argument => previous,
                Some(previous) => merge_contracts(Some(previous), argument).ok()??,
            };
            bound.insert(*var, merged);
            Some(())
        }
        (InferType::Record(parameters), AbstractType::Record(arguments))
            if parameters.len() == arguments.len()
                && parameters
                    .iter()
                    .zip(arguments)
                    .all(|((parameter, _), (argument, _))| parameter == argument) =>
        {
            parameters
                .iter()
                .zip(arguments)
                .try_for_each(|((_, parameter), (_, argument))| {
                    bind_call_variables(parameter, argument, bound)
                })
        }
        (InferType::Named(_, parameters, _), AbstractType::Named { arguments, .. })
            if parameters.len() == arguments.len() =>
        {
            parameters
                .iter()
                .zip(arguments)
                .try_for_each(|(parameter, argument)| {
                    bind_call_variables(parameter, argument, bound)
                })
        }
        (InferType::Array(parameter), AbstractType::Array(argument))
        | (InferType::SizedArray(parameter, _), AbstractType::SizedArray(argument, _))
        | (InferType::Reference(parameter), AbstractType::Reference(argument))
        | (InferType::MutReference(parameter), AbstractType::MutReference(argument)) => {
            bind_call_variables(parameter, argument, bound)
        }
        // A method's receiver parameter is written `&Self` or `Self` whichever way the value is held.
        (InferType::Reference(parameter) | InferType::MutReference(parameter), argument)
            if !matches!(
                argument,
                AbstractType::Reference(_) | AbstractType::MutReference(_)
            ) =>
        {
            bind_call_variables(parameter, argument, bound)
        }
        (
            parameter @ (InferType::Named(..) | InferType::Record(_) | InferType::Array(_)),
            AbstractType::Reference(argument) | AbstractType::MutReference(argument),
        ) => bind_call_variables(parameter, argument, bound),
        (parameter, _) => free_vars(parameter).is_empty().then_some(()),
    }
}

/// `ty` with every closure's ownership contract replaced by its function type: the typechecker's view.
fn erase_contracts(ty: &AbstractType) -> AbstractType {
    let all = |items: &[AbstractType]| items.iter().map(erase_contracts).collect();
    match ty {
        AbstractType::Closure { signature, .. } => erase_contracts(signature),
        AbstractType::Record(fields) => AbstractType::Record(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), erase_contracts(ty)))
                .collect(),
        ),
        AbstractType::Array(inner) => AbstractType::Array(Box::new(erase_contracts(inner))),
        AbstractType::SizedArray(inner, length) => {
            AbstractType::SizedArray(Box::new(erase_contracts(inner)), *length)
        }
        AbstractType::Reference(inner) => AbstractType::Reference(Box::new(erase_contracts(inner))),
        AbstractType::MutReference(inner) => {
            AbstractType::MutReference(Box::new(erase_contracts(inner)))
        }
        AbstractType::Named {
            name,
            arguments,
            identity,
        } => AbstractType::Named {
            name: name.clone(),
            arguments: all(arguments),
            identity: identity.clone(),
        },
        other => other.clone(),
    }
}

/// The rows of a match whose first column holds a record pattern, with that column replaced by one column per
/// label any row names (metel-core#2090). A label a row's record pattern binds, discards or leaves to `..`, and
/// every label of a row that is irrefutable there, becomes a wildcard; a nested `.label: pattern` keeps its
/// sub-pattern.
fn split_record_column<'p>(
    rows: &[Vec<&'p crate::data::abstract_body::AbstractMatchPattern>],
) -> Vec<Vec<&'p crate::data::abstract_body::AbstractMatchPattern>> {
    use crate::data::abstract_body::AbstractMatchPattern;
    static WILDCARD: AbstractMatchPattern = AbstractMatchPattern::Wildcard;
    let mut labels: Vec<&str> = Vec::new();
    for row in rows {
        if let AbstractMatchPattern::Record(record) = row[0] {
            for field in record
                .bindings
                .iter()
                .chain(&record.discarded)
                .chain(record.nested.iter().map(|(field, _)| field))
            {
                if !labels.contains(&field.name.as_str()) {
                    labels.push(&field.name);
                }
            }
        }
    }
    rows.iter()
        .map(|row| {
            let mut next: Vec<&AbstractMatchPattern> = labels
                .iter()
                .map(|label| match row[0] {
                    AbstractMatchPattern::Record(record) => record
                        .nested
                        .iter()
                        .find(|(field, _)| field.name == *label)
                        .map_or(&WILDCARD, |(_, sub)| sub),
                    _ => &WILDCARD,
                })
                .collect();
            next.extend_from_slice(&row[1..]);
            next
        })
        .collect()
}
