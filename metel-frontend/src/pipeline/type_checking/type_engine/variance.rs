//! Which type arguments may be weakened from `&var T` to `&T` (metel-core#2337).
//!
//! A value of a generic type may be read at a weaker type argument only where the definition holds that
//! parameter by value. A parameter in a function's parameter runs the other way, and one under `&var` is
//! written through, so neither may be weakened.

use std::collections::HashSet;

use super::{InferType, TypeDefinitionRegistry, TypeVar, free_vars};
use crate::data::types::NominalId;
use crate::identity::symbols::SymbolId;

impl TypeDefinitionRegistry {
    /// Whether argument `index` of this struct or enum may be weakened: every field uses the parameter by
    /// value. `false` for a type this cannot answer for.
    pub(super) fn type_argument_is_covariant(
        &self,
        current_module: &[String],
        name: &str,
        id: &NominalId,
        index: usize,
    ) -> bool {
        id.0.or_else(|| self.resolve_type_id(current_module, name))
            .is_some_and(|id| {
                self.parameter_is_covariant(current_module, id, index, &mut HashSet::new())
            })
    }

    fn parameter_is_covariant(
        &self,
        current_module: &[String],
        id: SymbolId,
        index: usize,
        assumed: &mut HashSet<(SymbolId, usize)>,
    ) -> bool {
        // A recursive type holds its parameter by value unless some other use says otherwise.
        if !assumed.insert((id, index)) {
            return true;
        }
        let (params, fields): (&[TypeVar], Vec<&InferType>) = if let (Some(params), Some(fields)) = (
            self.struct_type_params_by_id(id),
            self.struct_fields_by_id(id),
        ) {
            (params, fields.iter().map(|field| &field.ty).collect())
        } else if let Some(info) = self.enum_env.get(&id) {
            (
                &info.type_params,
                info.variants
                    .iter()
                    .flat_map(|variant| variant.fields.iter().map(|field| &field.ty))
                    .collect(),
            )
        } else {
            return false;
        };
        let Some(&param) = params.get(index) else {
            return false;
        };
        fields.into_iter().all(|ty| {
            // A variable that is no parameter of the type stands for something computed from one, such as an
            // associated type, whose use is not visible here.
            free_vars(ty).iter().all(|var| params.contains(var))
                && self.holds_by_value(current_module, ty, param, assumed)
        })
    }

    fn holds_by_value(
        &self,
        current_module: &[String],
        ty: &InferType,
        param: TypeVar,
        assumed: &mut HashSet<(SymbolId, usize)>,
    ) -> bool {
        if !free_vars(ty).contains(&param) {
            return true;
        }
        match ty {
            InferType::Var(_) => true,
            InferType::Reference(inner)
            | InferType::Array(inner)
            | InferType::SizedArray(inner, _)
            | InferType::RowView(inner) => {
                self.holds_by_value(current_module, inner, param, assumed)
            }
            InferType::Record(fields) => fields
                .iter()
                .all(|(_, ty)| self.holds_by_value(current_module, ty, param, assumed)),
            InferType::RowExtend { fields, tail } => {
                fields
                    .iter()
                    .all(|(_, ty)| self.holds_by_value(current_module, ty, param, assumed))
                    && self.holds_by_value(current_module, tail, param, assumed)
            }
            InferType::Fun(params, ret, ..) => {
                params.iter().all(|ty| !free_vars(ty).contains(&param))
                    && self.holds_by_value(current_module, ret, param, assumed)
            }
            InferType::Named(name, args, id) => {
                let Some(id) = id.0.or_else(|| self.resolve_type_id(current_module, name)) else {
                    return false;
                };
                args.iter().enumerate().all(|(index, arg)| {
                    !free_vars(arg).contains(&param)
                        || (self.parameter_is_covariant(current_module, id, index, assumed)
                            && self.holds_by_value(current_module, arg, param, assumed))
                })
            }
            InferType::MutReference(_)
            | InferType::Dyn { .. }
            | InferType::Residual { .. }
            | InferType::Concrete(_)
            | InferType::Never => false,
        }
    }
}
