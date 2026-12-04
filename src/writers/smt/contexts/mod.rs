// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::HashSet;

use crate::{
    hacks,
    types::{Type, TypeKind, UserDefinedType},
    writers::smt::{exprs::SmtExpr, names},
};

pub struct GlobalContext;

impl GlobalContext {
    pub fn smt_latest_gamestate() -> SmtExpr {
        ("select", names::var_globalstate_name()).into()
    }
}

mod equivalence;
pub(crate) mod game_defs;
mod game_inst;
mod oracle;
mod pkg_inst;

pub use equivalence::EquivalenceContext;
pub(crate) use equivalence::{game_invariant_claim_name, package_invariant_claim_name};
pub use game_inst::GameInstanceContext;
pub use oracle::OracleContext;
pub use pkg_inst::PackageInstanceContext;

/// The sort declarations that every proof needs: a `Bits_*` sort for each bit length and a sort
/// for each type parameter in `types`, in the order of their first use there, then the
/// `Maybe`, `ReturnValue`, `TupleN`, `Empty` and `SampleId` helpers.
fn emit_base_declarations(types: impl IntoIterator<Item = Type>) -> Vec<SmtExpr> {
    #[derive(Default)]
    struct Sorts {
        seen: HashSet<String>,
        bits_suffixes: Vec<String>,
        user_defined: Vec<String>,
    }

    impl Sorts {
        fn add_type(&mut self, ty: &Type) {
            match ty.kind() {
                TypeKind::Bits(count_spec) => {
                    let suffix = count_spec.resolved_suffix();
                    // dedupe on the sort name: two count specs can resolve to the same suffix
                    if self.seen.insert(format!("Bits_{suffix}")) {
                        self.bits_suffixes.push(suffix);
                    }
                }
                TypeKind::List(inner_ty) | TypeKind::Set(inner_ty) | TypeKind::Maybe(inner_ty) => {
                    self.add_type(inner_ty)
                }
                TypeKind::Fn(arg_tys, return_ty) => {
                    arg_tys.iter().for_each(|ty| self.add_type(ty));
                    self.add_type(return_ty);
                }
                TypeKind::Table(index_ty, value_ty) => {
                    self.add_type(index_ty);
                    self.add_type(value_ty);
                }
                TypeKind::Tuple(inner_tys) => inner_tys.iter().for_each(|ty| self.add_type(ty)),
                // a call record is declared as a datatype of its own
                TypeKind::UserDefined(UserDefinedType::CallRecord(_)) => {}
                TypeKind::UserDefined(name) => {
                    if self.seen.insert(name.to_string()) {
                        self.user_defined.push(name.to_string());
                    }
                }
                _ => {}
            }
        }
    }

    let mut sorts = Sorts::default();
    for ty in types {
        sorts.add_type(&ty);
    }

    let mut base_declarations: Vec<SmtExpr> = vec![("set-logic", "ALL").into()];
    base_declarations.extend(
        sorts
            .bits_suffixes
            .into_iter()
            .flat_map(hacks::BitsDeclaration),
    );
    base_declarations.extend(
        sorts
            .user_defined
            .into_iter()
            .map(|name| -> SmtExpr { ("declare-sort", name, 0).into() }),
    );
    base_declarations.extend(hacks::MaybeDeclaration);
    base_declarations.push(hacks::ReturnValueDeclaration.into());
    base_declarations.extend(hacks::TuplesDeclaration(0..32));
    base_declarations.extend(hacks::EmptyDeclaration);
    base_declarations.push(hacks::SampleIdDeclaration.into());

    base_declarations
}
