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
/// `Maybe`, `ReturnValue`, `TupleN`, `Empty` and `SampleId` helpers. If a sort is a free type
/// parameter of a one-sided check, the declarations also turn on finite model finding.
fn emit_base_declarations(types: impl IntoIterator<Item = Type>) -> Vec<SmtExpr> {
    #[derive(Default)]
    struct Sorts {
        seen: HashSet<String>,
        bits_suffixes: Vec<String>,
        user_defined: Vec<String>,
        /// A free type parameter of a one-sided check is among the sorts.
        has_free_sort: bool,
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
                    self.has_free_sort |= matches!(name, UserDefinedType::FreeTypeParameter(_));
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
    if sorts.has_free_sort {
        // A free sort has no fixed size. Without finite model finding, cvc5 answers `unknown`
        // where a model with a small sort exists, so a wrong invariant has no counterexample.
        // An `unsat` answer stays a proof for every size (ADR 0026).
        base_declarations.push(("set-option", ":finite-model-find", "true").into());
    }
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

#[cfg(test)]
mod base_declaration_tests {
    use super::*;

    /// The first `n` declarations, each on one line.
    fn first(decls: &[SmtExpr], n: usize) -> Vec<String> {
        decls
            .iter()
            .take(n)
            .map(|e| {
                e.to_string()
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .collect()
    }

    #[test]
    fn a_free_type_parameter_is_a_sort_with_finite_model_finding() {
        let free = Type::free_type_parameter("C", "Domain");
        let decls = emit_base_declarations([Type::table(free, Type::integer())]);
        assert_eq!(
            first(&decls, 3),
            [
                "(set-logic ALL)",
                "(set-option :finite-model-find true)",
                "(declare-sort TypeParam_C_Domain 0)",
            ]
        );
    }

    #[test]
    fn an_instance_type_parameter_has_no_solver_option() {
        let bound = Type::user_defined(UserDefinedType::Game("T".to_string()));
        let decls = emit_base_declarations([bound]);
        assert_eq!(first(&decls, 2), ["(set-logic ALL)", "(declare-sort T 0)"]);
    }

    /// An equivalence binds each type parameter, so its SMT has no free sort and no option
    /// (story SE 39: the equivalence SMT does not change).
    #[test]
    fn an_equivalence_of_bound_instances_has_no_free_sort() {
        use crate::{
            gamehops::GameHop,
            project::Project as _,
            transforms::{theorem_transforms::EquivalenceTransform, TheoremTransform as _},
        };
        const PROJECT: &str = "test-projects/test-game-state-type-params";
        let files = crate::project::DirectoryFiles::load(std::path::Path::new(PROJECT)).unwrap();
        let project =
            crate::project::DirectoryProject::load(std::path::PathBuf::from(PROJECT), &files)
                .unwrap();
        let theorem = project.get_theorem("Thm").unwrap();
        let (theorem, auxs) = EquivalenceTransform.transform_theorem(theorem).unwrap();
        let GameHop::Equivalence(eq) = &theorem.game_hops[0] else {
            panic!("game hop 0 is an equivalence")
        };
        let eqctx = EquivalenceContext::new(eq, &theorem, &auxs);
        let text: String = eqctx
            .emit_base_declarations()
            .iter()
            .map(|e| e.to_string())
            .collect();
        assert!(!text.contains("finite-model-find"), "{text}");
        assert!(!text.contains("TypeParam_"), "{text}");
    }
}
