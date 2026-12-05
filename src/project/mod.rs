// SPDX-License-Identifier: MIT OR Apache-2.0

/**
 *  project is the high-level structure of sspverif.
 *
 *  here we assemble all the users' packages, assumptions, game hops and equivalence theorems.
 *  we also facilitate individual theorem steps here, and provide an interface for doing the whole theorem.
 *
 */
use std::path::PathBuf;

use error::Result;

use crate::parser::ast::Identifier;
use crate::{
    game_invariant,
    gamehops::{equivalence::EquivalenceSmtDriver, GameHop},
    package::{Composition, Package},
    package_invariant::{
        self, PackageInvariantContext, PackageInvariantSmtDriver, UI_SECTION_NAME,
    },
    theorem::Theorem,
    transforms::{theorem_transforms::EquivalenceTransform, TheoremTransform, Transformation},
    util::smtsolver::SmtSolverBackend,
    writers::smt::contexts::EquivalenceContext,
};

use crate::ui::{indicatif::IndicatifTheoremUI, TheoremUI};

mod consts;
mod load;

#[cfg(feature = "zipfile")]
pub mod zipfile;
#[cfg(feature = "zipfile")]
pub use zipfile::{ZipFiles, ZipProject};

pub mod directory;
pub use directory::{DirectoryFiles, DirectoryProject};

pub mod error;

/// The equivalence of an equivalence or hybrid hop; `None` for a reduction or a conjecture.
fn hop_equivalence<'a>(
    game_hop: &'a GameHop<'_>,
) -> Option<&'a crate::gamehops::equivalence::Equivalence> {
    match game_hop {
        GameHop::Equivalence(eq) => Some(eq),
        GameHop::Hybrid(hybrid) => Some(hybrid.equivalence()),
        GameHop::Reduction(_) | GameHop::Conjecture(_) => None,
    }
}

pub trait Project {
    fn get_root_dir(&self) -> PathBuf;

    fn theorems(&self) -> impl Iterator<Item = &str>;
    fn packages(&self) -> impl Iterator<Item = &str>;
    fn games(&self) -> impl Iterator<Item = &str>;

    fn get_theorem(&self, name: &str) -> Option<&Theorem<'_>>;
    fn get_game(&self, name: &str) -> Option<&Composition>;
    fn get_package(&self, name: &str) -> Option<&Package>;

    fn read_input_file(&self, extension: &str) -> std::io::Result<String>;

    fn proofsteps(&self) -> Result<()> {
        let mut theorem_keys: Vec<_> = self.theorems().collect();
        theorem_keys.sort();

        for theorem_key in theorem_keys.into_iter() {
            let theorem = self.get_theorem(theorem_key).unwrap();
            let max_width_left = theorem
                .game_hops
                .iter()
                .map(GameHop::left_game_instance_name)
                .map(str::len)
                .max()
                .unwrap_or(0);

            println!("{theorem_key}:");
            for (i, game_hop) in theorem.game_hops.iter().enumerate() {
                match game_hop {
                    GameHop::Equivalence(eq) => {
                        let left_name = eq.left_name();
                        let right_name = eq.right_name();
                        let spaces = " ".repeat(max_width_left - left_name.len());
                        println!("{i}: Equivalence {left_name}{spaces} == {right_name}");
                    }
                    GameHop::Reduction(red) => {
                        println!(
                            "{i}: Reduction   {} ~= {} using {}",
                            red.left().construction_game_instance_name().as_str(),
                            red.right().construction_game_instance_name().as_str(),
                            red.assumption_name()
                        );
                    }
                    GameHop::Conjecture(conj) => {
                        println!(
                            "{i}: Conjecture   {} ~= {}",
                            conj.left_name().as_str(),
                            conj.right_name().as_str()
                        );
                    }
                    GameHop::Hybrid(hybrid) => {
                        let hybrid_name = hybrid.hybrid_name().as_str();
                        println!("hybrid: {hybrid_name}");
                    }
                }
            }
        }
        Ok(())
    }

    /// The compositions of the game instances of the equivalence and hybrid hops that a run of
    /// `req_theorem` (all theorems when `None`) and `req_proofstep` selects, sorted and each once.
    /// These hops assume the invariants of these compositions (ADR 0031).
    fn hop_compositions(
        &self,
        req_theorem: &Option<String>,
        req_proofstep: Option<usize>,
    ) -> Vec<String> {
        let mut names: Vec<String> = self
            .theorems()
            .filter(|key| req_theorem.as_deref().is_none_or(|req| req == *key))
            .filter_map(|key| self.get_theorem(key))
            .flat_map(|theorem| {
                theorem
                    .game_hops
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| req_proofstep.is_none_or(|req| *i == req))
                    .filter_map(|(_, game_hop)| hop_equivalence(game_hop))
                    .flat_map(|eq| [eq.left_name(), eq.right_name()])
                    .filter_map(|name| theorem.find_game_instance(name))
                    .map(|inst| inst.game_name().to_string())
            })
            .collect();
        names.sort();
        names.dedup();
        names
    }

    /// Before the hops of a run: with `check`, plain `domino prove --game C` for each of
    /// `compositions` that has an invariant (ADR 0031 points 2 and 3); the first failed
    /// composition stops the run. Without `check`, prints the line of
    /// [`game_invariant::unchecked_line`] when the hops assume an invariant.
    fn check_hop_invariants(
        &self,
        backend: &(impl SmtSolverBackend + Sync),
        compositions: &[String],
        check: bool,
        transcript: bool,
        parallel: usize,
        invariant_start: bool,
    ) -> Result<()>
    where
        Self: Sized + Sync,
    {
        let (with_invariants, count) =
            game_invariant::compositions_with_invariants(self, compositions)?;
        if !check {
            if let Some(line) = game_invariant::unchecked_line(count, &with_invariants) {
                println!("{line}");
            }
            return Ok(());
        }
        for composition in &with_invariants {
            let scope = game_invariant::GameScope::new(composition, None);
            let req = game_invariant::GameRequest {
                scope: &scope,
                oracle: None,
                invariant_start,
                claim: None,
                transcript,
                parallel,
            };
            game_invariant::prove_game(self, backend, &req)?;
        }
        Ok(())
    }

    /// Proves the invariants of the given packages, as one section of the UI.
    fn prove_package_invariants<UI: TheoremUI + Send>(
        &self,
        ui: &mut UI,
        backend: &(impl SmtSolverBackend + Sync),
        transcript: bool,
        parallel: usize,
        pkg_names: &[&str],
        req_oracle: &Option<String>,
        req_claim: Option<&str>,
        invariant_start: bool,
    ) -> Result<()>
    where
        Self: Sized + Sync,
    {
        if pkg_names.is_empty() {
            return Ok(());
        }

        ui.start_theorem(UI_SECTION_NAME, pkg_names.len().try_into().unwrap());

        for pkg_name in pkg_names {
            let pkg = self.get_package(pkg_name).unwrap();

            ui.start_proofstep(UI_SECTION_NAME, pkg_name);

            let ctx = PackageInvariantContext::new(pkg, self)?;
            let driver = PackageInvariantSmtDriver::new(
                &ctx,
                self,
                backend,
                transcript,
                req_oracle.as_deref(),
                req_claim,
                parallel,
                invariant_start,
            );
            driver.verify(ui)?;

            ui.finish_proofstep(UI_SECTION_NAME, pkg_name);
        }

        ui.finish_theorem(UI_SECTION_NAME);

        Ok(())
    }

    /// Proves the invariant of a single package, without proving anything else.
    ///
    /// This is what `domino prove --package <name>` does. `req_claim` (`--claim`) is a
    /// wildcard on the declared names of the package's invariants.
    fn prove_package(
        &self,
        backend: &(impl SmtSolverBackend + Sync),
        transcript: bool,
        parallel: usize,
        pkg_name: &str,
        req_oracle: &Option<String>,
        req_claim: Option<&str>,
        invariant_start: bool,
    ) -> Result<()>
    where
        Self: Sized + Sync,
    {
        if self.get_package(pkg_name).is_none() {
            let mut known_pkg_names: Vec<String> = self.packages().map(str::to_string).collect();
            known_pkg_names.sort();

            return Err(package_invariant::error::Error::UnknownPackage {
                pkg_name: pkg_name.to_string(),
                known_pkg_names,
            }
            .into());
        }

        let mut ui = IndicatifTheoremUI::new(1);

        self.prove_package_invariants(
            &mut ui,
            backend,
            transcript,
            parallel,
            &[pkg_name],
            req_oracle,
            req_claim,
            invariant_start,
        )
    }

    /// Proves the selected theorems. A theorem run (no `req_proofstep`, `req_oracle`,
    /// `req_claim` or `injective_randmap`) and a run with `check_invariants` first check the
    /// invariants of each composition of the selected equivalence and hybrid hops with plain
    /// `--game C`; any other run assumes them and says so (ADR 0031). Each equivalence assumes
    /// the package, game and subgame invariants and proves only its own claims.
    #[allow(clippy::too_many_arguments)]
    fn prove(
        &self,
        backend: &(impl SmtSolverBackend + Sync),
        transcript: bool,
        parallel: usize,
        req_theorem: &Option<String>,
        req_proofstep: Option<usize>,
        req_oracle: &Option<String>,
        req_claim: &Option<String>,
        invariant_start: bool,
        injective_randmap: bool,
        check_invariants: bool,
    ) -> Result<()>
    where
        Self: Sized + Sync,
    {
        let theorem_run = req_proofstep.is_none()
            && req_oracle.is_none()
            && req_claim.is_none()
            && !injective_randmap;
        self.check_hop_invariants(
            backend,
            &self.hop_compositions(req_theorem, req_proofstep),
            theorem_run || check_invariants,
            transcript,
            parallel,
            invariant_start,
        )?;

        let mut theorem_keys: Vec<_> = self.theorems().collect();
        theorem_keys.sort();
        let mut ui = IndicatifTheoremUI::new(theorem_keys.len().try_into().unwrap());

        for theorem_key in theorem_keys.into_iter() {
            let theorem = self.get_theorem(theorem_key).unwrap();
            ui.start_theorem(&theorem.name, theorem.game_hops.len().try_into().unwrap());
            if req_theorem.as_deref().is_some_and(|req| req != theorem_key) {
                ui.finish_theorem(&theorem.name);
                continue;
            }

            for (i, game_hop) in theorem.game_hops.iter().enumerate() {
                let hop_name = format!("{game_hop}");
                ui.start_proofstep(&theorem.name, &hop_name);
                if req_proofstep.is_none_or(|req| req == i) {
                    match hop_equivalence(game_hop) {
                        Some(eq) => {
                            let (theorem, auxs) =
                                EquivalenceTransform.transform_theorem(theorem)?;
                            let mut eqctx = EquivalenceContext::new(eq, &theorem, &auxs);
                            eqctx.load_invariants(self)?;
                            EquivalenceSmtDriver::new(
                                &eqctx,
                                self,
                                backend,
                                transcript,
                                req_oracle.as_deref(),
                                req_claim.as_deref(),
                                parallel,
                                invariant_start,
                                injective_randmap,
                            )
                            .verify(&mut ui)?;
                        }
                        None => ui.proofstep_is_reduction(&theorem.name, &hop_name),
                    }
                }
                ui.finish_proofstep(&theorem.name, &hop_name);
            }

            ui.finish_theorem(&theorem.name);
        }

        Ok(())
    }

    fn latex(&self, backend: &Option<impl SmtSolverBackend>) -> Result<()> {
        let mut path = self.get_root_dir();
        path.push("_build/latex/");
        std::fs::create_dir_all(&path)?;

        for name in self.games() {
            let game = self.get_game(name).unwrap();
            let (transformed, _) = crate::transforms::samplify::Transformation(game)
                .transform()
                .unwrap();
            let (transformed, _) = crate::transforms::resolveoracles::Transformation(&transformed)
                .transform()
                .unwrap();
            crate::writers::tex::writer::tex_write_composition_graph_file(
                backend,
                &transformed,
                name,
                path.as_path(),
            )?;
            for lossy in [true, false] {
                crate::writers::tex::writer::tex_write_composition(
                    lossy,
                    &transformed,
                    name,
                    path.as_path(),
                )?;
            }
        }

        for name in self.theorems() {
            let theorem = self.get_theorem(name).unwrap();
            for lossy in [true, false] {
                crate::writers::tex::tex_write_theorem(
                    backend,
                    lossy,
                    theorem,
                    name,
                    path.as_path(),
                )?;
            }
        }

        Ok(())
    }

    /// The transcript file for one claim group of a package invariant proof.
    fn get_package_invariant_smt_file(
        &self,
        pkg_name: &str,
        claim_group_name: &str,
    ) -> Result<std::fs::File> {
        let mut path = self.get_root_dir();

        path.push("_build/code_pkg/");
        path.push(pkg_name);
        std::fs::create_dir_all(&path)?;

        path.push(format!("{claim_group_name}.smt2"));
        let f = std::fs::OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(true)
            .open(path)?;

        Ok(f)
    }

    /// The transcript file for one claim of a game invariant proof (`domino prove --game`).
    fn get_game_invariant_smt_file(
        &self,
        composition: &str,
        claim_name: &str,
    ) -> Result<std::fs::File> {
        let mut path = self.get_root_dir();

        path.push("_build/code_game/");
        path.push(composition);
        std::fs::create_dir_all(&path)?;

        path.push(format!("{claim_name}.smt2"));
        let f = std::fs::OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(true)
            .open(path)?;

        Ok(f)
    }

    fn get_smt_file(
        &self,
        theorem_name: &str,
        left_game_name: &str,
        right_game_name: &str,
        claim_group_name: &str,
        claim_name: &str,
    ) -> Result<std::fs::File> {
        let mut path = self.get_root_dir();

        path.push("_build/code_eq/");
        path.push(theorem_name);
        path.push(format!("{left_game_name}-{right_game_name}"));
        path.push(claim_group_name);
        std::fs::create_dir_all(&path)?;

        path.push(format!("{claim_name}.smt2"));
        let f = std::fs::OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(true)
            .open(path)?;

        Ok(f)
    }
}

#[cfg(test)]
mod story46_tests {
    use super::{DirectoryFiles, DirectoryProject, Project};

    /// Both game instances of the equivalence (`left`, `right`) use one composition; a run
    /// checks it once (ADR 0031).
    #[test]
    fn a_run_checks_each_composition_of_its_hops_once() {
        let root = "test-projects/test-game-invariant-consts";
        let files = DirectoryFiles::load(std::path::Path::new(root)).unwrap();
        let project = DirectoryProject::load(std::path::PathBuf::from(root), &files).unwrap();

        assert_eq!(
            project.hop_compositions(&Some("Proof".to_string()), Some(0)),
            vec!["C", "D"]
        );
        assert_eq!(project.hop_compositions(&None, None), vec!["C", "D"]);
        assert!(project.hop_compositions(&None, Some(1)).is_empty());
        assert_eq!(
            crate::game_invariant::invariant_count(&project, "C").unwrap(),
            1
        );
        assert_eq!(
            crate::game_invariant::invariant_count(&project, "D").unwrap(),
            0
        );
    }
}
