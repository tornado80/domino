// SPDX-License-Identifier: MIT OR Apache-2.0

use miette::Diagnostic;
use std::path::PathBuf;
use thiserror::Error;

use crate::util::smtsolver::{Result as SmtSolverResponseResult, SmtSolverResponse};

pub type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, Error, Diagnostic)]
pub enum Error {
    #[error("there is no composition named {composition} in this project")]
    #[diagnostic(help("known compositions: {}", .known_compositions.join(", ")))]
    UnknownComposition {
        composition: String,
        known_compositions: Vec<String>,
    },

    #[error("composition `{composition}` has no invariant to check here")]
    #[diagnostic(help(
        "`--game C` checks the game and subgame invariants of the composition and the package \
         invariants of its instances. Add an `invariant: [ ./path/to/file.smt2 ]` entry to the \
         composition, or to the package of one of its instances."
    ))]
    NoInvariantInScope { composition: String },

    #[error("composition {composition} does not export an oracle named {oracle_name}")]
    #[diagnostic(help("exports of {composition}: {}", .known_oracle_names.join(", ")))]
    UnknownOracle {
        composition: String,
        oracle_name: String,
        known_oracle_names: Vec<String>,
    },

    #[error("composition `{composition}` has no package instance named `{instance}`")]
    #[diagnostic(help(
        "with --game, --package takes an instance of the composition: {}",
        .known_instances.join(", ")
    ))]
    UnknownInstance {
        composition: String,
        instance: String,
        /// `<instance> (<template>)`, in declaration order.
        known_instances: Vec<String>,
    },

    #[error("instance `{instance}` of composition `{composition}` has no package invariant")]
    #[diagnostic(help("its package `{package}` declares no `invariant:` file"))]
    NoPackageInvariant {
        composition: String,
        instance: String,
        package: String,
    },

    #[error(
        "two entry points of one check of composition `{composition}` have the oracle name \
         `{oracle}`"
    )]
    #[diagnostic(help(
        "the instances {} are called from outside the subgame with one oracle name, so the \
         oracle name does not select one entry point. Give one of the calls an alias in the \
         `compose` block of the composition",
        .instances.join(", ")
    ))]
    AmbiguousEntryPoint {
        composition: String,
        oracle: String,
        instances: Vec<String>,
    },

    #[error("`{claim}` names invariants of more than one check of composition `{composition}`")]
    #[diagnostic(help(
        "debug runs one check for each claim. Give one of the full names: {}",
        .full_names.join(", ")
    ))]
    AmbiguousClaim {
        composition: String,
        claim: String,
        full_names: Vec<String>,
    },

    #[error("`{claim}` is the full name of an invariant of composition `{composition}`")]
    #[diagnostic(help(
        "a package template is in no composition, so it has no full claim name. Add `--game \
         {composition}`{}",
        .instance.as_ref().map(|i| format!(" --package {i}")).unwrap_or_default()
    ))]
    FullNameNeedsGame {
        claim: String,
        composition: String,
        instance: Option<String>,
    },

    #[error(transparent)]
    #[diagnostic(transparent)]
    Transform(#[from] crate::transforms::theorem_transforms::EquivalenceTransformError),

    #[error(transparent)]
    #[diagnostic(transparent)]
    Invariant(#[from] Box<crate::gamehops::equivalence::error::Error>),

    #[error(transparent)]
    #[diagnostic(transparent)]
    NoInvariantMatches(#[from] crate::invariant_claim::NoInvariantMatches),

    #[error(transparent)]
    ClaimFailed(#[from] ClaimFailedError),

    #[error("failed to prove the game invariants of composition {composition}")]
    Parallel {
        composition: String,

        #[related]
        failed_claims: Vec<Error>,
    },

    #[error("SMT solver failed when verifying {claim_group_name} of composition {composition}")]
    ProverProcess {
        composition: String,
        claim_group_name: String,
        #[related]
        solver_errors: Vec<crate::util::smtsolver::Error>,
    },
}

impl Error {
    pub(crate) fn prover_process(
        composition: &str,
        claim_group_name: &str,
        err: crate::util::smtsolver::Error,
    ) -> Self {
        Self::ProverProcess {
            composition: composition.to_string(),
            claim_group_name: claim_group_name.to_string(),
            solver_errors: vec![err],
        }
    }
}

#[derive(Debug, Error, Diagnostic)]
#[error("the game invariant {claim_name} of composition {composition} could not be proved for {claim_group_name} (solver said {response})")]
#[diagnostic(help("{}", format_modelfile(.modelfile)))]
pub struct ClaimFailedError {
    pub composition: String,
    pub claim_group_name: String,
    pub claim_name: String,
    pub response: SmtSolverResponse,
    pub modelfile: SmtSolverResponseResult<PathBuf>,
}

fn format_modelfile(modelfile: &SmtSolverResponseResult<PathBuf>) -> String {
    match modelfile {
        Ok(path) => format!("the model is at {}", path.display()),
        Err(err) => format!("could not get a model from the solver: {err}"),
    }
}
