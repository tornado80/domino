// SPDX-License-Identifier: MIT OR Apache-2.0

// We have a lot of large errors.
// This is fine for now. We will want to address that at some point in the future.
#![allow(clippy::result_large_err)]

use clap::Parser;
use miette::Diagnostic;
use shadow_rs::shadow;
use thiserror::Error;
shadow!(build);

use sspverif::game_invariant::OneSided;
use sspverif::project;
use sspverif::project::Project;
use sspverif::writers::easycrypt::export::{ExportedTheorem, SkipNote};

mod cli;
use crate::cli::*;

#[derive(Parser, Debug)]
#[clap(author, version, long_version = build::CLAP_LONG_VERSION, about, long_about = None)]
#[clap(propagate_version = true)]
pub(crate) struct Cli {
    #[clap(subcommand)]
    pub(crate) command: Commands,
}

#[derive(Error, Diagnostic, Debug)]
#[error("Need to specify a theorem when specifying a game hop")]
#[diagnostic(code(cli::incompatible_arguments))]
pub struct IncompatibleArguments;

#[derive(Error, Diagnostic, Debug)]
#[error(
    "`domino debug` needs the native cvc5 backend, which is behind the `cvc5-lib` cargo feature"
)]
#[diagnostic(help(
    "rebuild with `cargo build --features cvc5-lib` (see the cvc5-lib section of Readme.md \
     and scripts/setup-cvc5-lib.sh for the one-time prerequisites)"
))]
pub struct Cvc5LibNotEnabled;

#[derive(Error, Diagnostic, Debug)]
#[error("`domino debug` found unresolved pairs (GOAL FAILS / inconclusive) or stopped early")]
#[diagnostic(code(debug::claim_not_verified))]
pub struct DebugNotVerified;

#[derive(Error, Diagnostic, Debug)]
#[error("`domino easycrypt check-alignment` found {0} mismatches (see the report above)")]
#[diagnostic(code(easycrypt::alignment_mismatch))]
pub struct AlignmentMismatch(pub usize);

#[derive(Error, Diagnostic, Debug)]
#[error(
    "`domino easycrypt prove` runs lockstep execution, which needs the native cvc5 backend \
     behind the `cvc5-lib` cargo feature"
)]
#[diagnostic(help(
    "rebuild with `cargo build --features cvc5-lib` (see the cvc5-lib section of Readme.md \
     and scripts/setup-cvc5-lib.sh for the one-time prerequisites)"
))]
pub struct TacticsNeedCvc5Lib;

#[derive(Error, Diagnostic, Debug)]
#[error(
    "`domino easycrypt debug` runs lockstep execution, which needs the native cvc5 backend \
     behind the `cvc5-lib` cargo feature"
)]
#[diagnostic(help(
    "rebuild with `cargo build --features cvc5-lib` (see the cvc5-lib section of Readme.md \
     and scripts/setup-cvc5-lib.sh for the one-time prerequisites)"
))]
pub struct EcDebugNeedCvc5Lib;

#[derive(Error, Diagnostic, Debug)]
#[error("io error writing the debug artifacts")]
pub struct DebugIo(#[source] pub std::io::Error);

#[derive(Error, Diagnostic, Debug)]
#[error("`domino easycrypt debug` found joint paths that fail equal-output or the invariant, or stopped early")]
#[diagnostic(code(easycrypt::debug_not_verified))]
pub struct EcDebugNotVerified;

#[derive(Error, Diagnostic, Debug)]
#[error("theorem `{0}` not found")]
#[diagnostic(code(cli::theorem_not_found))]
pub struct TheoremNotFound(pub String);

#[derive(Error, Diagnostic, Debug)]
#[error("--package cannot be combined with --theorem or --gamehop")]
#[diagnostic(help(
    "a package invariant is proved on its own, for arbitrary package constants, so it is not \
        part of any particular theorem or game hop. Drop --theorem/--gamehop to check just \
        the package, or drop --package to prove the theorem (its package invariants are \
        checked along with it)."
))]
pub struct PackageWithProof;

#[derive(Error, Diagnostic, Debug)]
#[error("--game cannot be used with --theorem or --gamehop")]
#[diagnostic(help(
    "the game invariants of a composition are proved on their own, for every value of its \
        parameters, so no theorem changes the check (ADR 0021). Drop --theorem/--gamehop to \
        check just the composition, or drop --game to prove the theorem (it proves the game \
        invariants only inside its equivalences)."
))]
pub struct GameWithProof;

#[derive(Error, Diagnostic, Debug)]
#[error("--oracle and --invariant-start cannot be used together")]
#[diagnostic(help(
    "--invariant-start restricts verification to the invariant start, which \
        doesn't involve any oracle, so --oracle has no effect there. \
        Pass only one of the two options."
))]
pub struct ReqOracleWithInvariantStart;

#[allow(clippy::large_enum_variant)]
#[allow(clippy::enum_variant_names)]
#[derive(Debug, Error, Diagnostic)]
enum Error {
    #[error(transparent)]
    #[diagnostic(transparent)]
    Project(#[from] project::error::Error),
    #[error(transparent)]
    #[diagnostic(transparent)]
    IncompatibleArguments(#[from] IncompatibleArguments),
    #[error(transparent)]
    #[diagnostic(transparent)]
    ReqOracleWithInvariantStart(#[from] ReqOracleWithInvariantStart),
    #[error(transparent)]
    #[diagnostic(transparent)]
    Cvc5LibNotEnabled(#[from] Cvc5LibNotEnabled),
    #[error(transparent)]
    #[diagnostic(transparent)]
    DebugNotVerified(#[from] DebugNotVerified),
    #[error(transparent)]
    #[diagnostic(transparent)]
    TheoremNotFound(#[from] TheoremNotFound),
    #[error(transparent)]
    #[diagnostic(transparent)]
    InlineRender(#[from] sspverif::debug::render::RenderError),
    #[error(transparent)]
    #[diagnostic(transparent)]
    AlignmentMismatch(#[from] AlignmentMismatch),
    #[error(transparent)]
    #[diagnostic(transparent)]
    TacticsNeedCvc5Lib(#[from] TacticsNeedCvc5Lib),
    #[error(transparent)]
    #[diagnostic(transparent)]
    EcDebugNeedCvc5Lib(#[from] EcDebugNeedCvc5Lib),
    #[error(transparent)]
    #[diagnostic(transparent)]
    DebugIo(#[from] DebugIo),
    #[error(transparent)]
    #[diagnostic(transparent)]
    EcDebugNotVerified(#[from] EcDebugNotVerified),
    #[error(transparent)]
    EcDebug(#[from] sspverif::easycrypt::debug::EcDebugError),
    #[error(transparent)]
    EcCheck(#[from] sspverif::easycrypt::check::CheckError),
    #[error(transparent)]
    EcTactics(#[from] sspverif::easycrypt::tactics::TacticsError),
    #[error(transparent)]
    EcLock(#[from] sspverif::easycrypt::job::LockError),
    #[error(transparent)]
    EcSession(#[from] sspverif::easycrypt::session::SessionError),
    #[error(transparent)]
    #[diagnostic(transparent)]
    EcExport(#[from] sspverif::writers::easycrypt::EcExportError),
    #[error(transparent)]
    #[diagnostic(transparent)]
    ExportTree(#[from] sspverif::writers::easycrypt::overwrite::ExportTreeError),
    // Same shape as `project::error::Error::IOError` (no diagnostic span —
    // there is none to give a bare I/O failure). The only `std::io::Error`
    // site in this binary is `write_files` in `easycrypt()` below, so the
    // blanket `#[from]` can't yet mislabel an unrelated failure.
    #[error("io error writing the EasyCrypt export")]
    EcExportIo(#[from] std::io::Error),
    #[error(transparent)]
    #[diagnostic(transparent)]
    Transform(#[from] sspverif::transforms::theorem_transforms::EquivalenceTransformError),
    #[error("could not write {0}: {1}")]
    Io(std::path::PathBuf, std::io::Error),
    #[cfg(feature = "cvc5-lib")]
    #[error(transparent)]
    #[diagnostic(transparent)]
    Debug(#[from] sspverif::debug::driver::DebugError),
    #[error(transparent)]
    #[diagnostic(transparent)]
    PackageWithProof(#[from] PackageWithProof),
    #[error(transparent)]
    #[diagnostic(transparent)]
    GameWithProof(#[from] GameWithProof),
    #[error(transparent)]
    #[diagnostic(transparent)]
    GameInvariant(#[from] sspverif::game_invariant::error::Error),
}

fn gamehops(p: &Gamehops) -> Result<(), Error> {
    let project_root = match &p.project {
        Some(path) => path.clone(),
        None => project::directory::find_project_root()?,
    };
    let files = project::DirectoryFiles::load(&project_root)?;
    let project = project::DirectoryProject::load(project_root, &files)?;

    project.proofsteps()?;
    Ok(())
}

/// The refusals of `domino prove` that clap does not give: each pair of flags that cannot be
/// used together, with a help that says why.
fn check_prove_args(p: &Prove) -> Result<(), Error> {
    if p.game.is_some() && (p.theorem.is_some() || p.gamehop.is_some()) {
        return Err(GameWithProof.into());
    }

    if p.gamehop.is_some() && p.theorem.is_none() {
        return Err(IncompatibleArguments.into());
    }

    if p.invariant_start && p.oracle.is_some() {
        return Err(ReqOracleWithInvariantStart.into());
    }

    if p.package.is_some() && (p.theorem.is_some() || p.gamehop.is_some()) {
        return Err(PackageWithProof.into());
    }
    Ok(())
}

fn prove(p: &Prove) -> Result<(), Error> {
    let project_root = match &p.project {
        Some(path) => path.clone(),
        None => project::directory::find_project_root()?,
    };
    let files = project::DirectoryFiles::load(&project_root)?;
    let project = project::DirectoryProject::load(project_root, &files)?;

    check_prove_args(p)?;

    let smtsolver = sspverif::util::smtsolver::process::ProcessSmtSolverBackend::new(p.smtsolver);

    match one_sided_scope(&project, p.theorem.is_some(), &p.game, &p.package, &p.claim)? {
        Some(OneSided::Game(scope)) => {
            let req = sspverif::game_invariant::GameRequest {
                scope: &scope,
                oracle: p.oracle.as_deref(),
                invariant_start: p.invariant_start,
                claim: p.claim.as_deref(),
                transcript: p.transcript,
                parallel: p.parallel,
            };
            sspverif::game_invariant::prove_game(&project, &smtsolver, &req)?;
            return Ok(());
        }
        Some(OneSided::Template(package)) => {
            project.prove_package(
                &smtsolver,
                p.transcript,
                p.parallel,
                &package,
                &p.oracle,
                p.claim.as_deref(),
                p.invariant_start,
            )?;
            return Ok(());
        }
        None => {}
    }

    project.prove(
        &smtsolver,
        p.transcript,
        p.parallel,
        &p.theorem,
        p.gamehop,
        &p.oracle,
        &p.claim,
        p.invariant_start,
        p.injective_randmap,
        p.check_invariants,
    )?;
    Ok(())
}

/// The one-sided scope of `--game`, `--package` and `--claim` (ADR 0029), the same for `prove`
/// and `debug`; `None` with `--theorem` (an equivalence) or with no one-sided flag and a
/// `--claim` that is no full invariant name.
fn one_sided_scope<P: project::Project>(
    project: &P,
    theorem_given: bool,
    game: &Option<String>,
    package: &Option<String>,
    claim: &Option<String>,
) -> Result<Option<sspverif::game_invariant::OneSided>, Error> {
    if theorem_given {
        return Ok(None);
    }
    Ok(sspverif::game_invariant::one_sided(
        project,
        game.as_deref(),
        package.as_deref(),
        claim.as_deref(),
    )?)
}

/// Best-effort Ctrl-C handling, from here on: the first press sets the returned flag and prints
/// `first`, a second press exits immediately with 130. A later call gives the same flag (one
/// handler for each process, so each group of `debug --game C` sees the press); the `first`
/// of a later call is not used. If a handler
/// of another owner is already installed the run just is not interruptible — not fatal.
#[cfg(feature = "cvc5-lib")]
fn stop_on_ctrl_c(first: &'static str) -> std::sync::Arc<std::sync::atomic::AtomicBool> {
    static STOP: std::sync::OnceLock<std::sync::Arc<std::sync::atomic::AtomicBool>> =
        std::sync::OnceLock::new();
    STOP.get_or_init(|| install_ctrl_c(first)).clone()
}

#[cfg(feature = "cvc5-lib")]
fn install_ctrl_c(first: &'static str) -> std::sync::Arc<std::sync::atomic::AtomicBool> {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::Arc;

    let stop = Arc::new(AtomicBool::new(false));
    let flag = stop.clone();
    let hits = AtomicUsize::new(0);
    let _ = ctrlc::try_set_handler(move || {
        if hits.fetch_add(1, Ordering::Relaxed) == 0 {
            flag.store(true, Ordering::Relaxed);
            // wipe a running progress bar for the line, so the two do not tear each other
            sspverif::debug::progress::eprintln_above_bars(&format!("\n{first}"));
        } else {
            // the second Ctrl-C ends the process here, so the locks are not dropped
            sspverif::easycrypt::job::release_all_locks();
            std::process::exit(130);
        }
    });
    stop
}

/// The observer of one `domino debug` run (one oracle): a bar on a terminal, a line per pair when
/// piped. `domino easycrypt debug` makes its observers the same way.
#[cfg(feature = "cvc5-lib")]
fn debug_observer(mode: ProgressMode) -> Box<dyn sspverif::debug::progress::DebugObserver> {
    use std::io::IsTerminal;

    use sspverif::debug::progress::{BarObserver, NopObserver, PlainObserver};
    match mode {
        ProgressMode::None => Box::new(NopObserver),
        ProgressMode::Plain => Box::new(PlainObserver::new()),
        ProgressMode::Bar => Box::new(BarObserver::new()),
        ProgressMode::Auto => {
            if std::io::stderr().is_terminal() {
                Box::new(BarObserver::new())
            } else {
                Box::new(PlainObserver::new())
            }
        }
    }
}

/// A stage message of `easycrypt prove` or `easycrypt debug` (story 44): on stderr, above any bar
/// on screen, and nothing under `--progress none`.
#[cfg(feature = "cvc5-lib")]
fn stage_line(mode: ProgressMode, line: &str) {
    if mode != ProgressMode::None {
        sspverif::debug::progress::eprintln_above_bars(line);
    }
}

#[cfg(feature = "cvc5-lib")]
fn debug(d: &Debug) -> Result<(), Error> {
    use sspverif::debug::layout::DOMINO_DEBUG_DIR;

    if d.gamehop.is_some() && d.theorem.is_none() {
        return Err(IncompatibleArguments.into());
    }

    // NB: `unwrap_or` would evaluate `find_project_root()?` eagerly even when
    // `--project` is given (and propagate its error). Match instead.
    let project_root = match &d.project {
        Some(path) => path.clone(),
        None => project::directory::find_project_root()?,
    };
    let files = project::DirectoryFiles::load(&project_root)?;
    let project = project::DirectoryProject::load(project_root.clone(), &files)?;
    let root = d
        .out
        .clone()
        .unwrap_or_else(|| project_root.join(DOMINO_DEBUG_DIR));
    match one_sided_scope(&project, d.theorem.is_some(), &d.game, &d.package, &d.claim)? {
        Some(OneSided::Game(scope)) => debug_game(d, &project, &root, &scope),
        Some(OneSided::Template(package)) => debug_package(d, &project, &root, &package),
        None => debug_proofsteps(d, &project, &root),
    }
}

/// The two-sided runs of `domino debug`: each equivalence proofstep oracle that the filters
/// select, one after another; then the failures and the indexes.
#[cfg(feature = "cvc5-lib")]
fn debug_proofsteps<P: project::Project>(
    d: &Debug,
    project: &P,
    root: &std::path::Path,
) -> Result<(), Error> {
    use sspverif::debug::claims::ClaimSet;
    use sspverif::debug::driver::DebugError;
    use sspverif::debug::sweep::{self, SweepEntry};

    // Every filter is optional: omitted means all, given means only that (as in `prove`).
    let plan = sweep::plan(
        project,
        d.theorem.as_deref(),
        d.gamehop,
        d.oracle.as_deref(),
    )?;
    for skipped in &plan.skipped {
        eprintln!("{}", skipped.note());
    }
    if plan.targets.is_empty() {
        eprintln!("debug: the project has no equivalence game hop to debug");
        return Ok(());
    }
    // One oracle: today's concise report on stdout. Several: one line per oracle as it
    // finishes, then the failures of the whole project.
    let single = plan.targets.len() == 1;
    let claim_set = ClaimSet::of(d.claim_set == ClaimSetArg::Core, d.claim.as_deref());

    // Best-effort Ctrl-C handling. The first press sets a flag the driver checks
    // at every fork (inside branch-pruning sweeps too) and at every pair
    // boundary; it then finishes the in-flight cvc5 query — which is a blocking
    // FFI call and cannot itself be cancelled, so `--timeout` bounds how long
    // that takes — and writes partial `trace.json` / `index.html`. A second
    // press exits immediately with 130. If a handler is already installed the
    // run just is not interruptible — not fatal.
    let stop = stop_on_ctrl_c(
        "debug: interrupt — finishing the current solver query, then writing partial results \
         (Ctrl-C again to abort now)",
    );
    let runner = TargetRunner {
        d,
        project,
        root,
        claim_label: claim_set.dir(),
        claim_set,
        backend: sspverif::util::smtsolver::cvc5lib::Cvc5LibBackend::new(true, d.timeout),
        stop: &stop,
        single,
    };

    let mut entries: Vec<SweepEntry> = Vec::new();
    let mut claim_not_found: Option<DebugError> = None;
    for target in &plan.targets {
        let entry = match runner.run(target) {
            Ok(entry) => entry,
            Err(e @ DebugError::ClaimNotFound { .. }) if !single => {
                claim_not_found = Some(e);
                continue;
            }
            Err(e) => return Err(e.into()),
        };
        if !single {
            println!("{}", entry.one_line());
        }
        let interrupted = sweep::is_interrupted(&entry);
        entries.push(entry);
        if interrupted {
            break;
        }
    }

    // `--claim` names a claim only some oracles have: those that lack it are skipped, unless
    // none has it.
    if entries.is_empty() {
        return match claim_not_found {
            Some(e) => Err(e.into()),
            None => Ok(()),
        };
    }
    finish_proofsteps(d, root, &plan.targets[0], &entries, single)
}

/// After the two-sided runs (`entries`, not empty): the failures of the whole project (when
/// there are several oracles) and the indexes. Exits non-zero when a check fails or a run
/// stops early.
#[cfg(feature = "cvc5-lib")]
fn finish_proofsteps(
    d: &Debug,
    root: &std::path::Path,
    first: &sspverif::debug::sweep::Target,
    entries: &[sspverif::debug::sweep::SweepEntry],
    single: bool,
) -> Result<(), Error> {
    if !single {
        let table = sspverif::debug::sweep::failure_table(entries);
        if !table.is_empty() {
            println!("\n{table}");
        }
    }
    write_proofstep_indexes(d, root, first)?;
    if entries.iter().any(|entry| !entry.ok) {
        return Err(DebugNotVerified.into());
    }
    Ok(())
}

/// What each two-sided run of [`debug_proofsteps`] shares.
#[cfg(feature = "cvc5-lib")]
struct TargetRunner<'r, P> {
    d: &'r Debug,
    project: &'r P,
    root: &'r std::path::Path,
    claim_set: sspverif::debug::claims::ClaimSet,
    claim_label: String,
    backend: sspverif::util::smtsolver::cvc5lib::Cvc5LibBackend,
    stop: &'r std::sync::atomic::AtomicBool,
    /// One oracle only: the concise report of the run goes to stdout.
    single: bool,
}

#[cfg(feature = "cvc5-lib")]
impl<P: project::Project> TargetRunner<'_, P> {
    /// Run `target` with lockstep execution or with the sequential driver, as `--lockstep`
    /// selects, into its run directory.
    fn run(
        &self,
        target: &sspverif::debug::sweep::Target,
    ) -> Result<sspverif::debug::sweep::SweepEntry, sspverif::debug::driver::DebugError> {
        use sspverif::debug::driver::{run_debug_command, DebugOptions};
        use sspverif::debug::layout;
        use sspverif::debug::lockstep_report::render_summary as render_lockstep_summary;
        use sspverif::debug::lockstep_run::{run_lockstep_domino, LockstepDebugOptions};
        use sspverif::debug::sweep::SweepEntry;

        let d = self.d;
        let smt_out = smt_out_of(d.smt);
        let out = Some(layout::run_dir(self.root, target, &self.claim_label));
        let mut observer = debug_observer(d.progress);
        if d.lockstep {
            let opts = LockstepDebugOptions {
                timeout_ms: d.timeout,
                max_paths: d.max_paths,
                smt_out,
                transcript: d.transcript,
            };
            let run = run_lockstep_domino(
                self.project,
                &target.theorem,
                target.proofstep,
                &target.oracle,
                self.claim_set.clone(),
                &opts,
                &self.backend,
                out,
                observer.as_mut(),
                Some(self.stop),
            )?;
            drop(observer);
            if self.single {
                print!("{}", render_lockstep_summary(&run));
            }
            return Ok(SweepEntry::from_lockstep(target.clone(), &run));
        }
        let opts = DebugOptions {
            check_left: !d.no_check_left,
            check_right: !d.no_check_right,
            timeout_ms: d.timeout,
            max_paths: d.max_paths,
            smt_out,
            transcript: d.transcript,
            first_failure_per_claim: d.first_failure_per_claim,
        };
        let run = run_debug_command(
            self.project,
            &target.theorem,
            target.proofstep,
            &target.oracle,
            self.claim_set.clone(),
            &opts,
            &self.backend,
            out,
            observer.as_mut(),
            Some(self.stop),
        )?;
        drop(observer);
        // Story 17: the concise report goes to stdout; the full per-left-path tree is in the
        // summary file (its `artifacts` block points at that and every other file). The
        // `Finished` event already cleared the progress bar inside `run_debug_command`, so
        // this never lands in a redrawn line.
        if self.single {
            print!("{}", sspverif::debug::report::render_summary(&run));
        }
        Ok(SweepEntry::from_sequential(target.clone(), &run))
    }
}

/// Write the index of the level that the filters select (`first` is the first target), each
/// index below it, and each index above it that exists. A run of one oracle of one proofstep
/// writes no index of its own; it keeps the ones above it current.
#[cfg(feature = "cvc5-lib")]
fn write_proofstep_indexes(
    d: &Debug,
    root: &std::path::Path,
    first: &sspverif::debug::sweep::Target,
) -> Result<(), Error> {
    use sspverif::debug::index::{self, Level};

    let level = Level::of_filters(
        d.theorem.as_deref(),
        d.gamehop
            .map(|_| (first.left.as_str(), first.right.as_str())),
    );
    let written = if d.oracle.is_some() && d.gamehop.is_some() {
        index::update_indexes(root, &level)
    } else {
        index::refresh_indexes(root, &level)
    }
    .map_err(DebugIo)?;
    if !written.is_empty() {
        println!();
    }
    print_written(written);
    Ok(())
}

#[cfg(feature = "cvc5-lib")]
fn print_written(written: Vec<sspverif::debug::index::WrittenIndex>) {
    for w in written {
        let updated = if w.updated { "      (updated)" } else { "" };
        println!("index    {}{updated}", w.path.display());
    }
}

#[cfg(feature = "cvc5-lib")]
fn smt_out_of(arg: SmtOutArg) -> sspverif::debug::smtout::SmtOut {
    use sspverif::debug::smtout::SmtOut;
    match arg {
        SmtOutArg::None => SmtOut::None,
        SmtOutArg::Failures => SmtOut::Failures,
        SmtOutArg::All => SmtOut::All,
        SmtOutArg::Deltas => SmtOut::Deltas,
    }
}

/// `domino debug --game C [--package inst]` (symbolic-execution stories 32, 41, 45): one-sided
/// execution of each oracle that the scope checks (or of `--oracle`) on the Domino listing,
/// into `<root>/!game!/<C>/`, and the runs of an instance into `<root>/!game!/<C>!<inst>/`.
/// The runs of one scope directory are one group with one index ([`game_runs`] gives the runs
/// of one scope next to each other). A failed group does not stop
/// the next one; the result is not verified when one group failed.
#[cfg(feature = "cvc5-lib")]
fn debug_game<P: project::Project>(
    d: &Debug,
    project: &P,
    root: &std::path::Path,
    scope: &sspverif::game_invariant::GameScope,
) -> Result<(), Error> {
    use sspverif::debug::game_run::{assumption_line, game_runs, run_game_command};
    use sspverif::debug::index::Level;
    use sspverif::debug::side_run::StateOwner;

    let runs = game_runs(project, scope, d.oracle.as_deref(), d.claim.as_deref())?;
    if let Some(line) = assumption_line(project, &scope.composition) {
        println!("{line}");
    }
    if let Some(line) = sspverif::game_invariant::induction_note(scope, d.claim.as_deref()) {
        println!("{line}");
    }
    let mut not_verified = false;
    for group in runs.chunk_by(|a, b| a.scope == b.scope) {
        let key = group[0].scope.key();
        let level = Level::Game {
            composition: key.clone(),
        };
        let owner = StateOwner::Composition(key);
        let result = debug_free(d, root, &owner, group, &level, |game_run, run| {
            run_game_command(
                project,
                &game_run.scope,
                &game_run.oracle,
                game_run.claim.as_deref(),
                run.opts,
                run.backend,
                root,
                run.observer,
                Some(run.stop),
            )
        });
        match result {
            Err(Error::DebugNotVerified(_)) => not_verified = true,
            other => other?,
        }
    }
    if not_verified {
        return Err(DebugNotVerified.into());
    }
    Ok(())
}

/// `domino debug --package P` (symbolic-execution story 33): one-sided execution of each oracle
/// of `P` (or of `--oracle`) on the Domino listing, with each import call an open call, into
/// `<root>/!package!/<P>/`.
#[cfg(feature = "cvc5-lib")]
fn debug_package<P: project::Project>(
    d: &Debug,
    project: &P,
    root: &std::path::Path,
    package: &str,
) -> Result<(), Error> {
    use sspverif::debug::index::Level;
    use sspverif::debug::package_run::{package_oracles, run_package_command};
    use sspverif::debug::side_run::StateOwner;

    let oracles = package_oracles(project, package, d.oracle.as_deref())?;
    let level = Level::Package {
        package: package.to_string(),
    };
    let owner = StateOwner::Package(package.to_string());
    debug_free(d, root, &owner, &oracles, &level, |oracle, run| {
        run_package_command(
            project,
            package,
            oracle,
            d.claim.as_deref(),
            run.opts,
            run.backend,
            root,
            run.observer,
            Some(run.stop),
        )
    })
}

/// What [`debug_free`] gives to the run of one oracle.
#[cfg(feature = "cvc5-lib")]
struct FreeOracle<'r> {
    opts: &'r sspverif::debug::lockstep_run::LockstepDebugOptions,
    backend: &'r sspverif::util::smtsolver::cvc5lib::Cvc5LibBackend,
    observer: &'r mut dyn sspverif::debug::progress::DebugObserver,
    stop: &'r std::sync::atomic::AtomicBool,
}

/// The runs with no theorem (`--game`, `--package`): `run` for each of `runs`, one after
/// another, with one line for each; then the index of `level`. With `--oracle`, it updates
/// only the indexes that exist. Exits non-zero when a check fails or a run stops early.
#[cfg(feature = "cvc5-lib")]
fn debug_free<T>(
    d: &Debug,
    root: &std::path::Path,
    owner: &sspverif::debug::side_run::StateOwner,
    runs: &[T],
    level: &sspverif::debug::index::Level,
    mut run: impl FnMut(
        &T,
        FreeOracle<'_>,
    ) -> Result<
        sspverif::debug::lockstep_run::LockstepRun,
        sspverif::debug::driver::DebugError,
    >,
) -> Result<(), Error> {
    use sspverif::debug::index;
    use sspverif::debug::lockstep_run::LockstepDebugOptions;
    use sspverif::debug::side_run::one_sided_entry;
    use sspverif::debug::sweep;

    let opts = LockstepDebugOptions {
        timeout_ms: d.timeout,
        max_paths: d.max_paths,
        smt_out: smt_out_of(d.smt),
        transcript: d.transcript,
    };
    let backend = sspverif::util::smtsolver::cvc5lib::Cvc5LibBackend::new(true, d.timeout);
    let stop = stop_on_ctrl_c(
        "debug: interrupt — finishing the current solver query, then writing partial results \
         (Ctrl-C again to abort now)",
    );
    let mut entries = Vec::new();
    for item in runs {
        let mut observer = debug_observer(d.progress);
        let result = run(
            item,
            FreeOracle {
                opts: &opts,
                backend: &backend,
                observer: observer.as_mut(),
                stop: &stop,
            },
        )?;
        drop(observer);
        let entry = one_sided_entry(&result, owner);
        println!("{}", entry.one_line());
        let interrupted = sweep::is_interrupted(&entry);
        entries.push(entry);
        if interrupted {
            break;
        }
    }

    let written = if d.oracle.is_some() {
        index::update_indexes(root, level)
    } else {
        index::refresh_indexes(root, level)
    }
    .map_err(DebugIo)?;
    print_written(written);
    if entries.iter().any(|entry| !entry.ok) {
        return Err(DebugNotVerified.into());
    }
    Ok(())
}

#[cfg(not(feature = "cvc5-lib"))]
fn debug(_d: &Debug) -> Result<(), Error> {
    Err(Cvc5LibNotEnabled.into())
}

fn inline(i: &Inline) -> Result<(), Error> {
    // NB: match rather than `unwrap_or` so `find_project_root()?` is not
    // evaluated (and its error propagated) when `--project` is given.
    let project_root = match &i.project {
        Some(path) => path.clone(),
        None => project::directory::find_project_root()?,
    };
    let files = project::DirectoryFiles::load(&project_root)?;
    let project = project::DirectoryProject::load(project_root, &files)?;

    let theorem = project
        .get_theorem(&i.theorem)
        .ok_or_else(|| TheoremNotFound(i.theorem.clone()))?;

    let render = if i.easycrypt {
        sspverif::debug::render::render_side_by_side_easycrypt
    } else {
        sspverif::debug::render::render_side_by_side
    };
    let view = if i.fold_trivial_branches {
        sspverif::debug::render::ListingView::Folded
    } else {
        sspverif::debug::render::ListingView::Full
    };
    let listing = render(theorem, i.gamehop, &i.oracle, !i.no_line_numbers, view)?;
    print!("{listing}");
    Ok(())
}

/// `domino easycrypt export`'s stdout report (§3.3 of the story): one block per
/// exported theorem, fixed-width labels so the fields line up.
fn print_easycrypt_report(theorem_name: &str, exported: &ExportedTheorem, wrote_path: &str) {
    fn types_line(exported: &ExportedTheorem) -> String {
        let bits = exported.bits_type_names.join(", ");
        let funcs = exported.fn_const_names.join(", ");
        match (bits.is_empty(), funcs.is_empty()) {
            (true, true) => "(none)".to_string(),
            (false, true) => bits,
            (true, false) => funcs,
            (false, false) => format!("{bits}; {funcs}"),
        }
    }

    fn packages_line(exported: &ExportedTheorem) -> String {
        if exported.package_variant_names.is_empty() {
            return "(none)".to_string();
        }
        let noun = if exported.package_variant_names.len() == 1 {
            "variant"
        } else {
            "variants"
        };
        format!(
            "{} {noun} ({})",
            exported.package_variant_names.len(),
            exported.package_variant_names.join(", ")
        )
    }

    fn games_line(exported: &ExportedTheorem) -> String {
        if exported.game_names.is_empty() {
            "(none)".to_string()
        } else {
            exported.game_names.join(", ")
        }
    }

    // One line per skipped-hop kind (reduction/hybrid/conjecture), grouped
    // in first-seen order, naming every pair that kind covers — "every
    // skipped hop is named with its kind and the reason" (§3.3). At most
    // three kinds ever exist, so a linear scan beats standing up a map just
    // to fake insertion order.
    fn skipped_lines(skipped: &[SkipNote]) -> Vec<String> {
        let mut groups: Vec<(&str, &str, Vec<String>)> = Vec::new();
        for note in skipped {
            let pair = format!("{} ~ {}", note.left, note.right);
            match groups.iter_mut().find(|(kind, ..)| *kind == note.kind) {
                Some((_, _, pairs)) => pairs.push(pair),
                None => groups.push((note.kind, note.reason, vec![pair])),
            }
        }
        groups
            .into_iter()
            .map(|(kind, reason, pairs)| {
                let noun = if pairs.len() == 1 { "hop" } else { "hops" };
                format!(
                    "{} {kind} {noun} ({}): {reason}",
                    pairs.len(),
                    pairs.join(", ")
                )
            })
            .collect()
    }

    fn randomness_line(exported: &ExportedTheorem) -> Option<String> {
        if exported.randomness_mapping_oracles == 0 {
            return None;
        }
        let (noun, verb) = if exported.randomness_mapping_oracles == 1 {
            ("oracle", "declares")
        } else {
            ("oracles", "declare")
        };
        Some(format!(
            "{} {noun} {verb} an explicit randomness mapping (not translated by this exporter)",
            exported.randomness_mapping_oracles
        ))
    }

    // One line per translated equivalence hop (story 07 §3.2): the proof
    // file written, the oracle count, and the admit count (= oracle count
    // in v1) — plus a warning line when the proof trees name a different
    // oracle set than the game interface actually exports (§3: "warn if
    // that set differs ... do not silently drop an oracle").
    fn equivalence_lines(exported: &ExportedTheorem) -> Vec<String> {
        exported
            .equivalences
            .iter()
            .map(|eq| {
                let noun = if eq.oracle_count == 1 {
                    "oracle"
                } else {
                    "oracles"
                };
                format!(
                    "{} ({} {noun}, {} admits)",
                    eq.proof_file, eq.oracle_count, eq.admit_count
                )
            })
            .collect()
    }

    // One line per proposition (story 100): its file, the number of reduction terms and the
    // open hops that give their own terms, or why it has no file.
    fn proposition_lines(exported: &ExportedTheorem) -> Vec<String> {
        let files = exported.propositions.iter().map(|p| {
            let mut line = format!(
                "{} ({}, {} reduction terms",
                p.file, p.name, p.reduction_terms
            );
            for hop in &p.open_hops {
                line.push_str(&format!(
                    ", open {} hop {} ~ {}",
                    hop.kind, hop.left, hop.right
                ));
            }
            line + ")"
        });
        let skipped = exported.skipped_propositions.iter().map(|s| {
            format!(
                "{} skipped (hybrid hop {} ~ {}): {}",
                s.name, s.left, s.right, s.reason
            )
        });
        files.chain(skipped).collect()
    }

    println!("theorem {theorem_name}");
    println!("  {:<12}{}", "types", types_line(exported));
    println!("  {:<12}{}", "packages", packages_line(exported));
    println!("  {:<12}{}", "games", games_line(exported));
    for line in skipped_lines(&exported.skipped) {
        println!("  {:<12}{}", "skipped", line);
    }
    if let Some(line) = randomness_line(exported) {
        println!("  {:<12}{}", "randomness", line);
    }
    for line in equivalence_lines(exported) {
        println!("  {:<12}{}", "equivalence", line);
    }
    for red in &exported.reductions {
        println!(
            "  {:<12}{} (assumption {}, run lemma {}, {} oracle files, {} admits)",
            "reduction",
            red.file,
            red.assumption_name,
            red.run_lemmas.join(" and "),
            red.oracle_files.len(),
            red.admit_count
        );
    }
    for line in proposition_lines(exported) {
        println!("  {:<12}{}", "proposition", line);
    }
    for eq in &exported.equivalences {
        if let Some(warning) = &eq.oracle_set_mismatch {
            println!("  {:<12}{}", "warning", warning);
        }
    }
    println!(
        "  {:<12}{} ({} files)",
        "wrote",
        wrote_path,
        exported.files.len()
    );
}

/// The export's progress observer (story 21): stderr only; stdout and the written files do not
/// depend on it.
fn export_observer(
    mode: ProgressMode,
) -> Box<dyn sspverif::writers::easycrypt::progress::ExportObserver> {
    use sspverif::writers::easycrypt::progress::{
        BarExportObserver, NopExportObserver, PlainExportObserver,
    };
    match mode {
        ProgressMode::None => Box::new(NopExportObserver),
        ProgressMode::Plain => Box::new(PlainExportObserver::new()),
        ProgressMode::Bar => Box::new(BarExportObserver::new()),
        ProgressMode::Auto => {
            use std::io::IsTerminal;
            if std::io::stderr().is_terminal() {
                Box::new(BarExportObserver::new())
            } else {
                Box::new(PlainExportObserver::new())
            }
        }
    }
}

/// The proof jobs' progress board (story 82, ADR 0020): one for each command run, shared by
/// every thread that proves. stderr only, like [`export_observer`].
#[cfg(feature = "cvc5-lib")]
fn progress_board(
    mode: ProgressMode,
) -> Box<dyn sspverif::writers::easycrypt::progress::ProgressBoard> {
    use sspverif::writers::easycrypt::progress::{
        BarProgressBoard, NopProgressBoard, PlainProgressBoard,
    };
    match mode {
        ProgressMode::None => Box::new(NopProgressBoard),
        ProgressMode::Plain => Box::new(PlainProgressBoard),
        ProgressMode::Bar => Box::new(BarProgressBoard::default()),
        ProgressMode::Auto => {
            use std::io::IsTerminal;
            if std::io::stderr().is_terminal() {
                Box::new(BarProgressBoard::default())
            } else {
                Box::new(PlainProgressBoard)
            }
        }
    }
}

/// Builds every theorem of `theorem_names` fully in memory. Callers write only once *all* of
/// them succeeded: a failed export must not leave a half-written tree, and extending that across
/// the whole invocation is deliberate. Without it, `domino easycrypt export` (no `--theorem`) on
/// a project where only *some* theorems fail (e.g. `example-projects/yao`, where
/// `HybridSecurity`/`LayerSecurity` export cleanly but `Yao`/`Yao3Layer` don't) would leave the
/// successful theorems' directories on disk next to a top-level error.
fn export_in_memory<P: project::Project>(
    project: &P,
    theorem_names: &[String],
    logging: &mut sspverif::writers::easycrypt::progress::LoggingExportObserver<'_>,
) -> Result<
    Vec<(
        String,
        sspverif::writers::easycrypt::export::ExportedTheorem,
    )>,
    Error,
> {
    use sspverif::writers::easycrypt::progress::{ExportEvent, ExportObserver};
    let mut exports = Vec::with_capacity(theorem_names.len());
    for (i, name) in theorem_names.iter().enumerate() {
        let theorem = project.get_theorem(name).unwrap();
        logging.on_event(&ExportEvent::TheoremStarted {
            name,
            index: i + 1,
            total: theorem_names.len(),
        });
        let exported = sspverif::writers::easycrypt::export::export_theorem_observed(
            theorem, project, logging,
        )?;
        logging.on_event(&ExportEvent::TheoremFinished { name });
        exports.push((name.clone(), exported));
    }
    Ok(exports)
}

fn easycrypt(e: &Easycrypt) -> Result<(), Error> {
    let project_root = match &e.project {
        Some(path) => path.clone(),
        None => project::directory::find_project_root()?,
    };
    let files = project::DirectoryFiles::load(&project_root)?;
    let project = project::DirectoryProject::load(project_root.clone(), &files)?;
    let out_base = e
        .out
        .clone()
        .unwrap_or_else(|| project_root.join("_build/easycrypt"));

    match &e.command {
        EasycryptCommand::Export(export) => {
            let theorem_names: Vec<String> = match &export.theorem {
                Some(name) => vec![name.clone()],
                None => {
                    let mut names: Vec<String> = project.theorems().map(String::from).collect();
                    names.sort();
                    names
                }
            };
            easycrypt_translate(export, &project, &project_root, &out_base, &theorem_names)
        }
        EasycryptCommand::Prove(p) => easycrypt_prove(p, &project, &project_root, &out_base),
        EasycryptCommand::CheckAlignment(c) => easycrypt_check_alignment(c, &project, &out_base),
        EasycryptCommand::Debug(d) => easycrypt_debug(d, &project, &out_base),
    }
}

/// `domino easycrypt export`: translation only. Runs no EasyCrypt (story 35).
fn easycrypt_translate<P: project::Project>(
    export: &EcExport,
    project: &P,
    project_root: &std::path::Path,
    out_base: &std::path::Path,
    theorem_names: &[String],
) -> Result<(), Error> {
    use sspverif::writers::easycrypt::progress::LoggingExportObserver;
    for name in theorem_names {
        if project.get_theorem(name).is_none() {
            return Err(TheoremNotFound(name.clone()).into());
        }
    }

    // Story 32 (ADR 0004): refuse to overwrite anything but run artifacts. First, so that
    // it fires before any export work. A session record counts as translation output.
    if !export.force {
        let names: Vec<&str> = theorem_names.iter().map(String::as_str).collect();
        sspverif::writers::easycrypt::overwrite::check_export_tree(out_base, &names)?;
    }

    // Story 36 §3.3: not even `--force` replaces files under a running proof job
    let theorem_outs: Vec<std::path::PathBuf> = theorem_names
        .iter()
        .map(|name| out_base.join(name))
        .collect();
    sspverif::easycrypt::job::check_no_live_jobs(&theorem_outs)?;

    let mut observer = export_observer(export.progress);
    let mut logging = LoggingExportObserver::new(observer.as_mut());
    let exports = export_in_memory(project, theorem_names, &mut logging)?;
    if export.force {
        // the proofs the records describe are about to be overwritten by skeletons (story 35 §3.5)
        for out in &theorem_outs {
            sspverif::easycrypt::job::remove_records_and_trees(out)?;
        }
    }
    let outputs: Vec<_> = exports
        .iter()
        .zip(&theorem_outs)
        .map(|((name, exported), out)| (name.as_str(), out.as_path(), &exported.files))
        .collect();
    sspverif::writers::easycrypt::export::write_all_observed(&outputs, &mut logging)?;
    drop(logging);
    drop(observer);

    for (i, (name, exported)) in exports.iter().enumerate() {
        if i > 0 {
            println!();
        }
        let theorem_out = out_base.join(name);

        let display_path = theorem_out
            .strip_prefix(project_root)
            .map(|p| p.display().to_string())
            .unwrap_or_else(|_| theorem_out.display().to_string());
        print_easycrypt_report(name, exported, &display_path);
    }
    Ok(())
}

/// The proof jobs' theorem: it must exist.
fn proof_job_theorem<P: project::Project>(project: &P, name: &str) -> Result<Vec<String>, Error> {
    if project.get_theorem(name).is_none() {
        return Err(TheoremNotFound(name.to_string()).into());
    }
    Ok(vec![name.to_string()])
}

/// `domino easycrypt prove` (story 35): one proof job per selected equivalence, one after the
/// other. Translation's files are created if missing and otherwise not touched (ADR 0006).
fn easycrypt_prove<P: project::Project + Sync>(
    p: &EcProve,
    project: &P,
    project_root: &std::path::Path,
    out_base: &std::path::Path,
) -> Result<(), Error> {
    #[cfg(not(feature = "cvc5-lib"))]
    {
        let _ = (p, project, project_root, out_base);
        Err(TacticsNeedCvc5Lib.into())
    }
    #[cfg(feature = "cvc5-lib")]
    {
        use sspverif::easycrypt::tactics::run_tactics_observed;
        use sspverif::writers::easycrypt::progress::LoggingExportObserver;

        let theorem_names = proof_job_theorem(project, &p.theorem)?;
        // fail early and clearly: a `-json`-capable EasyCrypt is a prerequisite
        drop(sspverif::easycrypt::session::Session::start(
            &std::env::temp_dir(),
        )?);

        for name in &theorem_names {
            stage_line(
                p.progress,
                &format!("easycrypt prove: translating {name} in memory"),
            );
        }
        let mut observer = export_observer(p.progress);
        let mut logging = LoggingExportObserver::new(observer.as_mut());
        // The proof job needs translation's result in memory (the equivalence setup and the
        // skeleton) and writes none of it over what is there.
        let exports = export_in_memory(project, &theorem_names, &mut logging)?;
        drop(logging);
        drop(observer);

        let backend = sspverif::util::smtsolver::cvc5lib::Cvc5LibBackend::new(true, None);
        let options = tactics_options(p, project_root)?;
        let board = progress_board(p.progress);
        let mut ended_early = false;
        for (name, exported) in &exports {
            let theorem = project.get_theorem(name).unwrap();
            let theorem_out = out_base.join(name);
            let result = run_tactics_observed(
                theorem,
                project,
                exported,
                &theorem_out,
                &backend,
                &options,
                board.as_ref(),
            )?;
            if !result.unproved_side_invariants.is_empty() {
                // story 69: the equivalence did not start; the warning is on stderr
                ended_early = true;
            }
            if result.jobs().next().is_none() {
                // every selected job was skipped (their lines are on stderr)
                continue;
            }
            let report = result.render();
            println!();
            print!("{report}");
            if result.interrupted().is_some() {
                // a partial proof is not a success; 130 is what a second Ctrl-C exits with too
                use std::io::Write as _;
                let _ = std::io::stdout().flush();
                std::process::exit(130);
            }
            ended_early |= result.ended_early();
        }
        if ended_early {
            // a job gave up on its oracles (its report says why), or an equivalence did not
            // start for want of side invariants: not a Ctrl-C, not a success
            use std::io::Write as _;
            let _ = std::io::stdout().flush();
            std::process::exit(1);
        }
        Ok(())
    }
}

/// The options of `domino easycrypt prove`, as the tactics run takes them.
#[cfg(feature = "cvc5-lib")]
fn tactics_options(
    p: &EcProve,
    project_root: &std::path::Path,
) -> Result<sspverif::easycrypt::tactics::TacticsOptions, Error> {
    use sspverif::easycrypt::tactics::{
        read_smt_hints, EcTranscriptMode, ResumeMode, TacticsOptions, WriteGranularity,
    };
    Ok(TacticsOptions {
        proofstep: p.gamehop,
        oracle: p.oracle.clone(),
        ec_timeout: std::time::Duration::from_secs(p.ec_timeout),
        smt_hints: read_smt_hints(project_root)?,
        lockstep_timeout_ms: None,
        quick_close: !p.no_quick_close,
        leaf_budget: p.leaf_budget.map(std::time::Duration::from_secs),
        smt_retry_timeout: p.smt_retry_timeout,
        ec_transcript: match p.ec_transcript {
            EcTranscriptArg::Capped => EcTranscriptMode::Capped,
            EcTranscriptArg::Full => EcTranscriptMode::Full,
        },
        write_granularity: match p.write_granularity {
            WriteGranularityArg::Oracle => WriteGranularity::Oracle,
            WriteGranularityArg::Node => WriteGranularity::Node,
            WriteGranularityArg::Tactic => WriteGranularity::Tactic,
        },
        stop: Some(stop_on_ctrl_c(
            "easycrypt: interrupt — stopping the current EasyCrypt sentence, then writing the \
             partial proof (Ctrl-C again to abort now)",
        )),
        force: p.force,
        announce_stages: p.progress != ProgressMode::None,
        jobs: p.jobs,
        side_inv: p.game.clone(),
        pkg_inv: p.package.clone(),
        resume: match p.resume {
            ResumeArg::Trust => ResumeMode::Trust,
            ResumeArg::Replay => ResumeMode::Replay,
            ResumeArg::Restart => ResumeMode::Restart,
        },
    })
}

/// `1 oracle`, `7 oracles`.
#[cfg(feature = "cvc5-lib")]
fn count(n: usize, noun: &str) -> String {
    format!("{n} {noun}{}", if n == 1 { "" } else { "s" })
}

/// `domino easycrypt debug` (story 19, 35): lockstep execution on the EasyCrypt listing. It
/// starts no EasyCrypt and reads no file of the tree, so it writes only `!debug!/`.
fn easycrypt_debug<P: project::Project>(
    d: &EcDebug,
    project: &P,
    out_base: &std::path::Path,
) -> Result<(), Error> {
    #[cfg(not(feature = "cvc5-lib"))]
    {
        let _ = (d, project, out_base);
        Err(EcDebugNeedCvc5Lib.into())
    }
    #[cfg(feature = "cvc5-lib")]
    {
        use sspverif::easycrypt::debug::{debug_theorem, plan_debug, EcDebugOptions};
        use sspverif::writers::easycrypt::progress::LoggingExportObserver;

        let theorem_names = proof_job_theorem(project, &d.theorem)?;
        use sspverif::debug::side_run::StateOwner;
        let owner = match (&d.game, &d.package) {
            (Some(c), _) => Some(StateOwner::Composition(c.clone())),
            (None, Some(p)) => Some(StateOwner::Package(p.clone())),
            (None, None) => None,
        };
        if let Some(owner) = &owner {
            let backend = sspverif::util::smtsolver::cvc5lib::Cvc5LibBackend::new(true, d.timeout);
            let stop = stop_on_ctrl_c(
                "easycrypt: interrupt — finishing the current solver query, then writing partial \
                 results (Ctrl-C again to abort now)",
            );
            let mut all_ok = true;
            for name in &theorem_names {
                let theorem_out = out_base.join(name);
                stage_line(
                    d.progress,
                    &format!(
                        "easycrypt debug: one-sided execution of {} → {}",
                        owner.name(),
                        sspverif::debug::side_run::one_sided_debug_dir(&theorem_out, owner, "")
                            .display()
                    ),
                );
                let entries = sspverif::easycrypt::debug::debug_one_sided(
                    project,
                    name,
                    owner,
                    d.oracle.as_deref(),
                    &theorem_out,
                    &backend,
                    d.timeout,
                    Some(&stop),
                    &mut || debug_observer(d.progress),
                    &mut |entry| println!("{}", entry.one_line()),
                )?;
                all_ok &= entries.iter().all(|entry| entry.ok);
            }
            if !all_ok {
                return Err(EcDebugNotVerified.into());
            }
            return Ok(());
        }
        for name in &theorem_names {
            stage_line(
                d.progress,
                &format!(
                    "easycrypt debug: translating {name} in memory (the export tree is not read or \
                     written)"
                ),
            );
        }
        let mut observer = export_observer(d.progress);
        let mut logging = LoggingExportObserver::new(observer.as_mut());
        let exports = export_in_memory(project, &theorem_names, &mut logging)?;
        drop(logging);
        drop(observer);

        let backend = sspverif::util::smtsolver::cvc5lib::Cvc5LibBackend::new(true, d.timeout);
        let options = EcDebugOptions {
            proofstep: d.gamehop,
            oracle: d.oracle.clone(),
            timeout_ms: d.timeout,
        };
        let stop = stop_on_ctrl_c(
            "easycrypt: interrupt — finishing the current solver query, then writing partial \
             results (Ctrl-C again to abort now)",
        );
        let mut all_ok = true;
        for (name, exported) in &exports {
            let theorem = project.get_theorem(name).unwrap();
            let theorem_out = out_base.join(name);
            let plan = plan_debug(theorem, exported, &options)?;
            stage_line(
                d.progress,
                &format!(
                    "easycrypt debug: lockstep execution on {} of {} → {}",
                    count(plan.oracles, "oracle"),
                    count(plan.equivalences, "equivalence"),
                    theorem_out.join("!debug!").display()
                ),
            );
            println!();
            let entries = debug_theorem(
                theorem,
                project,
                exported,
                &theorem_out,
                &backend,
                &options,
                Some(&stop),
                &mut || debug_observer(d.progress),
                &mut |entry| println!("{}", entry.one_line()),
            )?;
            let table = sspverif::debug::sweep::failure_table(&entries);
            if !table.is_empty() {
                println!("\n{table}");
            }
            all_ok &= entries.iter().all(|entry| entry.ok);
        }
        if !all_ok {
            return Err(EcDebugNotVerified.into());
        }
        Ok(())
    }
}

/// `domino easycrypt check-alignment` (story 26, 35): a proof job, so the translation files it
/// runs EasyCrypt against are created if missing and otherwise not touched.
fn easycrypt_check_alignment<P: project::Project>(
    c: &EcCheckAlignment,
    project: &P,
    out_base: &std::path::Path,
) -> Result<(), Error> {
    use sspverif::writers::easycrypt::progress::{LoggingExportObserver, NopExportObserver};

    let theorem_names = proof_job_theorem(project, &c.theorem)?;
    let mut observer = NopExportObserver;
    let mut logging = LoggingExportObserver::new(&mut observer);
    let exports = export_in_memory(project, &theorem_names, &mut logging)?;

    let mut mismatches = 0;
    for (name, exported) in &exports {
        let theorem = project.get_theorem(name).unwrap();
        let theorem_out = out_base.join(name);
        std::fs::create_dir_all(&theorem_out)?;
        sspverif::easycrypt::job::ensure_translation_files(exported, &theorem_out)?;
        let options = sspverif::easycrypt::check::CheckOptions {
            proofstep: c.gamehop,
            oracle: c.oracle.clone(),
        };
        let alignment =
            sspverif::easycrypt::check::check_alignment(theorem, exported, &theorem_out, &options)?;
        let report = alignment.render();
        println!();
        print!("{report}");
        std::fs::write(theorem_out.join("alignment.txt"), &report)?;
        mismatches += alignment.mismatch_count();
    }
    if mismatches > 0 {
        return Err(AlignmentMismatch(mismatches).into());
    }
    Ok(())
}

fn latex(l: &Latex) -> Result<(), Error> {
    let project_root = match &l.project {
        Some(path) => path.clone(),
        None => project::directory::find_project_root()?,
    };
    let files = project::DirectoryFiles::load(&project_root)?;
    let project = project::DirectoryProject::load(project_root, &files)?;

    let smtsolver = l
        .smtsolver
        .map(sspverif::util::smtsolver::process::ProcessSmtSolverBackend::new);
    project.latex(&smtsolver)?;
    Ok(())
}

fn format(f: &Format) -> Result<(), Error> {
    if let Some(input) = &f.input {
        sspverif::format::format_file(input)?;
    } else {
        let root = crate::project::directory::find_project_root();
        sspverif::format::format_file(&root?)?;
    }
    Ok(())
}

fn html(h: &Html) -> Result<(), Error> {
    let project_root = match &h.project {
        Some(path) => path.clone(),
        None => project::directory::find_project_root()?,
    };
    let files = project::DirectoryFiles::load(&project_root)?;
    let project = project::DirectoryProject::load(project_root.clone(), &files)?;

    let names: Vec<String> = match &h.theorem {
        Some(name) => {
            project
                .get_theorem(name)
                .ok_or_else(|| TheoremNotFound(name.clone()))?;
            vec![name.clone()]
        }
        None => project.theorems().map(String::from).collect(),
    };

    let out_dir = h
        .out
        .clone()
        .unwrap_or_else(|| project_root.join("_build/html"));
    std::fs::create_dir_all(&out_dir).map_err(|e| Error::Io(out_dir.clone(), e))?;
    let cache = project_root.join("_build/graph");
    let backend = sspverif::util::smtsolver::process::ProcessSmtSolverBackend::new(h.smtsolver);
    let backend = (!h.no_solver).then_some(&backend);

    for name in names {
        let theorem = project.get_theorem(&name).expect("listed theorem exists");
        let page = sspverif::writers::html::render_theorem_html(theorem, backend, &cache, h.lossy)?;
        let file = out_dir.join(format!("{name}.html"));
        std::fs::write(&file, page).map_err(|e| Error::Io(file.clone(), e))?;
        println!("{}", file.display());
    }
    Ok(())
}

fn main() -> miette::Result<()> {
    miette::set_hook(Box::new(|_| {
        Box::new(
            miette::MietteHandlerOpts::new()
                .show_related_errors_as_nested()
                .build(),
        )
    }))
    .unwrap();

    let cli = Cli::parse();

    let result = match &cli.command {
        Commands::Prove(p) => prove(p),
        Commands::Gamehops(p) => gamehops(p),
        Commands::Latex(l) => latex(l),
        Commands::Format(f) => format(f),
        Commands::Debug(d) => debug(d),
        Commands::Inline(i) => inline(i),
        Commands::Easycrypt(e) => easycrypt(e),
        Commands::Html(h) => html(h),
    };

    result.map_err(miette::Report::new)
}
