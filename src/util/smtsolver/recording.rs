//! The recording solver: an exploration solver that can hand out fresh solvers.
//!
//! [`RecordingSolver`] forwards every command to the solver it wraps (the *exploration solver*,
//! driven incrementally with `push`/`pop`) and records what is live on its stack: the text of each
//! frame (a `pop` drops the top frame) and the options set. [`FreshSolver::fresh`] gives a new
//! solver from the same backend, with the same options, loaded with the live stack as flat
//! assertions and no `push`. A query whose `check-sat` is the first on such a solver cannot be
//! polluted by the state that earlier `check-sat`s left in the exploration solver (an earlier
//! query can turn `unsat` into `unknown`, never the reverse).

use std::fmt::{self, Write as _};

use super::{Result, SmtSolver, SmtSolverBackend, SmtSolverResponse};
use crate::util::smtmodel::SmtModel;
use crate::writers::smt::exprs::SmtExpr;

/// A solver that can give a fresh solver loaded with its own live stack.
pub trait FreshSolver: SmtSolver {
    type Fresh: SmtSolver;

    /// A new solver, with the same options, holding the live stack as flat assertions.
    fn fresh(&self) -> Result<Self::Fresh>;

    /// What [`FreshSolver::fresh`] loads, as text: the `smt/` query files are written from it.
    fn live(&self) -> LiveStack<'_>;
}

/// The live stack of a [`RecordingSolver`]: the options set, and the text of each live frame
/// (`frames[0]` is level 0, the base frame). It is exactly what [`FreshSolver::fresh`] loads.
#[derive(Debug, Clone, Copy)]
pub struct LiveStack<'a> {
    pub options: &'a [(String, String)],
    pub frames: &'a [String],
}

impl LiveStack<'_> {
    /// The options as `set-option` commands, one per line.
    pub fn options_text(&self) -> String {
        self.options
            .iter()
            .map(|(key, value)| format!("(set-option :{key} {value})\n"))
            .collect()
    }

    /// Level 0: the base frame.
    pub fn base(&self) -> &str {
        self.frames.first().map_or("", String::as_str)
    }

    /// Every live frame above level 0, flat (no `push`).
    pub fn above_base(&self) -> String {
        self.frames.iter().skip(1).map(String::as_str).collect()
    }

    /// The whole stack as one text: the options, then every live frame, flat.
    pub fn text(&self) -> String {
        format!(
            "{}{}{}",
            self.options_text(),
            self.base(),
            self.above_base()
        )
    }
}

/// Wraps the backend's solver, forwards every command to it, and records its live stack.
pub struct RecordingSolver<'b, B: SmtSolverBackend> {
    backend: &'b B,
    inner: B::Solver,
    /// The text of each live frame; `frames[0]` is level 0 and is never popped.
    frames: Vec<String>,
    /// The options set, in order, each key once (the last value wins).
    options: Vec<(String, String)>,
}

impl<'b, B: SmtSolverBackend> RecordingSolver<'b, B> {
    pub fn new(backend: &'b B) -> Result<Self> {
        Ok(Self::wrap(backend, backend.new_smtsolver()?))
    }

    pub fn with_transcript<W: std::io::Write + Send + Sync + 'static>(
        backend: &'b B,
        write: W,
    ) -> Result<Self> {
        Ok(Self::wrap(
            backend,
            backend.new_smtsolver_with_transcript(write)?,
        ))
    }

    fn wrap(backend: &'b B, inner: B::Solver) -> Self {
        Self {
            backend,
            inner,
            frames: vec![String::new()],
            options: Vec::new(),
        }
    }

    fn top(&mut self) -> &mut String {
        self.frames.last_mut().expect("level 0 is never popped")
    }
}

impl<B: SmtSolverBackend> FreshSolver for RecordingSolver<'_, B> {
    type Fresh = B::Solver;

    fn fresh(&self) -> Result<B::Solver> {
        let mut solver = self.backend.new_smtsolver()?;
        for (key, value) in &self.options {
            solver.set_option(key, value)?;
        }
        for frame in self.frames.iter().filter(|frame| !frame.is_empty()) {
            solver.write_str(frame)?;
        }
        Ok(solver)
    }

    fn live(&self) -> LiveStack<'_> {
        LiveStack {
            options: &self.options,
            frames: &self.frames,
        }
    }
}

impl<B: SmtSolverBackend> SmtSolver for RecordingSolver<'_, B> {
    fn write_smt<I: Into<SmtExpr>>(&mut self, expr: I) -> Result<()> {
        let text = expr.into().to_string();
        self.inner.write_str(&text)?;
        let top = self.top();
        top.push_str(&text);
        top.push('\n');
        Ok(())
    }

    fn check_sat(&mut self) -> Result<SmtSolverResponse> {
        self.inner.check_sat()
    }

    fn get_model(&mut self) -> Result<(String, SmtModel)> {
        self.inner.get_model()
    }

    fn push(&mut self) -> Result<()> {
        self.inner.push()?;
        self.frames.push(String::new());
        Ok(())
    }

    fn pop(&mut self) -> Result<()> {
        self.inner.pop()?;
        if self.frames.len() > 1 {
            self.frames.pop();
        }
        Ok(())
    }

    fn set_option(&mut self, key: &str, value: &str) -> Result<()> {
        self.inner.set_option(key, value)?;
        match self.options.iter_mut().find(|(k, _)| k == key) {
            Some(option) => option.1 = value.to_string(),
            None => self.options.push((key.to_string(), value.to_string())),
        }
        Ok(())
    }

    fn close(&mut self) {
        self.inner.close();
    }
}

impl<B: SmtSolverBackend> fmt::Write for RecordingSolver<'_, B> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.inner.write_str(s)?;
        self.top().push_str(s);
        Ok(())
    }
}

#[cfg(test)]
pub(crate) mod test {
    use std::cell::RefCell;
    use std::fmt;
    use std::rc::Rc;

    use super::*;

    /// One command a [`LogSolver`] received.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(crate) enum Command {
        Text(String),
        Push,
        Pop,
        Option(String, String),
        CheckSat,
    }

    /// Test fake: each solver logs its commands; the backend keeps every solver's log, in the
    /// order the solvers were made.
    #[derive(Default)]
    pub(crate) struct LogBackend {
        pub(crate) logs: RefCell<Vec<Rc<RefCell<Vec<Command>>>>>,
    }

    pub(crate) struct LogSolver(Rc<RefCell<Vec<Command>>>);

    impl SmtSolverBackend for LogBackend {
        type Solver = LogSolver;

        fn new_smtsolver(&self) -> Result<LogSolver> {
            let log = Rc::new(RefCell::new(Vec::new()));
            self.logs.borrow_mut().push(log.clone());
            Ok(LogSolver(log))
        }

        fn new_smtsolver_with_transcript<W: std::io::Write + Send + Sync + 'static>(
            &self,
            _: W,
        ) -> Result<LogSolver> {
            self.new_smtsolver()
        }
    }

    impl SmtSolver for LogSolver {
        fn write_smt<I: Into<SmtExpr>>(&mut self, expr: I) -> Result<()> {
            self.0
                .borrow_mut()
                .push(Command::Text(expr.into().to_string()));
            Ok(())
        }
        fn check_sat(&mut self) -> Result<SmtSolverResponse> {
            self.0.borrow_mut().push(Command::CheckSat);
            Ok(SmtSolverResponse::Unknown)
        }
        fn get_model(&mut self) -> Result<(String, SmtModel)> {
            Err(super::super::Error::SolverError("no model".into()))
        }
        fn push(&mut self) -> Result<()> {
            self.0.borrow_mut().push(Command::Push);
            Ok(())
        }
        fn pop(&mut self) -> Result<()> {
            self.0.borrow_mut().push(Command::Pop);
            Ok(())
        }
        fn set_option(&mut self, key: &str, value: &str) -> Result<()> {
            self.0
                .borrow_mut()
                .push(Command::Option(key.into(), value.into()));
            Ok(())
        }
        fn close(&mut self) {}
    }

    impl fmt::Write for LogSolver {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            self.0.borrow_mut().push(Command::Text(s.into()));
            Ok(())
        }
    }

    /// Test fake: a real backend whose solvers count their `check-sat`s. `checks` holds, for
    /// each `check-sat`, the index of its solver (in the order the solvers were made) and how
    /// many `check-sat`s that solver had answered before.
    pub(crate) struct CountingBackend<B> {
        pub(crate) inner: B,
        made: Rc<RefCell<usize>>,
        pub(crate) checks: Rc<RefCell<Vec<(usize, usize)>>>,
    }

    impl<B> CountingBackend<B> {
        pub(crate) fn new(inner: B) -> Self {
            Self {
                inner,
                made: Rc::default(),
                checks: Rc::default(),
            }
        }

        /// The solvers made so far; the first is the exploration solver.
        pub(crate) fn solvers(&self) -> usize {
            *self.made.borrow()
        }

        /// The solvers made after the exploration solver.
        pub(crate) fn fresh_solvers(&self) -> usize {
            self.solvers().saturating_sub(1)
        }

        /// Every `check-sat` on a solver other than the first is the first on its solver, and
        /// every such solver answered exactly one. Returns the `check-sat`s of the first solver.
        pub(crate) fn assert_terminal_queries_fresh(&self) -> usize {
            let checks = self.checks.borrow();
            for &(solver, before) in checks.iter().filter(|(solver, _)| *solver > 0) {
                assert_eq!(before, 0, "solver {solver} answered a second check-sat");
            }
            let fresh = checks.iter().filter(|(solver, _)| *solver > 0).count();
            assert_eq!(fresh, self.fresh_solvers());
            checks.iter().filter(|(solver, _)| *solver == 0).count()
        }
    }

    pub(crate) struct CountingSolver<S> {
        inner: S,
        index: usize,
        answered: usize,
        checks: Rc<RefCell<Vec<(usize, usize)>>>,
    }

    impl<B: SmtSolverBackend> CountingBackend<B> {
        fn wrap(&self, inner: B::Solver) -> CountingSolver<B::Solver> {
            let mut made = self.made.borrow_mut();
            *made += 1;
            CountingSolver {
                inner,
                index: *made - 1,
                answered: 0,
                checks: self.checks.clone(),
            }
        }
    }

    impl<B: SmtSolverBackend> SmtSolverBackend for CountingBackend<B> {
        type Solver = CountingSolver<B::Solver>;

        fn new_smtsolver(&self) -> Result<Self::Solver> {
            Ok(self.wrap(self.inner.new_smtsolver()?))
        }

        fn new_smtsolver_with_transcript<W: std::io::Write + Send + Sync + 'static>(
            &self,
            write: W,
        ) -> Result<Self::Solver> {
            Ok(self.wrap(self.inner.new_smtsolver_with_transcript(write)?))
        }
    }

    impl<S: SmtSolver> SmtSolver for CountingSolver<S> {
        fn write_smt<I: Into<SmtExpr>>(&mut self, expr: I) -> Result<()> {
            self.inner.write_smt(expr)
        }
        fn check_sat(&mut self) -> Result<SmtSolverResponse> {
            self.checks.borrow_mut().push((self.index, self.answered));
            self.answered += 1;
            self.inner.check_sat()
        }
        fn get_model(&mut self) -> Result<(String, SmtModel)> {
            self.inner.get_model()
        }
        fn push(&mut self) -> Result<()> {
            self.inner.push()
        }
        fn pop(&mut self) -> Result<()> {
            self.inner.pop()
        }
        fn set_option(&mut self, key: &str, value: &str) -> Result<()> {
            self.inner.set_option(key, value)
        }
        fn close(&mut self) {
            self.inner.close()
        }
    }

    impl<S: SmtSolver> fmt::Write for CountingSolver<S> {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            self.inner.write_str(s)
        }
    }

    fn atom(text: &str) -> SmtExpr {
        SmtExpr::Atom(text.to_string())
    }

    #[test]
    fn fresh_loads_the_live_stack_flat_with_the_options() {
        let backend = LogBackend::default();
        let mut solver = RecordingSolver::new(&backend).unwrap();
        solver.set_option("tlimit-per", "5000").unwrap();
        solver.set_option("produce-models", "true").unwrap();
        solver.write_smt(atom("a")).unwrap();
        solver.push().unwrap();
        solver.write_smt(atom("b")).unwrap();
        solver.pop().unwrap();
        solver.push().unwrap();
        solver.write_smt(atom("c")).unwrap();

        let mut fresh = solver.fresh().unwrap();
        fresh.check_sat().unwrap();

        let logs = backend.logs.borrow();
        assert_eq!(logs.len(), 2, "one exploration solver, one fresh solver");
        assert_eq!(
            *logs[1].borrow(),
            vec![
                Command::Option("tlimit-per".into(), "5000".into()),
                Command::Option("produce-models".into(), "true".into()),
                Command::Text("a\n".into()),
                Command::Text("c\n".into()),
                Command::CheckSat,
            ]
        );
        // the exploration solver got everything, in order, and no check-sat
        let explored = logs[0].borrow();
        assert_eq!(explored.iter().filter(|c| **c == Command::Push).count(), 2);
        assert_eq!(explored.iter().filter(|c| **c == Command::Pop).count(), 1);
        assert!(!explored.contains(&Command::CheckSat));
    }

    #[test]
    fn the_live_text_is_what_fresh_loads() {
        let backend = LogBackend::default();
        let mut solver = RecordingSolver::new(&backend).unwrap();
        solver.set_option("tlimit-per", "5000").unwrap();
        solver.write_smt(atom("a")).unwrap();
        solver.push().unwrap();
        solver.write_smt(atom("b")).unwrap();
        solver.pop().unwrap();
        solver.push().unwrap();
        solver.write_smt(atom("c")).unwrap();

        let live = solver.live();
        assert_eq!(live.options_text(), "(set-option :tlimit-per 5000)\n");
        assert_eq!(live.base(), "a\n");
        assert_eq!(live.above_base(), "c\n");
        assert_eq!(live.text(), "(set-option :tlimit-per 5000)\na\nc\n");
        assert!(!live.text().contains("push"));
    }

    #[test]
    fn a_pop_at_level_zero_keeps_the_base() {
        let backend = LogBackend::default();
        let mut solver = RecordingSolver::new(&backend).unwrap();
        solver.write_smt(atom("a")).unwrap();
        solver.pop().unwrap();
        let _ = solver.fresh().unwrap();
        let logs = backend.logs.borrow();
        assert!(logs[1].borrow().contains(&Command::Text("a\n".into())));
    }

    #[test]
    fn each_fresh_solver_answers_one_check_sat() {
        let backend = CountingBackend::new(LogBackend::default());
        let mut solver = RecordingSolver::new(&backend).unwrap();
        solver.write_smt(atom("a")).unwrap();
        solver.check_sat().unwrap();
        solver.fresh().unwrap().check_sat().unwrap();
        solver.fresh().unwrap().check_sat().unwrap();
        assert_eq!(backend.solvers(), 3);
        assert_eq!(backend.assert_terminal_queries_fresh(), 1);
    }
}
