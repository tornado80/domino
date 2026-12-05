// SPDX-License-Identifier: MIT OR Apache-2.0

//! Symbolic-execution story 49: the scroll link of the lockstep viewer in a real browser.
//!
//! The test runs only when `DOMINO_CHROME` names a Chrome binary; without it, it is skipped.
//! It writes the lockstep page of `simple-KEM-example` (game hop 2, oracle `Run`), splices the
//! probe `tests/browser/link_probe.js` into it and loads it in headless Chrome
//! (`--headless=new --dump-dom`, a temporary profile). The probe checks the 8 cases of
//! `Link.interpolate` and, for each anchor of the node with the most anchors, that the
//! matched lines are level after a scroll of the left pane. It needs the `cvc5-lib` feature
//! (it runs `domino debug`); without the feature it is not built.

#![cfg(feature = "cvc5-lib")]

use std::path::{Path, PathBuf};
use std::process::Command;

const PROBE: &str = include_str!("browser/link_probe.js");
/// The element that the probe writes its result into.
const OUT_TAG: &str = "<pre id=\"probe-out\">";

fn copy_dir(src: &Path, dst: &Path) {
    std::fs::create_dir_all(dst).unwrap();
    for entry in std::fs::read_dir(src).unwrap().flatten() {
        let to = dst.join(entry.file_name());
        if entry.path().is_dir() {
            copy_dir(&entry.path(), &to);
        } else {
            std::fs::copy(entry.path(), to).unwrap();
        }
    }
}

/// The lockstep page of game hop 2, oracle `Run`, of a copy of `simple-KEM-example` in `dir`.
fn lockstep_page(dir: &Path) -> PathBuf {
    let project = dir.join("kem");
    copy_dir(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example-projects/simple-KEM-example"),
        &project,
    );
    let out = Command::new(env!("CARGO_BIN_EXE_domino"))
        .args(["debug", "--progress", "none", "--project"])
        .arg(&project)
        .args(["--theorem", "KEM_Proof", "--gamehop", "2", "--lockstep"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    project.join(
        "_build/debug/KEM_Proof/H1_kem_correctness_ideal-H2/Run/!all-claims!/lockstep_viewer.html",
    )
}

/// The DOM of `page` after headless Chrome ran its scripts, and Chrome's stderr.
fn dump_dom(chrome: &str, page: &Path, profile: &Path) -> (String, String) {
    let out = Command::new(chrome)
        .args([
            "--headless=new",
            "--disable-gpu",
            "--no-first-run",
            "--window-size=1400,500",
        ])
        .arg(format!("--user-data-dir={}", profile.display()))
        .args(["--virtual-time-budget=10000", "--dump-dom"])
        .arg(format!("file://{}", page.display()))
        .output()
        .unwrap();
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        format!("{}: {}", out.status, String::from_utf8_lossy(&out.stderr)),
    )
}

#[test]
fn the_lockstep_link_keeps_matched_lines_level_in_chrome() {
    let Some(chrome) = std::env::var("DOMINO_CHROME")
        .ok()
        .filter(|v| !v.is_empty())
    else {
        eprintln!("skipped: DOMINO_CHROME is not set");
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let html = std::fs::read_to_string(lockstep_page(dir.path())).unwrap();
    let probe_page = dir.path().join("probe.html");
    std::fs::write(
        &probe_page,
        html.replace("</body>", &format!("<script>{PROBE}</script></body>")),
    )
    .unwrap();
    let (dom, chrome_log) = dump_dom(&chrome, &probe_page, &dir.path().join("profile"));
    let Some(at) = dom.find(OUT_TAG) else {
        panic!("the probe did not run to its end; chrome: {chrome_log}");
    };
    let start = at + OUT_TAG.len();
    let result = &dom[start..start + dom[start..].find("</pre>").unwrap()];
    assert!(result.contains(r#""interpolate":[]"#), "{result}");
    assert!(result.contains(r#""errors":[]"#), "{result}");
    assert!(
        result.contains(r#""ok":true"#) && !result.contains(r#""ok":false"#),
        "{result}"
    );
    assert!(
        result.contains(r#""atLimit":false"#),
        "a pane moved freely: {result}"
    );
}
