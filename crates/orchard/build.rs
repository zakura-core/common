//! Stamp the opt-in synthetic trace example without requiring Git for ordinary builds.
#[cfg(not(feature = "hinoki-trace"))]
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
}

#[cfg(feature = "hinoki-trace")]
fn main() {
    use std::{env, path::Path, process::Command};

    fn git(args: &[&str]) -> String {
        let output = Command::new("git")
            .env("GIT_OPTIONAL_LOCKS", "0")
            .args(args)
            .output()
            .expect("run git for recorder provenance");
        assert!(output.status.success(), "git {args:?} failed");
        String::from_utf8(output.stdout).expect("Git provenance is UTF-8")
    }

    fn watch_git_path(name: &str) {
        let path = git(&["rev-parse", "--path-format=absolute", "--git-path", name]);
        println!("cargo:rerun-if-changed={}", path.trim());
    }

    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let version = Command::new(rustc).arg("-V").output().expect("run rustc");
    let version = String::from_utf8(version.stdout).expect("rustc -V is UTF-8");
    println!("cargo:rustc-env=RUSTC_ID={}", version.trim());
    // Crate archives and vendored source trees may have no Git metadata.
    if !Command::new("git")
        .args([
            "ls-files",
            "--error-unmatch",
            "examples/hinoki-trace/main.rs",
        ])
        .output()
        .is_ok_and(|o| o.status.success())
    {
        println!("cargo:rustc-env=ADAPTER=unknown");
        return;
    }
    for name in ["HEAD", "index", "packed-refs"] {
        watch_git_path(name);
    }
    let branch = Command::new("git")
        .args(["symbolic-ref", "--quiet", "HEAD"])
        .output()
        .expect("resolve the recorder branch");
    if branch.status.success() {
        let branch = String::from_utf8(branch.stdout).expect("branch name is UTF-8");
        watch_git_path(branch.trim());
    }
    // The dirty marker describes the whole checkout, including tracked files
    // outside the crates that are linked into this tool.
    let root = git(&["rev-parse", "--show-toplevel"]);
    let files = git(&["-C", root.trim_end(), "ls-files", "-z"]);
    for file in files.split_terminator('\0') {
        println!(
            "cargo:rerun-if-changed={}",
            Path::new(root.trim_end()).join(file).display()
        );
    }

    let revision = git(&["rev-parse", "HEAD"]);
    let dirty = git(&["status", "--porcelain", "--untracked-files=no"]);
    let suffix = if dirty.is_empty() { "" } else { "-dirty" };
    println!("cargo:rustc-env=ADAPTER={}{suffix}", revision.trim());
}
