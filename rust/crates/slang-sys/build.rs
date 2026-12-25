use std::{env, path::PathBuf, process::Command};
fn main() {
    println!("cargo:rustc-link-arg=-no-pie");
    for key in ["SLANG_ROOT", "SLANG_BUILD_DIR"] {
        println!("cargo:rerun-if-env-changed={key}");
    }
    println!("cargo:rerun-if-changed=bridge.cpp");
    let root=PathBuf::from(env::var("SLANG_ROOT").unwrap_or_else(|_|"/home/magna/Projects/Crisp/experiment/crisp-engineer-sol1-high/chip-shop-submodules-20261204/verify-crisp/src/components/slang".into()));
    let build = env::var_os("SLANG_BUILD_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("build"));
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut cc = Command::new("/opt/rh/gcc-toolset-14/root/usr/bin/g++");
    cc.args([
        "-std=c++20",
        "-O1",
        "-DNDEBUG",
        "-DSLANG_BOOST_SINGLE_HEADER",
        "-DSLANG_STATIC_DEFINE",
        "-DSLANG_USE_THREADS",
        "-fPIC",
    ]);
    for dir in [
        root.join("include"),
        root.join("external"),
        build.join("source"),
        build.join("_deps/fmt-src/include"),
    ] {
        cc.arg("-I").arg(dir);
    }
    assert!(
        cc.args(["-c", "bridge.cpp", "-o"])
            .arg(out.join("bridge.o"))
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new("ar")
            .current_dir(&out)
            .args(["rcs", "libbridge.a", "bridge.o"])
            .status()
            .unwrap()
            .success()
    );
    println!("cargo:rustc-link-search=native={}", out.display());
    println!(
        "cargo:rustc-link-search=native={}",
        build.join("lib64").display()
    );
    for lib in ["bridge", "svlang", "fmt"] {
        println!("cargo:rustc-link-lib=static={lib}");
    }
    println!("cargo:rustc-link-lib=stdc++");
}
