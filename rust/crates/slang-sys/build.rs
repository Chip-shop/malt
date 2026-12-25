use std::{env, path::PathBuf, process::Command};

fn main() {
    println!("cargo:rustc-link-arg=-no-pie");
    for key in ["SLANG_ROOT", "SLANG_BUILD_DIR", "CXX"] {
        println!("cargo:rerun-if-env-changed={key}");
    }
    println!("cargo:rerun-if-changed=bridge.cpp");

    let root = env::var_os("SLANG_ROOT")
        .map(PathBuf::from)
        .or_else(|| {
            let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR")?);
            let repo = manifest.parent()?.parent()?.parent()?;
            [repo.join(".deps/slang"), repo.join("../slang")]
                .into_iter()
                .find(|p| p.join("include/slang/syntax/SyntaxTree.h").is_file())
        })
        .expect(
            "SLANG_ROOT is not set and slang was not found under .deps/slang; \
             set SLANG_ROOT to a built slang checkout",
        );
    let build = env::var_os("SLANG_BUILD_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("build"));
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let cxx = env::var("CXX").unwrap_or_else(|_| "c++".into());

    let mut cc = Command::new(&cxx);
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
            .unwrap_or_else(|e| panic!("failed to invoke C++20 compiler `{cxx}`: {e}"))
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
    for libdir in [build.join("lib64"), build.join("lib")] {
        if libdir.is_dir() {
            println!("cargo:rustc-link-search=native={}", libdir.display());
        }
    }
    for lib in ["bridge", "svlang", "fmt"] {
        println!("cargo:rustc-link-lib=static={lib}");
    }
    println!("cargo:rustc-link-lib=stdc++");
}
