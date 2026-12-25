use std::{env, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-env-changed=CADICAL_LIB_DIR");
    let dir = env::var_os("CADICAL_LIB_DIR")
        .map(PathBuf::from)
        .or_else(|| {
            let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR")?);
            let repo = manifest.parent()?.parent()?.parent()?;
            [
                repo.join(".deps/cadical/lib"),
                repo.join(".deps/cadical/build"),
                repo.join("../cadical/build"),
            ]
            .into_iter()
            .find(|p| p.join("libcadical.a").is_file())
        })
        .expect(
            "CADICAL_LIB_DIR is not set and libcadical.a was not found under .deps/cadical; \
             set CADICAL_LIB_DIR to the directory containing libcadical.a",
        );
    println!("cargo:rustc-link-search=native={}", dir.display());
    println!("cargo:rustc-link-lib=static=cadical");
    println!("cargo:rustc-link-lib=stdc++");
}
