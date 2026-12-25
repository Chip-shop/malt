fn main() {
    println!("cargo:rerun-if-env-changed=CADICAL_LIB_DIR");
    let dir=std::env::var("CADICAL_LIB_DIR").unwrap_or_else(|_|"/home/magna/Projects/Crisp/experiment/crisp-engineer-sol1-high/chip-shop-submodules-20261204/verify-crisp/src/components/cvc5/packages/1.4.2/lib".into());
    println!("cargo:rustc-link-search=native={dir}");
    println!("cargo:rustc-link-lib=static=cadical");
    println!("cargo:rustc-link-lib=stdc++");
}
