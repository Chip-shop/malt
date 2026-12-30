//! Slang owns the elaboration arena. Only copied metadata crosses into callers.
use std::{
    collections::BTreeMap,
    ffi::{CStr, CString, c_char, c_void},
    ops::Range,
    path::{Path, PathBuf},
};
type Str = *const c_char;
#[repr(C)]
struct Row {
    tag: Str,
    owner: Str,
    name: Str,
    value: Str,
    a: u64,
    b: u64,
}
unsafe extern "C" {
    fn slang_ffi_read(
        top: Str,
        files: *const Str,
        n: usize,
        inc: *const Str,
        ni: usize,
        defs: *const Str,
        nd: usize,
        preprocess: bool,
        relaxed: bool,
        rows: *mut *const Row,
        len: *mut usize,
    ) -> *mut c_void;
    fn slang_ffi_result_free(owner: *mut c_void);
}
struct Owner(*mut c_void);
impl Drop for Owner {
    fn drop(&mut self) {
        unsafe { slang_ffi_result_free(self.0) }
    }
}
/// Ordered SystemVerilog paths, include directories and macro definitions.
#[derive(Debug, Default, Clone)]
pub struct Sources {
    pub files: Vec<String>,
    pub includes: Vec<String>,
    pub defines: Vec<String>,
    pub relaxed: bool,
}
#[derive(Debug, Clone)]
pub struct Slice {
    pub select: String,
    pub width: u64,
    pub lsb: u64,
    pub signed: bool,
}
#[derive(Debug, Clone)]
pub struct Port {
    pub name: String,
    pub direction: String,
    pub width: u64,
    pub signed: bool,
    pub slices: Vec<Slice>,
    pub decl: Option<String>,
    pub leaves: Vec<(String, u64)>,
    pub drivers: Vec<String>,
    pub fixed: bool,
}
#[derive(Default, Debug, Clone)]
pub struct ElaboratedInstance {
    pub path: String,
    pub module: String,
    pub ports: Vec<Port>,
    pub has_assume: bool,
    /// Labeled assertions and their bound signal references. Empty label collects assumptions.
    pub references: BTreeMap<String, Vec<String>>,
    /// Parent actual to child output, in top-relative paths.
    pub outputs: Vec<(String, String)>,
    pub combinational: Vec<String>,
    /// Relative hierarchical name, packed width, outer dimension.
    pub state: Vec<(String, u64, u64)>,
    pub indexes: Vec<(String, u64, u64)>,
    /// All (target, source) pairs in top-relative paths.
    pub gates: Vec<(String, String)>,
    pub comb_gates: Vec<(String, String)>,
    pub clocked_gates: Vec<(String, String)>,
    /// Edge triggers and outer clocked branch controls, relative to the top.
    pub controls: Vec<String>,
    pub free_regs: BTreeMap<String, (String, u64)>,
    pub variables: BTreeMap<String, (u64, bool)>,
    pub parameters: BTreeMap<String, String>,
}
impl ElaboratedInstance {
    fn control(&self, choices: &[&str]) -> Option<&str> {
        self.ports
            .iter()
            .filter(|p| p.width == 1 && p.direction == "input")
            .find(|p| choices.contains(&p.name.as_str()))
            .map(|p| p.name.as_str())
    }
    pub fn clock(&self) -> Option<&str> {
        self.control(&["clk", "clk_i", "clock", "clock_i", "aclk", "CK", "CLK"])
    }
    pub fn reset(&self) -> Option<(&str, bool)> {
        let n = self.control(&[
            "rst", "rst_i", "reset", "reset_i", "rst_n", "rst_ni", "reset_n", "reset_ni", "aresetn",
        ])?;
        Some((n, n.ends_with('n') || n.ends_with("ni")))
    }
}
#[derive(Debug)]
pub struct Span {
    pub file: PathBuf,
    pub name: String,
    pub start: usize,
    pub endmodule: usize,
}
/// Owned elaboration metadata. Instance paths are relative to the top
/// and the empty path denotes the top itself.
#[derive(Default, Debug)]
pub struct ModuleInfo {
    pub order: Vec<String>,
    pub widths: BTreeMap<String, u64>,
    pub instances: BTreeMap<String, ElaboratedInstance>,
    pub spans: Vec<Span>,
    edits: Vec<(PathBuf, Range<usize>, bool)>,
    macros: bool,
    source: Option<(String, String)>,
}
impl ModuleInfo {
    pub fn top(&self) -> Option<&ElaboratedInstance> {
        self.instances.get("")
    }
    pub fn insert(&self, file: &Path, module: &str, addition: &str) -> Result<String, String> {
        let file = file.canonicalize().map_err(|e| e.to_string())?;
        let matches: Vec<_> = self
            .spans
            .iter()
            .filter(|s| s.file == file && s.name == module)
            .collect();
        let [span] = matches.as_slice() else {
            return Err("missing or ambiguous module".into());
        };
        let mut text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
        if text.get(span.endmodule..span.endmodule + 9) != Some("endmodule") {
            return Err("invalid endmodule span".into());
        }
        text.insert_str(span.endmodule, &format!("\n{addition}\n"));
        Ok(text)
    }
    /// Produces simulation input only. Macro expansions cannot be spliced safely.
    pub fn strip(&self, file: &Path) -> Result<String, String> {
        if self.macros {
            return Err("macro-generated assertion".into());
        }
        let file = file.canonicalize().map_err(|e| e.to_string())?;
        let mut text = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
        for (path, range, member) in self.edits.iter().rev() {
            if *path == file {
                if text.get(range.clone()).is_none() {
                    return Err("invalid assertion range".into());
                }
                text.replace_range(range.clone(), if *member { " " } else { ";" });
            }
        }
        Ok(text)
    }
}
impl Sources {
    /// Return the explicit or unique root name and a standalone compilation
    /// unit with includes and macros expanded in source order.
    pub fn preprocess(&self, top: Option<&str>) -> Result<(String, String), String> {
        self.load(top, true)?
            .source
            .ok_or_else(|| "missing preprocessed source".into())
    }
    /// Parse source locations, elaborating the design when a top is provided.
    pub fn read(&self, top: Option<&str>) -> Result<ModuleInfo, String> {
        self.load(top, false)
    }
    fn load(&self, top: Option<&str>, preprocess: bool) -> Result<ModuleInfo, String> {
        if self.files.is_empty() {
            return Err("missing source files".into());
        }
        let mut includes = self.includes.clone();
        for f in &self.files {
            if let Some(p) = Path::new(f).parent() {
                includes.push(p.display().to_string())
            }
        }
        let defs: Vec<_> = self
            .defines
            .iter()
            .map(|s| {
                if s.contains('=') {
                    s.clone()
                } else {
                    format!("{s}=")
                }
            })
            .collect();
        let strings = self
            .files
            .iter()
            .chain(&includes)
            .chain(&defs)
            .map(|s| CString::new(s.as_str()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())?;
        let ptrs: Vec<_> = strings.iter().map(|s| s.as_ptr()).collect();
        let (files, rest) = ptrs.split_at(self.files.len());
        let (inc, defs) = rest.split_at(includes.len());
        let top = top
            .map(CString::new)
            .transpose()
            .map_err(|e| e.to_string())?;
        let mut len = 0;
        let mut rows = std::ptr::null();
        let owner = Owner(unsafe {
            slang_ffi_read(
                top.as_ref().map_or(std::ptr::null(), |s| s.as_ptr()),
                files.as_ptr(),
                files.len(),
                inc.as_ptr(),
                inc.len(),
                defs.as_ptr(),
                defs.len(),
                preprocess,
                self.relaxed,
                &mut rows,
                &mut len,
            )
        });
        if owner.0.is_null() {
            return Err("Slang bridge failed".into());
        }
        let mut result = ModuleInfo::default();
        if len == 0 {
            return Ok(result);
        }
        // SAFETY: the owner retains all rows and NUL-terminated strings until the loop finishes.
        for r in unsafe { std::slice::from_raw_parts(rows, len) } {
            let copy = |p| unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned();
            let (tag, key, name, value) = (copy(r.tag), copy(r.owner), copy(r.name), copy(r.value));
            let (width, signed) = (r.a, r.b != 0);
            match tag.as_str() {
                "error" => return Err(name),
                "source" => result.source = Some((key, name)),
                "net" => {
                    result.widths.insert(name, width);
                }
                "macro" => result.macros = true,
                "module" => result.spans.push(Span {
                    file: key.into(),
                    name,
                    start: r.a as usize,
                    endmodule: r.b as usize,
                }),
                "strip" => {
                    result
                        .edits
                        .push((key.into(), r.a as usize..r.b as usize, name == "member"))
                }
                "instance" => {
                    result.order.push(key.clone());
                    result.instances.insert(
                        key.clone(),
                        ElaboratedInstance {
                            path: key,
                            module: name,
                            ..Default::default()
                        },
                    );
                }
                _ => {
                    let inst = result.instances.get_mut(&key).ok_or("invalid instance")?;
                    match tag.as_str() {
                        "state" => inst.state.push((name, width, r.b)),
                        "index" => inst.indexes.push((name, width, r.b)),
                        "reference" => inst.references.entry(name).or_default().push(value),
                        "output" => inst.outputs.push((name, value)),
                        "comb" => inst.combinational.push(name),
                        "gate" => inst.gates.push((name, value)),
                        "comb_gate" => inst.comb_gates.push((name, value)),
                        "clocked_gate" => inst.clocked_gates.push((name, value)),
                        "control" => inst.controls.push(name),
                        "assume" => inst.has_assume = true,
                        "fixed" => inst.ports.last_mut().ok_or("missing fixed port")?.fixed = true,
                        "port" => inst.ports.push(Port {
                            name,
                            direction: value,
                            width,
                            signed,
                            slices: vec![],
                            decl: None,
                            leaves: vec![],
                            drivers: vec![],
                            fixed: false,
                        }),
                        "decl" => {
                            inst.ports.last_mut().ok_or("missing decl port")?.decl = Some(value)
                        }
                        "leaf" => inst
                            .ports
                            .last_mut()
                            .ok_or("missing leaf port")?
                            .leaves
                            .push((value, width)),
                        "slice" | "signed" => inst
                            .ports
                            .last_mut()
                            .ok_or("invalid slice")?
                            .slices
                            .push(Slice {
                                select: value,
                                width,
                                lsb: r.b,
                                signed: tag == "signed",
                            }),
                        "driver" => inst
                            .ports
                            .iter_mut()
                            .find(|p| p.name == name)
                            .ok_or("invalid driver")?
                            .drivers
                            .push(value),
                        "param" => {
                            inst.parameters.insert(name, value);
                        }
                        "attribute" | "variable" => {
                            if tag == "variable" {
                                inst.variables.insert(name.clone(), (width, signed));
                            }
                            if !value.is_empty() {
                                inst.free_regs.insert(name, (value, width));
                            }
                        }
                        _ => return Err("unknown bridge record".into()),
                    }
                }
            }
        }
        for i in result.instances.values_mut() {
            i.controls.sort();
            i.controls.dedup();
            for p in &mut i.ports {
                p.slices.sort_by_key(|s| s.lsb)
            }
        }
        result.edits.sort_by_key(|e| e.1.start);
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn hierarchy_and_splices() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("top.sv");
        let child = dir.path().join("child.sv");
        std::fs::write(&child,"typedef struct packed {logic [3:0] data; logic flag;} msg; module leaf(input msg [1:0] x, output msg [1:0] y); assign y=x; endmodule").unwrap();
        std::fs::write(&path,"module top(input logic clk,rst_n); (* anyseq *) logic [9:0] a; wire [9:0] b,c; leaf u(a,b); assign c=~b; leaf v(c,); `EMPTY check_a: assert property (@(posedge clk) a==a); always_comb if(rst_n) assume(a!=0); endmodule").unwrap();
        let src = Sources {
            files: vec![child.display().to_string(), path.display().to_string()],
            defines: vec!["EMPTY".into()],
            ..Default::default()
        };
        let info = src.read(Some("top")).unwrap();
        let p = &info.instances["v"].ports[0];
        assert_eq!(p.drivers, ["u"]);
        assert_eq!(info.instances["u"].outputs, [("b".into(), "u.y".into())]);
        assert!(info.top().unwrap().references["check_a"].contains(&"a".into()));
        assert_eq!(p.slices[0].select, "[0].flag");
        assert_eq!(p.slices[3].lsb, 6);
        assert_eq!(info.top().unwrap().free_regs["a"].1, 10);
        assert_eq!(info.top().unwrap().reset(), Some(("rst_n", true)));
        assert!(
            info.insert(&path, "top", "wire extra;")
                .unwrap()
                .contains("extra;\nendmodule")
        );
        let plain = info.strip(&path).unwrap();
        assert!(!plain.contains("assert") && !plain.contains("assume"));
        std::fs::write(path, plain).unwrap();
        src.read(Some("top")).unwrap();
    }
    #[test]
    fn relaxed_elaboration_allows_wide_indexed_select() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.sv");
        std::fs::write(
            &path,
            "module top(input logic [1:0] x, input logic i, output wire [3:0] y);
                assign y = x[i +: 4];
            endmodule",
        )
        .unwrap();
        let mut src = Sources {
            files: vec![path.display().to_string()],
            ..Default::default()
        };
        assert!(src.read(Some("top")).is_err());
        src.relaxed = true;
        src.read(Some("top")).unwrap();
    }

    #[test]
    fn relaxed_elaboration_keeps_range_errors() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.sv");
        let mut src = Sources {
            files: vec![path.display().to_string()],
            ..Default::default()
        };
        let rtl = "module sample_unit(output wire y);
          typedef enum logic [1:0] { A = 3'd2 } kind_t;
          assign y = later;
          wire later = 1'b1;
        endmodule";
        std::fs::write(&path, rtl).unwrap();
        assert!(src.read(Some("sample_unit")).is_err());
        src.relaxed = true;
        src.read(Some("sample_unit")).unwrap();
        src.preprocess(None).unwrap();
        std::fs::write(&path, rtl.replace("3'd2", "3'd4")).unwrap();
        assert!(src.read(Some("sample_unit")).is_err());
    }

    fn elaborate(rtl: &str) -> ModuleInfo {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("top.sv");
        std::fs::write(&path, rtl).unwrap();
        Sources {
            files: vec![path.display().to_string()],
            ..Default::default()
        }
        .read(Some("top"))
        .unwrap()
    }

    fn check_gates(rtl: &str, expected: &[(&str, &[&str])]) {
        let mut gates = elaborate(rtl).top().unwrap().gates.clone();
        gates.sort();
        let expected: Vec<_> = expected
            .iter()
            .flat_map(|(lhs, deps)| deps.iter().map(|rhs| (lhs.to_string(), rhs.to_string())))
            .collect();
        assert_eq!(gates, expected);
    }

    #[test]
    fn clocked_feedback_and_controls() {
        let info = elaborate(
            "module top(input logic hclk, arst_ni, clear, sel, rf);
                logic wb, fwd, sample, startup;
                wire alu_out = ~fwd;
                always_comb fwd = sel ? wb : rf;
                always_ff @(posedge hclk or negedge arst_ni)
                    if (!arst_ni) wb <= 0; else wb <= alu_out;
                always @(posedge hclk) begin
                    if (clear) sample <= 0; else sample <= rf;
                end
                initial startup = rf;
                final startup = sel;
            endmodule",
        );
        let top = info.top().unwrap();
        assert_eq!(top.controls, ["arst_ni", "clear", "hclk"]);
        assert!(top.comb_gates.contains(&("fwd".into(), "wb".into())));
        assert!(top.comb_gates.contains(&("alu_out".into(), "fwd".into())));
        let feedback = ("wb".into(), "alu_out".into());
        assert!(top.clocked_gates.contains(&feedback));
        assert!(!top.comb_gates.contains(&feedback));
        assert!(!top.gates.iter().any(|(lhs, _)| lhs == "startup"));
        let mut union = top.comb_gates.clone();
        union.extend_from_slice(&top.clocked_gates);
        union.sort();
        let mut gates = top.gates.clone();
        gates.sort();
        assert_eq!(gates, union);
    }

    #[test]
    fn aggregate_writes_and_output_selectors() {
        let info = elaborate(
            "module leaf(output logic q); assign q = 1; endmodule
            module top(input logic clk, idx, x, d, input logic [1:0] y);
                typedef struct packed {logic field;} item;
                item s;
                item [1:0] arr; item sink[2];
                logic a, b;
                always_ff @(posedge clk) begin
                    s.field <= x;
                    {a,b} <= y;
                    arr[idx].field <= d;
                end
                leaf u(.q(sink[1].field));
            endmodule",
        );
        let top = info.top().unwrap();
        for (lhs, rhs) in [
            ("s", "x"),
            ("a", "y"),
            ("b", "y"),
            ("arr", "d"),
            ("arr", "idx"),
        ] {
            assert!(top.state.iter().any(|(name, _, _)| name == lhs));
            assert!(top.clocked_gates.contains(&(lhs.into(), rhs.into())));
        }
        assert!(!top.gates.iter().any(|(lhs, _)| lhs == "idx"));
        assert_eq!(info.instances["u"].outputs, [("sink".into(), "u.q".into())]);
        assert!(top.comb_gates.contains(&("sink".into(), "u.q".into())));
    }

    #[test]
    fn generated_properties_and_hierarchical_writes() {
        let info = elaborate(
            "module child(input logic clk);
                wire w;
                if (0) begin : dead
                    assume property (@(posedge clk) w);
                    bogus: assert property (@(posedge clk) w);
                end
                for (genvar i=0; i<2; i++) begin : gen
                    p: assert property (@(posedge clk) w);
                    always_comb begin : checks
                        q: assert(w);
                    end
                end
            endmodule
            module top(input logic clk, x);
                child u_child(clk);
                assign u_child.w = x;
            endmodule",
        );
        let child = &info.instances["u_child"];
        assert!(!child.has_assume);
        assert_eq!(child.references.len(), 4);
        for i in 0..2 {
            for label in ["p", "checks.q"] {
                assert!(
                    child.references[&format!("gen[{i}].{label}")].contains(&"u_child.w".into())
                );
            }
        }
        assert!(child.comb_gates.contains(&("u_child.w".into(), "x".into())));
        assert!(
            child
                .comb_gates
                .contains(&("u_child.clk".into(), "clk".into()))
        );
    }

    #[test]
    fn independent_clocked_assignments() {
        check_gates(
            "module top(input logic clk, rst, x, y, output logic a, b);
                always_ff @(posedge clk or posedge rst) begin
                    a <= x;
                    b <= y;
                end
            endmodule",
            &[("a", &["clk", "rst", "x"]), ("b", &["clk", "rst", "y"])],
        );
    }

    #[test]
    fn nested_controls_stop_at_their_branches() {
        check_gates(
            "module top(input logic en, sel, key, x, y, z, output logic a, b, c);
                always_comb begin
                    if (en) case (sel)
                        key: a = x;
                        default: a = 0;
                    endcase
                    else b = y;
                    c = z;
                end
            endmodule",
            &[
                ("a", &["en", "key", "sel", "x"]),
                ("b", &["en", "y"]),
                ("c", &["z"]),
            ],
        );
    }

    #[test]
    fn indexed_targets_read_only_their_selectors() {
        check_gates(
            "module top(input logic clk, idx, din, x, y);
                logic mem[2], b, flag;
                struct packed {logic [1:0] data;} words[2];
                always_ff @(posedge clk) begin
                    mem[idx] <= din;
                    {words[idx].data[x], flag} <= {din, din};
                    b <= y;
                end
            endmodule",
            &[
                ("b", &["clk", "y"]),
                ("flag", &["clk", "din", "idx", "x"]),
                ("mem", &["clk", "din", "idx"]),
                ("words", &["clk", "din", "idx", "x"]),
            ],
        );
    }

    #[test]
    fn local_temporaries_forward_dependencies() {
        check_gates(
            "module top(input logic x, y, output logic a, b);
                always_comb begin
                    automatic logic seed = x;
                    logic tmp;
                    tmp = seed;
                    a = tmp;
                    b = y;
                end
            endmodule",
            &[("a", &["x"]), ("b", &["y"])],
        );
    }

    #[test]
    fn loop_headers_and_events_are_scoped() {
        check_gates(
            "module top(input logic clk, start, stop, stride, x, y, input logic items[2]);
                logic a, b, c, d, e, f, g;
                always begin
                    for (int i = start; i < stop; i = i + stride) a = x;
                    @(posedge clk) b = y;
                    while (x) c = 0;
                    do d = 0; while (y);
                    repeat (stop) e = 0;
                    foreach (items[j]) f = 0;
                    g = 0;
                end
            endmodule",
            &[
                ("a", &["start", "stop", "stride", "x"]),
                ("b", &["clk", "y"]),
                ("c", &["x"]),
                ("d", &["y"]),
                ("e", &["stop"]),
                ("f", &["items"]),
            ],
        );
    }

    #[test]
    fn unpacked_aggregate_dependencies() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("agg.sv");
        std::fs::write(
            &path,
            "typedef struct { logic [7:0] a; logic en; } req_t;
            module bank(input logic clk, input req_t req, input logic [1:0] idx, output logic [7:0] out);
                req_t saved;
                logic [7:0] mem [0:3];
                always_ff @(posedge clk) begin
                    saved <= req;
                    if (saved.en) mem[idx] <= saved.a;
                    out <= mem[idx];
                end
            endmodule",
        )
        .unwrap();
        let info = Sources {
            files: vec![path.display().to_string()],
            ..Default::default()
        }
        .read(Some("bank"))
        .unwrap();
        let gates = &info.top().unwrap().gates;
        assert!(gates.contains(&("saved".into(), "req".into())));
        assert!(gates.contains(&("mem".into(), "saved".into())));
        assert!(gates.contains(&("mem".into(), "idx".into())));
        assert!(gates.contains(&("out".into(), "mem".into())));
        assert!(!gates.iter().any(|(lhs, _)| lhs == "idx"));
    }

    #[test]
    fn host_rtl() {
        let Some(root_os) = std::env::var_os("MALT_OSS_REPOS") else {
            return;
        };
        let root = Path::new(&root_os);
        if !root.exists() {
            return;
        }
        let files = [
            "common_cells/src/cc_binary_to_gray.sv",
            "common_cells/src/cc_gray_to_binary.sv",
            "ibex/rtl/ibex_counter.sv",
        ]
        .map(|f| root.join(f).display().to_string())
        .to_vec();
        let src = Sources {
            files,
            ..Default::default()
        };
        for top in ["cc_gray_to_binary", "cc_binary_to_gray", "ibex_counter"] {
            assert_eq!(src.read(Some(top)).unwrap().top().unwrap().module, top)
        }
        assert!(src.read(Some("missing")).is_err());
    }
}
