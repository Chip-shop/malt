use super::Value;
use std::collections::HashMap;

/// Unknown and high-impedance vectors remain unknown, including at time zero.
#[derive(Default, Debug)]
pub struct Trace {
    pub signals: Vec<(String, u8)>,
    pub times: Vec<u64>,
    pub frames: Vec<Vec<Option<Value>>>,
}
impl Trace {
    pub fn parse(text: &str) -> Result<Self, &'static str> {
        Self::decode(text, false)
    }
    /// EBMC also prints values for undeclared package constants and
    /// flattened memories wider than the supported scalar domain.
    pub fn parse_ebmc(text: &str) -> Result<Self, &'static str> {
        Self::decode(text, true)
    }
    fn decode(text: &str, ebmc: bool) -> Result<Self, &'static str> {
        // EBMC writes escaped hierarchy components with their terminating
        // space, even inside the VCD identifier. Keep it in the key so
        // distinct escaped paths do not alias.
        let mut rest = text;
        let mut words = std::iter::from_fn(|| {
            rest = rest.trim_ascii_start();
            let mut end = 0;
            loop {
                let part = rest[end..].split_ascii_whitespace().next()?;
                end += part.len();
                if !ebmc || !part.contains('\\') || !rest[end..].starts_with(" .") {
                    break;
                }
                end += 1;
            }
            let (word, tail) = rest.split_at(end);
            rest = tail;
            Some(word)
        });
        let mut result = Self::default();
        let mut ids: HashMap<&str, Vec<usize>> = HashMap::new();
        let mut scope = vec![];
        let mut state = vec![];
        let mut time = None;
        let mut definitions = true;
        while let Some(tok) = words.next() {
            match tok {
                "$dumpvars" | "$dumpon" | "$dumpoff" | "$dumpall" | "$end" => {}
                s if s.starts_with('$') => {
                    let mut args = vec![];
                    loop {
                        let w = words.next().ok_or("unterminated directive")?;
                        if w == "$end" {
                            break;
                        }
                        args.push(w)
                    }
                    match (s, args.as_slice()) {
                        ("$scope", [_, name]) => scope.push(*name),
                        ("$upscope", []) => {
                            scope.pop().ok_or("unmatched upscope")?;
                        }
                        ("$var", [_, width, id, name, ..]) if definitions => {
                            if ebmc && width.parse::<usize>().is_ok_and(|n| n > 128) {
                                ids.entry(id).or_default();
                                continue;
                            }
                            let width = width
                                .parse::<u8>()
                                .ok()
                                .filter(|w| (1..=128).contains(w))
                                .ok_or("invalid width")?;
                            ids.entry(id).or_default().push(state.len());
                            scope.push(*name);
                            result.signals.push((scope.join("."), width));
                            scope.pop();
                            state.push(None);
                        }
                        ("$enddefinitions", []) if scope.is_empty() => definitions = false,
                        ("$scope" | "$upscope" | "$var" | "$enddefinitions", _) => {
                            return Err("invalid header");
                        }
                        _ => {}
                    }
                }
                s if s.starts_with('#') => {
                    let next = s[1..].parse::<u64>().map_err(|_| "bad timestamp")?;
                    if let Some(t) = time.replace(next) {
                        if t > next {
                            return Err("non-monotone time");
                        }
                        if t < next {
                            result.times.push(t);
                            result.frames.push(state.clone())
                        }
                    }
                }
                s if !definitions && s.is_ascii() => {
                    time.get_or_insert(0);
                    let (bits, id) = if s.starts_with(['b', 'B']) {
                        (&s[1..], words.next().ok_or("missing id")?)
                    } else {
                        s.split_at(1)
                    };
                    if bits.is_empty() || !bits.bytes().all(|b| b"01xXzZ".contains(&b)) {
                        return Err("bad vector");
                    }
                    if ebmc && id.contains("::") && !ids.contains_key(id) {
                        continue;
                    }
                    let value = u128::from_str_radix(bits, 2).ok();
                    for &index in ids.get(id).ok_or("unknown id")? {
                        let width = result.signals[index].1;
                        if bits.len() > usize::from(width) {
                            return Err("oversize vector");
                        }
                        state[index] = value.and_then(|v| Value::new(width, v));
                    }
                }
                _ => return Err("bad VCD record"),
            }
        }
        if definitions {
            return Err("incomplete header");
        }
        if let Some(t) = time {
            result.times.push(t);
            result.frames.push(state)
        }
        Ok(result)
    }
    /// Pre-edge samples, before same-timestamp nonblocking updates.
    pub fn rising(&self, clock: usize) -> impl Iterator<Item = &[Option<Value>]> {
        self.frames.windows(2).filter_map(move |p| {
            let a = p[0].get(clock)?.as_ref()?;
            let b = p[1].get(clock)?.as_ref()?;
            (a.width() == 1 && a.bits() == 0 && b.bits() == 1).then_some(p[0].as_slice())
        })
    }
}
#[test]
fn vectors() {
    let v = "$scope module top $end $var wire 1 ! clk $end $var wire 64 # d [63:0] $end $var wire 64 # alias $end $upscope $end $enddefinitions $end #0 $dumpvars 0! b11 # $end #2 1! bx #";
    let t = Trace::parse(v).unwrap();
    assert_eq!(t.times, [0, 2]);
    assert_eq!(t.signals[1].0, "top.d");
    assert_eq!(t.rising(0).next().unwrap()[2].unwrap().bits(), 3);
    assert!(t.frames[1][1].is_none());
    assert!(Trace::parse(&format!("{v} #1")).is_err());
}

#[test]
fn escaped_ebmc_identifiers() {
    let v = r"$var wire 1 top.\a.b .c flag $end
             $var wire 2 top.\a .b.c data [1:0] $end
             $enddefinitions $end
             1top.\a.b .c
             b10 top.\a .b.c";
    let t = Trace::parse_ebmc(v).unwrap();
    assert_eq!(t.signals, [("flag".into(), 1), ("data".into(), 2)]);
    assert_eq!(t.frames[0], [Value::new(1, 1), Value::new(2, 2)]);
    assert!(Trace::parse(v).is_err());
}
