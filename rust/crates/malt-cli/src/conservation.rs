use super::Conservation;
use malt_counter::mine::{Bank, Table};
use malt_ir::sim;
use malt_ir::{Verdict, formal::Oracle};
use slang_sys::ModuleInfo;
use std::{fs, io};

fn under(path: &str, root: &str) -> bool {
    root.is_empty()
        || path
            .strip_prefix(root)
            .is_some_and(|tail| tail.starts_with('.'))
}
fn parent<'a>(info: &'a ModuleInfo, path: &str) -> Option<&'a str> {
    info.order
        .iter()
        .map(String::as_str)
        .filter(|p| under(path, p) && *p != path)
        .max_by_key(|p| p.len())
}

/// Number columns in elaboration order. Names are used only for wiring.
fn interface(info: &ModuleInfo, goal: &str) -> io::Result<(Vec<(String, u8)>, Table)> {
    let owner = parent(info, goal).ok_or_else(|| io::Error::other("no goal instance"))?;
    let around = parent(info, owner).ok_or_else(|| io::Error::other("no parent instance"))?;
    let mut signals = vec![];
    let mut table = Table::default();
    fn add(signals: &mut Vec<(String, u8)>, name: &str, w: u64) -> usize {
        if let Some(id) = signals.iter().position(|(s, _)| s == name) {
            return id;
        }
        signals.push((name.into(), w as u8));
        signals.len() - 1
    }
    for path in info
        .order
        .iter()
        .filter(|s| *s != around)
        .map(String::as_str)
        .chain([around])
    {
        if path == around || parent(info, path) == Some(around) {
            for port in &info.instances[path].ports {
                if (1..=16).contains(&port.width) && !port.fixed {
                    let name = if path.is_empty() {
                        port.name.clone()
                    } else {
                        format!("{path}.{}", port.name)
                    };
                    add(&mut signals, &name, port.width);
                }
            }
        }
    }
    for (name, w, _) in &info.instances[around].state {
        if (1..=32).contains(w) {
            add(&mut signals, name, *w);
        }
    }

    table.words = signals.len();
    for path in &info.order {
        let inst = &info.instances[path];
        let local = under(path, around);
        for (name, w, n) in &inst.state {
            if *n == 0 {
                continue;
            }
            let indexes = inst
                .indexes
                .iter()
                .filter(|(_, w, k)| local && k == n && *w <= 32)
                .map(|(v, w, _)| add(&mut signals, v, *w))
                .collect::<Vec<_>>();
            table.indices.extend(&indexes);
            if *w > 64 || n == w || *n < 2 || w / n > 8 {
                continue;
            }
            let masks = inst
                .state
                .iter()
                .filter(|(_, b, k)| b == n && k == n)
                .map(|(v, b, _)| add(&mut signals, v, *b))
                .collect::<Vec<_>>();
            if masks.is_empty() && indexes.len() < 2 {
                continue;
            }
            table.banks.push(Bank {
                data: add(&mut signals, name, *w),
                len: *n as usize,
                indexes,
                masks,
            });
        }
    }
    table.indices.sort_unstable();
    table.indices.dedup();
    Ok((signals, table))
}

impl Conservation {
    pub fn conservation(&self, o: &Oracle, info: &ModuleInfo, goal: &str) -> io::Result<Verdict> {
        let (signals, table) = interface(
            info,
            goal.strip_prefix(&format!("{}.", o.design.top))
                .ok_or_else(|| io::Error::other("goal outside design"))?,
        )?;
        fs::write(
            o.work.join("interface"),
            format!(
                "{table:?}\n{}",
                signals
                    .iter()
                    .enumerate()
                    .map(|(i, (s, w))| format!("s{i} {w} {s}\n"))
                    .collect::<String>()
            ),
        )?;
        let rows = sim::simulate(
            o,
            info,
            &malt_ir::process::tool(self.verilator.clone(), "verilator"),
            &signals,
            self.traces.max(96),
            self.cycles
                .max(if table.banks.is_empty() { 3072 } else { 1024 }),
        )?;
        let pool = table
            .mine(&signals.iter().map(|(_, w)| *w).collect::<Vec<_>>(), &rows)
            .map_err(io::Error::other)?;
        fs::write(o.work.join("pool"), pool.listing())?;
        if self.mine_only {
            return Ok(Verdict::Unknown);
        }
        o.conserve(goal, &signals, &pool, self.certify)
    }
}
