//! Check partial input assignments against reset and the environment alone.
//! Frame and input indices start at zero, using the frontend's live input order.
//! With --bad-core, require the first property to fail at LAST_FRAME and
//! minimize the selected environment assumptions instead of input pins.
use logicrs::{Lit, satif::Satif};
use rIC3::transys::{Transys, TransysIf, unroll::TransysUnroll};
use std::{env, io, path::PathBuf};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let usage = || {
        io::Error::other(
            "usage: check_prefix MODEL LAST_FRAME [FRAME,INPUT,BIT ... | --bad-core [FRAME,CONSTRAINT ...]]",
        )
    };
    let path = PathBuf::from(args.next().ok_or_else(usage)?);
    let last: usize = args.next().ok_or_else(usage)?.parse()?;
    let (ts, _) = rIC3::frontend::frontend_from_model(&path)?.ts();
    let mut args = args.peekable();
    if args.next_if(|arg| arg == "--bad-core").is_some() {
        let mut selected = Vec::new();
        for arg in args {
            let (frame, index) = arg.split_once(',').ok_or_else(usage)?;
            let (frame, index) = (frame.parse::<usize>()?, index.parse::<usize>()?);
            if frame > last || index >= ts.constraint.len() {
                return Err(usage().into());
            }
            selected.push((frame, index));
        }
        if selected.is_empty() {
            selected.extend((0..=last).flat_map(|k| (0..ts.constraint.len()).map(move |i| (k, i))));
        }
        match bad_core(&ts, last, &selected)? {
            None => println!("SAT for bad[0] at frame {last} under selected constraints"),
            Some(core) => {
                println!("UNSAT for bad[0] at frame {last}, subset-minimal constraint conflict");
                for (frame, index) in core {
                    println!("{frame},{index}");
                }
            }
        }
        return Ok(());
    }
    let mut u = TransysUnroll::new(&ts);
    let mut solver = cadical::CaDiCaL::new();
    ts.load_init(&mut solver);
    let mut pins = Vec::new();
    for arg in args {
        let fields = arg.split(',').collect::<Vec<_>>();
        let [frame, input, bit] = fields[..] else {
            return Err(usage().into());
        };
        let frame: usize = frame.parse()?;
        let input: usize = input.parse()?;
        if frame > last || input >= ts.input.len() || !matches!(bit, "0" | "1") {
            return Err(usage().into());
        }
        pins.push((frame, ts.input[input].lit().not_if(bit == "0"), arg));
    }
    for frame in 0..=last {
        u.unroll_to(frame);
        u.load_trans(&mut solver, frame, true);
    }
    let assignments = pins
        .into_iter()
        .map(|(k, l, arg)| (u.lit_next(l, k), arg))
        .collect::<Vec<_>>();
    match conflict(&mut solver, &assignments) {
        None => println!("SAT through frame {last}"),
        Some(core) => {
            println!("UNSAT through frame {last}, subset-minimal input conflict");
            for i in core {
                println!("{}", assignments[i].1);
            }
        }
    }
    Ok(())
}

type Constraint = (usize, usize);

fn bad_core(
    ts: &Transys,
    last: usize,
    selected: &[Constraint],
) -> io::Result<Option<Vec<Constraint>>> {
    let bad = *ts
        .bad
        .first()
        .ok_or_else(|| io::Error::other("missing bad[0]"))?;
    let mut u = TransysUnroll::new(ts);
    let mut solver = cadical::CaDiCaL::new();
    ts.load_init(&mut solver);
    u.unroll_to(last);
    solver.new_var_to(u.max_var);
    solver.add_clause(&[Lit::TRUE]);
    // Keep both directions of every definition reachable from the query.
    // A latch at k needs its driver at k-1, not the other logic at k.
    let mut roots = vec![Vec::new(); last + 1];
    roots[last].push(bad.var());
    roots[0].extend(ts.init.values().map(|lit| lit.var()));
    for &(k, i) in selected {
        roots[k].push(ts.constraint[i].var());
    }
    let mut clause = Vec::new();
    for k in (0..=last).rev() {
        for v in ts.rel.fanins(roots[k].drain(..)) {
            if k > 0 && ts.is_latch(v) {
                roots[k - 1].push(ts.var_next(v));
            }
            for c in &ts.rel[v] {
                clause.clear();
                clause.extend(u.lits_next(c.iter(), k));
                solver.add_clause(&clause);
            }
        }
    }
    solver.add_clause(&[u.lit_next(bad, last)]);
    let assumptions = selected
        .iter()
        .map(|&(k, i)| (u.lit_next(ts.constraint[i], k), (k, i)))
        .collect::<Vec<_>>();
    Ok(conflict(&mut solver, &assumptions)
        .map(|indices| indices.into_iter().map(|i| assumptions[i].1).collect()))
}

fn conflict<T>(solver: &mut impl Satif, pins: &[(Lit, T)]) -> Option<Vec<usize>> {
    let mut assumptions = pins.iter().map(|p| p.0).collect::<Vec<_>>();
    if solver.solve(&assumptions) {
        return None;
    }
    // Start with the failed assumptions. Most pins in a long trace are irrelevant.
    let mut indices = (0..pins.len())
        .filter(|&i| solver.unsat_has(pins[i].0))
        .collect::<Vec<_>>();
    assumptions.clear();
    assumptions.extend(indices.iter().map(|&i| pins[i].0));
    // A deletion that gave SAT stays SAT after dropping more assumptions.
    for j in (0..indices.len()).rev() {
        let l = assumptions.remove(j);
        if solver.solve(&assumptions) {
            assumptions.insert(j, l);
        } else {
            indices.remove(j);
        }
    }
    Some(indices)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bad_core_tracks_frame_and_polarity_and_allows_relaxation() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        let x = ts.new_var();
        ts.add_input(i);
        ts.add_latch(x, Some(Lit::FALSE), i.lit());
        ts.bad.push(x.lit());
        ts.constraint.push(!i.lit());
        assert_eq!(bad_core(&ts, 0, &[(0, 0)]).unwrap(), Some(vec![]));
        assert_eq!(bad_core(&ts, 1, &[(1, 0)]).unwrap(), None);
        assert_eq!(
            bad_core(&ts, 1, &[(0, 0), (1, 0), (0, 0)]).unwrap(),
            Some(vec![(0, 0)])
        );
    }

    #[test]
    fn bad_core_preserves_symbolic_initialization_and_inverted_updates() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        let x = ts.new_var();
        ts.add_input(a);
        ts.add_input(b);
        let init = ts.rel.new_and([a.lit(), b.lit()]);
        ts.add_latch(x, Some(init), !x.lit());
        assert!(bad_core(&ts, 0, &[]).is_err());
        ts.bad.push(x.lit());
        ts.constraint.push(a.lit());
        ts.constraint.push(b.lit());
        let pins = [(0, 0), (0, 1)];
        assert_eq!(bad_core(&ts, 1, &pins).unwrap(), Some(pins.to_vec()));
        assert_eq!(bad_core(&ts, 1, &pins[..1]).unwrap(), None);
        assert_eq!(bad_core(&ts, 1, &pins[1..]).unwrap(), None);
        assert_eq!(bad_core(&ts, 2, &pins).unwrap(), None);
    }

    #[test]
    fn distinguishes_inconsistent_environment_from_conflicting_pins() {
        let mut solver = cadical::CaDiCaL::new();
        solver.new_var();
        let x = solver.new_var().lit();
        let y = solver.new_var().lit();
        let z = solver.new_var().lit();
        solver.add_clause(&[!x, !y]);
        let pins = [(z, ()), (x, ()), (y, ())];
        assert_eq!(conflict(&mut solver, &pins), Some(vec![1, 2]));
        assert_eq!(conflict(&mut solver, &pins[..2]), None);
        solver.add_clause(&[x]);
        solver.add_clause(&[y]);
        assert_eq!(conflict(&mut solver, &pins), Some(vec![]));
    }
}
