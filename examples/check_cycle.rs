//! Verify a sequence of state predicates on the unmodified AIG.
//! Starting at reset, each two-step window must be safe and lead into
//! the next predicate. The last predicate must lead back into itself.
use aig::Aig;

use logicrs::Lit;
use rIC3::transys::Transys;
use std::{env, fs, process::ExitCode};

use rIC3::ic3::delayed::{Stage, verify};

// One CNF clause per line. Signed latch positions are one-based in file
// order. Inputs, internal gates and auxiliary variables are never allowed.
fn parse(ts: &Transys, text: &str) -> Result<Vec<Stage>, String> {
    let mut stages: Vec<Stage> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "stage" {
            stages.push(Vec::new());
            continue;
        }
        let stage = stages.last_mut().ok_or("missing stage header")?;
        let mut clause = vec![];
        for token in line.split_whitespace() {
            let invalid = || format!("invalid latch {token} on line {}", i + 1);
            let n = token.parse::<isize>().map_err(|_| invalid())?;
            let j = n.unsigned_abs().checked_sub(1).ok_or_else(invalid)?;
            clause.push(ts.latch.get(j).ok_or_else(invalid)?.lit().not_if(n < 0));
        }
        stage.push(clause);
    }
    if stages.is_empty() || stages.iter().any(Vec::is_empty) {
        return Err("expected at least one clause per stage".into());
    }
    Ok(stages)
}

// Turn a two-step invariant into a one-step AIGER witness. Even states
// belong to reset or one of the checked stages. At odd steps a saved copy
// of the preceding inputs and state must justify the current latches.
fn export(src: &Aig, stages: &[Stage], raw: &[u8]) -> Aig {
    let mut proof = src.clone();
    let even = proof.new_latch(Lit::FALSE, Some(Lit::TRUE)).lit();
    proof.latchs.last_mut().unwrap().next = !even;
    let mut prev = vec![Lit::FALSE; src.nodes.len()];
    for v in src
        .inputs
        .iter()
        .copied()
        .chain(src.latchs.iter().map(|l| l.input))
    {
        prev[*v as usize] = proof.new_latch(v.lit(), None).lit();
    }
    for (id, node) in src.nodes.iter().enumerate() {
        if node.is_and() {
            let at = |l: Lit| prev[*l.var() as usize].not_if(!l.polarity());
            prev[id] = proof.new_and_node(at(node.fanin0()), at(node.fanin1()));
        }
    }
    let past = |l: Lit| prev[*l.var() as usize].not_if(!l.polarity());
    let mut valid = |old: bool| {
        let at = |l: Lit| if old { past(l) } else { l };
        let init = src
            .latchs
            .iter()
            .filter_map(|l| Some(at(l.input.lit()).not_if(!l.init?.try_constant()?)));
        let mut choices = vec![proof.new_ands_node(init)];
        for stage in stages {
            let clauses = stage
                .iter()
                .map(|c| proof.new_ors_node(c.iter().copied().map(at)))
                .collect::<Vec<_>>();
            choices.push(proof.new_ands_node(clauses));
        }
        proof.new_ors_node(choices)
    };
    let now = valid(false);
    let previous = valid(true);
    let mut history = vec![previous];
    history.extend(src.constraints.iter().copied().map(past));
    for l in &src.latchs {
        history.push(proof.new_eq_node(l.input.lit(), past(l.next)));
    }
    let justified = proof.new_ands_node(history);
    let mut errors = src.bads.clone();
    errors.push(proof.new_and_node(even, !now));
    errors.push(proof.new_and_node(!even, !justified));
    proof.bads = vec![proof.new_ors_node(errors)];
    let mut proof = proof.reencode();
    // The AIGER parser compacts ASCII variable numbers. Recover original
    // input and latch literals from the already validated definition rows.
    let mut rows = raw.split(|&b| b == b'\n').skip(1);
    for (i, v) in src
        .inputs
        .iter()
        .copied()
        .chain(src.latchs.iter().map(|l| l.input))
        .enumerate()
    {
        let literal = if raw.starts_with(b"aag ") {
            let line = std::str::from_utf8(rows.next().unwrap()).unwrap();
            line.split_ascii_whitespace()
                .next()
                .unwrap()
                .parse::<u32>()
                .unwrap()
        } else {
            *v * 2
        };
        let wire = if i < src.inputs.len() {
            proof.inputs[i]
        } else {
            proof.latchs[i - src.inputs.len()].input
        };
        proof.set_symbol(wire, &format!("= {literal}"));
    }
    proof
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().collect();
    let local = args.get(3).is_some_and(|s| s == "--local");
    let offset = 3 + usize::from(local);
    let output = match args.get(offset..) {
        Some([]) => None,
        Some([flag, path]) if flag == "--export" => Some(path),
        _ => {
            return Err(
                "usage: check_cycle MODEL.aig PROOF [--local] [--export WITNESS.aag]".into(),
            );
        }
    };
    let raw = fs::read(&args[1]).map_err(|e| e.to_string())?;
    let aig = Aig::read_aiger(&raw).map_err(|e| e.to_string())?;
    if !aig.outputs.is_empty() || !aig.justice.is_empty() || !aig.fairness.is_empty() {
        return Err(
            "expected AIGER bad properties without other outputs or liveness conditions".into(),
        );
    }
    let ts = Transys::from_aig(&aig, false);
    let stages = parse(
        &ts,
        &fs::read_to_string(&args[2]).map_err(|e| e.to_string())?,
    )?;
    verify(&ts, &stages, local, || false)?;
    if let Some(path) = output {
        let f = fs::File::create(path).map_err(|e| e.to_string())?;
        export(&aig, &stages, &raw)
            .write_aiger(f, true)
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => {
            println!("verified");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cadical::CaDiCaL;
    use logicrs::satif::Satif;
    use rIC3::{
        ic3::delayed::locally_closed,
        transys::{TransysIf, unroll::TransysUnroll},
    };

    fn check(ts: &Transys, stages: &[Stage]) -> Result<(), String> {
        let result = verify(ts, stages, false, || false);
        assert_eq!(result, verify(ts, stages, true, || false));
        result
    }

    fn shift() -> Transys {
        let mut ts = Transys::new();
        let q = ts.new_var();
        let b = ts.new_var();
        let c = ts.new_var();
        ts.add_latch(q, Some(Lit::FALSE), Lit::TRUE);
        ts.add_latch(b, Some(Lit::FALSE), q.lit());
        ts.add_latch(c, Some(Lit::FALSE), b.lit());
        ts.bad.push(ts.rel.new_and([!q.lit(), c.lit()]));
        ts
    }

    #[test]
    fn reaches_final_stage_and_preserves_it() {
        let ts = shift();
        let proof = parse(&ts, "stage\n1\n2\n-3\nstage\n1\n2\n3").unwrap();
        check(&ts, &proof).unwrap();
        assert!(locally_closed(&ts, &proof[1], &|| false));
        assert!(check(&ts, &proof[..1]).unwrap_err().contains("stage 1"));
        assert!(check(&ts, &proof[1..]).unwrap_err().contains("stage 0"));
    }

    #[test]
    fn export_preserves_sparse_ascii_wire_numbers() {
        let raw = b"aag 9 1 1 0 0 1\n8\n18 18 0\n18\n";
        let src = Aig::read_aiger(raw).unwrap();
        let stages = parse(&Transys::from_aig(&src, false), "stage\n-1").unwrap();
        let witness = export(&src, &stages, raw);
        assert_eq!(witness.symbols[&witness.inputs[0]], "= 8");
        assert_eq!(witness.symbols[&witness.latchs[0].input], "= 18");
    }

    #[test]
    fn exported_history_is_inductive_in_one_step() {
        let mut src = Aig::new();
        let enable = src.new_input().lit();
        src.constraints.push(enable);
        let x = src.new_latch(enable, Some(Lit::FALSE)).lit();
        let y = src.new_latch(x, Some(Lit::FALSE)).lit();
        let z = src.new_latch(y, Some(Lit::FALSE)).lit();
        let bad = src.new_and_node(!x, z);
        src.bads.push(bad);
        let ts = Transys::from_aig(&src, false);
        let stages = parse(&ts, "stage\n1\n2\n-3\nstage\n1\n2\n3").unwrap();
        check(&ts, &stages).unwrap();
        let mut raw = vec![];
        src.write_aiger(&mut raw, false).unwrap();
        let witness = export(&src, &stages, &raw);
        assert_eq!(witness.symbols.len(), 4);
        assert_eq!(witness.symbols[&witness.latchs[2].input], "= 8");
        let ts = Transys::from_aig(&witness, false);
        let mut u = TransysUnroll::new(&ts);
        u.unroll_to(1);
        let mut init = CaDiCaL::new();
        ts.load_init(&mut init);
        u.load_trans(&mut init, 0, true);
        assert!(init.solve(&[]));
        assert!(!init.solve(&[ts.bad[0]]));
        let mut step = CaDiCaL::new();
        u.load_trans(&mut step, 0, true);
        u.load_trans(&mut step, 1, true);
        assert!(step.solve(&[!ts.bad[0]]));
        assert!(!step.solve(&[!ts.bad[0], u.lit_next(ts.bad[0], 1)]));
    }

    #[test]
    fn all_two_bit_transitions_match_explicit_reachability() {
        // Each byte encodes a total transition function on four states.
        // Forbid one state at a time and enumerate all legal sources.
        for table in 0u32..256 {
            let step = |s: u32| (table >> (2 * s)) & 3;
            let mut ts = Transys::new();
            let x = ts.new_var();
            let y = ts.new_var();
            let cubes = (0..4)
                .map(|s| {
                    ts.rel
                        .new_and([x.lit().not_if(s & 1 == 0), y.lit().not_if(s & 2 == 0)])
                })
                .collect::<Vec<_>>();
            for (bit, v) in [x, y].into_iter().enumerate() {
                let next = ts.rel.new_or(
                    (0..4)
                        .filter(|&s| step(s) & (1 << bit) != 0)
                        .map(|s| cubes[s as usize]),
                );
                ts.add_latch(v, Some(Lit::FALSE), next);
            }
            ts.bad.push(Lit::FALSE);
            for excluded in 0..4 {
                let clause = vec![
                    x.lit().not_if(excluded & 1 != 0),
                    y.lit().not_if(excluded & 2 != 0),
                ];
                let closed = (0..4).all(|s| s == excluded || step(step(s)) != excluded);
                let stage = vec![clause];
                assert_eq!(
                    locally_closed(&ts, &stage, &|| false),
                    closed,
                    "{table} {excluded}"
                );
                assert_eq!(
                    check(&ts, &[stage]).is_ok(),
                    closed && step(step(0)) != excluded
                );
            }
        }
    }

    #[test]
    fn checks_error_before_an_impossible_continuation() {
        let mut ts = shift();
        let q = ts.latch[0].lit();
        ts.constraint.push(!q);
        ts.bad.push(!q);
        let p = parse(&ts, "stage\n1").unwrap();
        assert!(check(&ts, &p).unwrap_err().contains("bad[1] at offset 0"));
        ts.constraint.clear();
        ts.bad[1] = q;
        assert!(check(&ts, &p).unwrap_err().contains("offset 1"));
    }

    #[test]
    fn checks_partial_batch_and_free_reset_bits() {
        let mut ts = shift();
        let bit = ts.new_var();
        ts.add_latch(bit, None, bit.lit());
        let proof = format!("stage\n{}4\n", "1 -1\n".repeat(128));
        assert!(
            check(&ts, &parse(&ts, &proof).unwrap())
                .unwrap_err()
                .contains("clause 129")
        );
    }

    #[test]
    fn rejects_non_latches_and_empty_stages() {
        let ts = shift();
        for s in ["", "stage", "1", "stage\n0", "stage\n-4", "stage\n1\nstage"] {
            assert!(parse(&ts, s).is_err());
        }
    }
}
