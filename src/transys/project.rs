//! Synthesize one local state table shared by multiple guarded latch groups.
//! The seed is an untrusted combinational predicate on the latches. Check the
//! resulting candidate against the original property before accepting it.
use aig::Aig;
use cadical::CaDiCaL;
use logicrs::{Lit, satif::Satif};
use std::collections::{BTreeSet, HashMap};

type Words = BTreeSet<u32>;

fn lookup(map: &[Lit], x: Lit) -> Lit {
    map[usize::from(x.var())].not_if(!x.polarity())
}

// Bind the leaves before encoding any gates. AAG gate order need not be topological.
fn encode(s: &mut CaDiCaL, a: &Aig, leaves: &[Lit]) -> Vec<Lit> {
    assert_eq!(leaves.len(), a.inputs.len() + a.latchs.len());
    let mut map = vec![Lit::FALSE; a.nodes.len()];
    let ports = a.inputs.iter().chain(a.latchs.iter().map(|r| &r.input));
    for (port, &value) in ports.zip(leaves) {
        map[usize::from(*port)] = value;
    }
    for (i, node) in a.nodes.iter().enumerate() {
        if node.is_and() {
            map[i] = s.new_var().lit();
        }
    }
    for (i, node) in a.nodes.iter().enumerate() {
        if node.is_and() {
            let z = map[i];
            let x = lookup(&map, node.fanin0);
            let y = lookup(&map, node.fanin1);
            s.add_clause(&[!z, x]);
            s.add_clause(&[!z, y]);
            s.add_clause(&[z, !x, !y]);
        }
    }
    for &c in &a.constraints {
        s.add_clause(&[lookup(&map, c)]);
    }
    map
}

fn frame(s: &mut CaDiCaL, a: &Aig, state: &[Lit]) -> Vec<Lit> {
    let mut leaves: Vec<_> = a.inputs.iter().map(|_| s.new_var().lit()).collect();
    leaves.extend_from_slice(state);
    encode(s, a, &leaves)
}

// Choose any active group and copy it to a single SAT word. Blocking this
// word excludes it for every group, without fixing any unrelated state bit.
fn collect(
    s: &mut CaDiCaL,
    groups: &[Vec<usize>],
    state: &[Lit],
    seen: &mut Words,
    stop: &impl Fn(usize) -> bool,
) -> Result<(), &'static str> {
    let bits: Vec<_> = (1..groups[0].len()).map(|_| s.new_var().lit()).collect();
    // Disable the whole enumeration when checking the global relation.
    let enable = s.new_var().lit();
    let mut choices = vec![!enable];
    for group in groups {
        let sel = s.new_var().lit();
        choices.push(sel);
        s.add_clause(&[!sel, state[group[0] - 1]]);
        for (&bit, &index) in bits.iter().zip(&group[1..]) {
            let x = state[index - 1];
            s.add_clause(&[!sel, !bit, x]);
            s.add_clause(&[!sel, bit, !x]);
        }
    }
    s.add_clause(&choices);
    let block = |s: &mut CaDiCaL, word: u32| {
        let mut clause: Vec<_> = bits
            .iter()
            .enumerate()
            .map(|(i, &x)| x.not_if(word & (1 << i) != 0))
            .collect();
        clause.push(!enable);
        s.add_clause(&clause);
    };
    for &word in seen.iter() {
        block(s, word);
    }
    while s
        .solve_limited(&[enable], 50_000)
        .ok_or("projection conflict budget exhausted")?
    {
        if seen.len() >= 4096 || stop(seen.len()) {
            return Err("projection interrupted or too large");
        }
        let mut word = 0;
        for (i, &bit) in bits.iter().enumerate() {
            word |= u32::from(s.sat_value(bit).ok_or("undefined projected bit")?) << i;
        }
        if !seen.insert(word) {
            return Err("duplicate projection");
        }
        block(s, word);
    }
    s.add_clause(&[!enable]);
    Ok(())
}

// Intern equal subtrees so the table is a reduced decision diagram.
fn table(
    a: &mut Aig,
    bits: &[usize],
    words: &[u32],
    nodes: &mut HashMap<(usize, Lit, Lit), Lit>,
) -> Lit {
    if words.is_empty() {
        return Lit::FALSE;
    }
    let Some((&index, rest)) = bits.split_last() else {
        return Lit::TRUE;
    };
    let split = words.partition_point(|v| v & (1 << rest.len()) == 0);
    let lo = table(a, rest, &words[..split], nodes);
    let hi = table(a, rest, &words[split..], nodes);
    if lo == hi {
        return lo;
    }
    *nodes.entry((index, lo, hi)).or_insert_with(|| {
        let x = a.inputs[index - 1].lit();
        let left = a.new_and_node(!x, lo);
        let right = a.new_and_node(x, hi);
        a.new_or_node(left, right)
    })
}

fn candidate(seed: &Aig, groups: &[Vec<usize>], seen: &Words) -> Aig {
    let mut a = seed.clone();
    let words: Vec<_> = seen.iter().copied().collect();
    let mut nodes = HashMap::new();
    for group in groups {
        let active = a.inputs[group[0] - 1].lit();
        let ok = table(&mut a, &group[1..], &words, &mut nodes);
        let guard = a.new_imply_node(active, ok);
        a.outputs[0] = a.new_and_node(a.outputs[0], guard);
    }
    a
}

fn solver() -> CaDiCaL {
    let mut s = CaDiCaL::new();
    s.new_var();
    s.add_clause(&[Lit::TRUE]);
    s
}

/// Each row gives the one-based indices of an active flag and local fields.
/// The callback can stop the search at the current number of distinct states.
/// Success returns a candidate for an independent check on the original model.
pub fn project(
    model: &Aig,
    seed: &Aig,
    groups: &[Vec<usize>],
    stop: &impl Fn(usize) -> bool,
) -> Result<Aig, &'static str> {
    let n = model.latchs.len();
    if seed.inputs.len() != n
        || !seed.latchs.is_empty()
        || seed.outputs.len() != 1
        || !seed.constraints.is_empty()
        || !seed.bads.is_empty()
        || !seed.justice.is_empty()
        || !seed.fairness.is_empty()
    {
        return Err("expected a single combinational output over the model latches");
    }
    if groups.is_empty()
        || !(2..=33).contains(&groups[0].len())
        || groups
            .iter()
            .any(|g| g.len() != groups[0].len() || g.iter().any(|i| !(1..=n).contains(i)))
    {
        return Err("expected rows of one guard and 1 to 32 latch indices, starting at 1");
    }

    let mut seen = Words::new();
    {
        let mut s = solver();
        let init: Vec<_> = model
            .latchs
            .iter()
            .map(|r| r.init.unwrap_or_else(|| s.new_var().lit()))
            .collect();
        frame(&mut s, model, &init);
        let base = encode(&mut s, seed, &init);
        if s.solve_limited(&[!lookup(&base, seed.outputs[0])], 50_000)
            .ok_or("initial projection conflict budget exhausted")?
        {
            return Err("seed excludes a legal initial state");
        }
        collect(&mut s, groups, &init, &mut seen, stop)?;
    }
    for _ in 0..32 {
        let before = seen.len();
        log::debug!("projection has {before} local states");
        if stop(before) {
            return Err("projection interrupted");
        }
        let inv = candidate(seed, groups, &seen);
        let mut s = solver();
        let state: Vec<_> = (0..n).map(|_| s.new_var().lit()).collect();
        let pre = encode(&mut s, &inv, &state);
        s.add_clause(&[lookup(&pre, inv.outputs[0])]);
        let cur = frame(&mut s, model, &state);
        let next: Vec<_> = model.latchs.iter().map(|r| lookup(&cur, r.next)).collect();
        frame(&mut s, model, &next);
        collect(&mut s, groups, &next, &mut seen, stop)?;
        if before != seen.len() {
            continue;
        }
        // Do not constrain the successor by the seed. Its preservation
        // must be checked even for transitions to entirely inactive groups.
        let post = encode(&mut s, seed, &next);
        if s.solve_limited(&[!lookup(&post, seed.outputs[0])], 100_000) != Some(false) {
            return Err("the current abstraction does not preserve the seed");
        }
        return Ok(inv);
    }
    Err("projection did not converge")
}

#[cfg(test)]
mod tests {
    use super::*;
    fn project(m: &Aig, seed: &Aig, groups: &[Vec<usize>]) -> Result<Aig, &'static str> {
        super::project(m, seed, groups, &|_| false)
    }

    fn seed(n: usize) -> Aig {
        let mut a = Aig::new();
        for _ in 0..n {
            a.new_input();
        }
        a.outputs.push(Lit::TRUE);
        a
    }

    fn holds(inv: &Aig, word: &[bool]) -> bool {
        let mut s = solver();
        let inputs: Vec<_> = word.iter().map(|&x| Lit::constant(x)).collect();
        let gates = encode(&mut s, inv, &inputs);
        s.solve(&[lookup(&gates, inv.outputs[0])])
    }

    #[test]
    fn shares_initial_and_successor_words_across_groups() {
        let mut model = Aig::new();
        for (init, next) in [
            (true, true),
            (false, false),
            (false, false),
            (false, true),
            (true, false),
            (true, true),
        ] {
            model.new_latch(Lit::constant(next), Some(Lit::constant(init)));
        }
        let groups = [vec![1, 2, 3], vec![4, 5, 6]];
        let inv = project(&model, &seed(6), &groups).unwrap();
        // 00 is present initially, 01 only after the second group activates.
        // The initial inactive 11 must never enter the table.
        for word in 0..64 {
            let b: Vec<_> = (0..6).map(|i| word & (1 << i) != 0).collect();
            assert_eq!(holds(&inv, &b), !(b[0] && b[1] || b[3] && b[4]));
        }
    }

    #[test]
    fn rejects_seed_even_when_no_group_is_active() {
        let mut model = Aig::new();
        model.new_latch(Lit::FALSE, Some(Lit::FALSE));
        model.new_latch(Lit::TRUE, Some(Lit::FALSE));
        let mut pred = seed(2);
        let groups = [vec![1, 2]];
        pred.outputs[0] = pred.inputs[1].lit();
        assert!(
            project(&model, &pred, &groups)
                .unwrap_err()
                .contains("initial")
        );
        pred.outputs[0] = !pred.outputs[0];
        assert!(
            project(&model, &pred, &groups)
                .unwrap_err()
                .contains("preserve")
        );
        model.constraints.push(!model.latchs[1].input.lit());
        assert!(project(&model, &pred, &groups).is_ok());
    }

    #[test]
    fn respects_unknown_initial_bits_and_rejects_invalid_groups() {
        let mut model = Aig::new();
        model.new_latch(Lit::TRUE, Some(Lit::TRUE));
        model.new_latch(Lit::FALSE, None);
        let pred = seed(2);
        let inv = project(&model, &pred, &[vec![1, 2]]).unwrap();
        assert!(holds(&inv, &[true, true]));
        assert!(holds(&inv, &[true, false]));
        for groups in [
            vec![],
            vec![vec![0, 2]],
            vec![vec![1, 3]],
            vec![vec![1, 2], vec![1]],
        ] {
            assert!(project(&model, &pred, &groups).is_err());
        }
    }
}
