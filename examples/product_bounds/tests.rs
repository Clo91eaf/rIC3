use super::*;

fn half(aig: &mut Aig, x: Lit, y: Lit) -> (Lit, Lit) {
    let carry = aig.new_and_node(x, y);
    let neither = aig.new_and_node(!x, !y);
    (aig.new_and_node(!carry, !neither), carry)
}

fn array(width: usize) -> Aig {
    let mut aig = Aig::new();
    // Interleave the operand bits, with an unrelated wire and a negative
    // edge, so matching cannot assume contiguous unsigned inputs.
    aig.new_input();
    let mut a = vec![];
    let mut b = vec![];
    for i in 0..width {
        b.push(aig.new_input().lit());
        a.push(aig.new_input().lit().not_if(i == 0));
    }
    let mut carry = vec![];
    for i in 0..2 * width {
        let mut col = std::mem::take(&mut carry);
        for (j, &x) in a.iter().enumerate().take(i + 1) {
            if let Some(&y) = b.get(i - j) {
                col.push(aig.new_and_node(x, y));
            }
        }
        while col.len() > 1 {
            let (mut sum, mut high) = half(&mut aig, col.pop().unwrap(), col.pop().unwrap());
            if let Some(z) = col.pop() {
                let (s, c) = half(&mut aig, sum, z);
                high = aig.new_or_node(high, c);
                sum = s;
            }
            col.push(sum);
            carry.push(high);
        }
        aig.outputs.push(col[0]);
    }
    assert!(carry.is_empty());
    aig
}

fn evaluate(aig: &Aig, bits: usize) -> Vec<bool> {
    let mut values = vec![false; aig.num_nodes() as usize];
    for (i, &v) in aig.inputs.iter().enumerate() {
        values[usize::from(v)] = bits >> i & 1 != 0;
    }
    for i in 1..values.len() {
        let g = aig.nodes[i];
        if g.is_and() {
            let get = |l: Lit| values[index(l)] == l.polarity();
            values[i] = get(g.fanin0) && get(g.fanin1);
        }
    }
    values
}

fn check_identities(aig: &Aig, products: &[Product]) {
    for i in 0..1 << aig.inputs.len() {
        let v = evaluate(aig, i);
        let word = |w: &[Lit]| {
            w.iter().rev().fold(0u128, |s, &l| {
                2 * s + u128::from(v[index(l)] == l.polarity())
            })
        };
        for p in products {
            assert_eq!(word(&p.bits), word(&p.a) * word(&p.b));
        }
    }
}

#[test]
fn unsigned_columns_with_merged_carries() {
    for n in 2..=5 {
        let aig = array(n);
        let products = recognize::recognize(&aig);
        assert!(products.iter().any(|p| p.bits == aig.outputs), "width {n}");
        check_identities(&aig, &products);
    }
}

#[test]
fn corrupt_each_gate() {
    let mut aig = array(3);
    for i in 1..aig.num_nodes() as usize {
        if !aig.nodes[i].is_and() {
            continue;
        }
        let original = aig.nodes[i].fanin0;
        for replacement in [!original, aig.inputs[0].lit(), aig.nodes[i].fanin1] {
            aig.nodes[i].fanin0 = replacement;
            check_identities(&aig, &recognize::recognize(&aig));
        }
        aig.nodes[i].fanin0 = original;
    }
}

#[test]
fn bounds_cover_shared_inputs_and_full_width() {
    let x = Var::new(1).lit();
    let p = Product {
        a: vec![x; 64],
        b: vec![!x; 64],
        bits: vec![],
    };
    assert_eq!(p.bounds(|_| None), (0, u128::from(u64::MAX).pow(2)));
    assert_eq!(p.bounds(|l| Some(l == x)), (0, 0));
}

#[test]
fn check_partial_assignments_against_original_cnf() {
    let aig = array(3);
    let c = Circuit::new(&aig, Mode::Hybrid);
    let mut sat = exact(&aig);
    let mut schedule = Schedule::default();
    for i in 0..3usize.pow(6) {
        let mut mask = i;
        let mut assume = vec![];
        for v in &aig.inputs[1..] {
            match mask % 3 {
                1 => assume.push(v.lit()),
                2 => assume.push(!v.lit()),
                _ => (),
            }
            mask /= 3;
        }
        let original = assume.clone();
        // An impossible goal requests all intermediate product facts.
        assert_eq!(schedule.prove(&c, &mut assume, &[Lit::FALSE]), Ok(false));
        assert_eq!(
            query(&mut sat, original.clone(), &assume, 1000),
            Some(false)
        );
        assert_eq!(query(&mut sat, original, &[Lit::FALSE], 1000), Some(true));
    }
}

#[test]
fn split_intersection_and_rollback() {
    let mut aig = Aig::new();
    let a = aig.new_input().lit();
    let b = aig.new_input().lit();
    let x = aig.new_and_node(a, b);
    let y = aig.new_and_node(!a, b);
    let z = aig.new_or_node(x, y);
    for _ in 0..3 {
        aig.new_and_node(a, !b);
    }
    let c = Circuit::new(&aig, Mode::Split);
    let mut schedule = Schedule::default();
    assert_eq!(schedule.prove(&c, &mut vec![b], &[z]), Ok(true));
    assert_eq!(schedule.prove(&c, &mut vec![], &[z]), Ok(false));
    assert_eq!(schedule.prove(&c, &mut vec![!b], &[!z]), Ok(true));
    assert_eq!(schedule.prove(&c, &mut vec![!b, z], &[a]), Err(()));
}

#[test]
#[ignore = "set NEWTON_AIG to the HWMCC25 circuit"]
fn check_newton_products() {
    let aig = Aig::read_aiger(&fs::read(env::var("NEWTON_AIG").unwrap()).unwrap()).unwrap();
    let products = recognize::recognize(&aig);
    assert_eq!(products.len(), 6);
    assert!(
        products
            .iter()
            .all(|p| p.a.len() == 53 && p.b.len() == 53 && p.bits.len() == 106)
    );
    // Parallel simulation on unconstrained primary inputs and latch outputs.
    // No transition assumptions or values from the propagation engine.
    let mut seed = 0x71c32a91dcfe0912_u64;
    let mut vals = vec![0u64; aig.num_nodes() as usize];
    for _ in 0..16 {
        for i in 1..vals.len() {
            let n = aig.nodes[i];
            vals[i] = if n.is_and() {
                let edge = |l: Lit| {
                    if l.polarity() {
                        vals[index(l)]
                    } else {
                        !vals[index(l)]
                    }
                };
                edge(n.fanin0) & edge(n.fanin1)
            } else {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            };
        }
        for lane in 0..64 {
            let word = |bits: &[Lit]| {
                bits.iter().rev().fold(0u128, |v, &l| {
                    let value = (vals[index(l)] >> lane) & 1 == 1;
                    2 * v + u128::from(value == l.polarity())
                })
            };
            for p in &products {
                assert_eq!(word(&p.bits), word(&p.a) * word(&p.b));
            }
        }
    }
}
