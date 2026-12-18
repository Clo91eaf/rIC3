//! Derive a two-step invariant using an external IC3 binary.
use aig::Aig;
use anyhow::{Result, ensure};
use giputils::hash::GHashSet;
use rIC3::ic3::delayed::{Projection, factors, project};
use std::{env, fmt::Write, fs, path::Path, process::Command, time::Instant};
fn lift(search: &Projection, proof: &Aig) -> Result<String> {
    ensure!(
        proof.bads.len() == 1 && proof.latchs.len() == search.original.len(),
        "unexpected certificate shape"
    );

    let mut ids = vec![0i32; proof.nodes.len()];
    for (l, &j) in proof.latchs.iter().zip(&search.original) {
        let wire = format!("= {}", *l.input * 2);
        ensure!(
            proof.symbols.get(&l.input) == Some(&wire),
            "unexpected latch mapping"
        );
        ids[*l.input as usize] = j as i32;
    }
    let mut text = String::from("# Two-step state predicates. Signed one-based latch positions.\n");
    let mut stages = search.predicates();
    let event = stages[1].pop().unwrap();
    for clauses in stages {
        writeln!(text, "stage")?;
        for clause in clauses {
            for (i, j) in clause.iter().enumerate() {
                if i > 0 {
                    text.push(' ');
                }
                write!(text, "{j}")?;
            }
            text.push('\n');
        }
    }
    let mut seen = GHashSet::default();
    let mut emit = |mut clause: Vec<i32>| -> Result<()> {
        clause.sort_unstable();
        if seen.insert(clause.clone()) {
            for (i, j) in clause.iter().enumerate() {
                if i > 0 {
                    text.push(' ');
                }
                write!(text, "{j}")?;
            }
            text.push('\n');
        }
        Ok(())
    };
    emit(event)?;
    for term in factors(proof, !proof.bads[0]) {
        let cube = factors(proof, !term);
        if cube.iter().any(|l| ids[*l.var() as usize] == 0) {
            continue;
        }
        emit(
            cube.iter()
                .map(|l| {
                    let j = ids[*l.var() as usize];
                    if l.polarity() { -j } else { j }
                })
                .collect(),
        )?;
    }
    eprintln!("lifted {} additional clauses", seen.len() - 1);
    Ok(text)
}

fn main() -> Result<()> {
    let start = Instant::now();
    let args: Vec<_> = env::args_os().collect();
    ensure!(
        args.len() == 5 || (args.len() == 7 && args[5] == "--export" && args[4] != args[6]),
        "usage: derive_cycle MODEL RIC3 CHECK_CYCLE OUTPUT [--export WITNESS.aag]"
    );
    let dir = tempfile::tempdir()?;
    let model = dir.path().join("event.aig");
    let cert = dir.path().join("event.proof");
    let candidate = dir.path().join("candidate.cycle");
    let search = project(&Aig::try_from_file(&args[1])?)?;
    search.model.write_aiger(fs::File::create(&model)?, false)?;
    eprintln!(
        "projected {} latches after {:?}",
        search.original.len(),
        start.elapsed()
    );
    eprintln!("searching the auxiliary property");
    let status = Command::new(&args[2])
        .arg("check")
        .arg(&model)
        .args(["--ui", "false", "--cert"])
        .arg(&cert)
        .args([
            "ic3",
            "--adaptive",
            "false",
            "--frts",
            "false",
            "--scorr",
            "false",
            "--dynamic",
            "--drop-po",
            "false",
            "--parent-lemma",
            "false",
        ])
        .status()?;
    ensure!(status.success() && cert.exists(), "auxiliary search failed");
    let text = lift(&search, &Aig::try_from_file(&cert)?)?;
    fs::write(&candidate, &text)?;
    eprintln!("checking candidate after {:?}", start.elapsed());
    let status = Command::new(&args[3])
        .arg(&args[1])
        .arg(&candidate)
        .arg("--local")
        .args(&args[5..])
        .status()?;
    ensure!(status.success(), "original-model verification failed");
    fs::write(Path::new(&args[4]), text)?;
    eprintln!("total {:?}", start.elapsed());
    Ok(())
}
