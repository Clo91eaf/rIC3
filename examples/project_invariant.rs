//! Derive a guarded state predicate. Check it independently with check_induction.py.
use aig::Aig;
use rIC3::transys::project::project;
use std::{env, fs, io};

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args_os().collect();
    if args.len() != 5 {
        return Err(io::Error::other(
            "usage: project_invariant MODEL SEED GROUPS.json OUT.aag",
        ));
    }
    let model = Aig::try_from_file(&args[1])?;
    let seed = Aig::try_from_file(&args[2])?;
    let groups: Vec<Vec<usize>> = serde_json::from_slice(&fs::read(&args[3])?)?;
    let inv = project(&model, &seed, &groups, &|_| false).map_err(io::Error::other)?;
    inv.write_aiger(fs::File::create(&args[4])?, true)
}
