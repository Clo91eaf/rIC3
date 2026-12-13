"""Generate and independently check AIGER certificates outside the timed runs."""

import argparse
import csv
import os
import re
import signal
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from hwmcc25 import cases


def check(model, expected, args):
    circuit = args.data / "bitlevel/safety" / model
    log = args.logs / model
    log.parent.mkdir(parents=True, exist_ok=True)
    cert = log.with_suffix(".cex" if expected == "SAT" else ".proof")
    command = [args.binary, "check", circuit, "--ui", "false", "--cert", cert, "ic3"]
    # Never let a stale file satisfy a new check.
    cert.unlink(missing_ok=True)
    with log.with_suffix(".log").open("w") as out:
        try:
            # Preserve search diagnostics for the untimed certificate run.
            # The verdict still comes exclusively from the result line.
            result = subprocess.run(command, timeout=args.solve_timeout, text=True,
                                    stdout=subprocess.PIPE, stderr=out,
                                    env=dict(os.environ, RUST_LOG="info"))
        except subprocess.TimeoutExpired:
            return "solver_timeout"
        out.write(result.stdout)
        out.flush()
        if result.returncode or not cert.is_file():
            return "solver_error"
        if re.findall(r"^(SAT|UNSAT|UNKNOWN)\(p0\)$", result.stdout, re.M) != [expected]:
            return "verdict_mismatch"
        # The checker is a shell script that starts other solvers.
        with subprocess.Popen([args.checker, circuit, cert], stdout=out,
                              stderr=subprocess.STDOUT, start_new_session=True,
                              env=dict(os.environ, SEQUENTIAL="true")) as proc:
            try:
                code = proc.wait(timeout=args.check_timeout)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                return "checker_timeout"
        return "valid" if code == 0 else f"checker_exit_{code}"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("data", type=Path)
    cli.add_argument("binary", type=Path)
    cli.add_argument("checker", type=Path)
    cli.add_argument("results", type=Path, help="CSV from hwmcc25.py run")
    cli.add_argument("logs", type=Path)
    cli.add_argument("--jobs", type=int, default=1)
    cli.add_argument("--solve-timeout", type=int, default=180)
    cli.add_argument("--check-timeout", type=int, default=1200)
    args = cli.parse_args()
    if min(args.jobs, args.solve_timeout, args.check_timeout) < 1:
        cli.error("jobs and timeouts must be positive")
    official = dict(cases(args.data, "all"))
    selected = {}
    with args.results.open() as file:
        for row in csv.DictReader(file):
            name, verdict = row["model"], row["new"]
            if verdict == "TIMEOUT":
                continue
            if (verdict not in {"SAT", "UNSAT"} or official[name] not in {None, verdict}
                    or selected.setdefault(name, verdict) != verdict):
                raise ValueError(f"inconsistent result on {name}")
    if not selected:
        raise ValueError("no definitive results")
    args.logs.mkdir(parents=True, exist_ok=True)
    with (args.logs / "checks.csv").open("w", newline="") as out, ThreadPoolExecutor(args.jobs) as pool:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["model", "result", "certificate"])
        failed = 0
        tasks = {name: pool.submit(check, name, verdict, args) for name, verdict in selected.items()}
        for name, task in tasks.items():
            status = task.result()
            writer.writerow([name, selected[name], status])
            failed += status != "valid"
            out.flush()
    print(f"Validated {len(selected) - failed} of {len(selected)} certificates")
    return int(failed != 0)


if __name__ == "__main__":
    raise SystemExit(main())
