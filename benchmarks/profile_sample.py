"""Collect an LLVM profile using only the 126 HWMCC development models."""

import argparse
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from hwmcc25 import cases, measure


def collect(data, binary, output, profdata, jobs):
    sample = cases(data, "sample")

    def train(item):
        name, expected = item
        result, _ = measure(binary, data / "bitlevel/safety" / name, 60)
        if result == "TIMEOUT" or result != expected:
            raise ValueError(f"{name} returned {result}, expected {expected}")

    # A fresh directory prevents stale profiles or unrelated executions
    # from affecting the build. Each child writes its own counter file.
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        raw = Path(tmp).resolve()
        previous = os.environ.get("LLVM_PROFILE_FILE")
        os.environ["LLVM_PROFILE_FILE"] = str(raw / "%p.profraw")
        try:
            with ThreadPoolExecutor(jobs) as pool:
                list(pool.map(train, sample))
        finally:
            if previous is None:
                del os.environ["LLVM_PROFILE_FILE"]
            else:
                os.environ["LLVM_PROFILE_FILE"] = previous
        files = list(raw.glob("*.profraw"))
        if len(files) != len(sample) or any(p.stat().st_size == 0 for p in files):
            raise ValueError(f"expected one nonempty profile for each of {len(sample)} models")
        merged = raw / "sample.profdata"
        subprocess.run([profdata, "merge", "-o", merged, *sorted(files)], check=True)
        merged.replace(output)
    return len(sample)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("binary", type=Path, help="instrumented ric3")
    parser.add_argument("output", type=Path)
    parser.add_argument("--profdata", default="llvm-profdata")
    parser.add_argument("--jobs", type=int, default=12)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    count = collect(args.data, args.binary.resolve(), args.output, args.profdata, args.jobs)
    print(f"Collected {count} development profiles in {args.output}")
