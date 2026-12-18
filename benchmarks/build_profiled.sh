#!/usr/bin/env bash
# Build the single-thread benchmark candidate on x86-64 Linux.
set -euo pipefail

if [[ $# != 3 || ( $2 != --profile && $2 != --train ) ]]; then
    echo "Usage: MI_LIB=DIR bash $0 OUTPUT_DIR (--profile FILE | --train DATA_DIR)" >&2
    exit 2
fi
mi=$(realpath "${MI_LIB:?set MI_LIB to the directory containing libmimalloc.a}")
require_file() {
    if [[ ! -f $1 || ! -s $1 ]]; then
        echo "Missing or empty file $1" >&2
        exit 1
    fi
}
require_file "$mi/libmimalloc.a"
input=$(realpath "$3")
mkdir -p "$1"
out=$(realpath "$1")
if [[ $out =~ [[:space:]] ]]; then
    echo "The CaDiCaL makefile expands CXXFLAGS as words. Use an output path without whitespace." >&2
    exit 1
fi
cd "$(dirname "$0")/.."
target=x86_64-unknown-linux-gnu
export CARGO_TARGET_DIR="$out/target" CARGO_PROFILE_RELEASE_LTO=false
export CARGO_PROFILE_RELEASE_INCREMENTAL=false CXX=clang++ RUSTFLAGS=""
unset LLVM_PROFILE_FILE

build_candidate() {
    cargo rustc --release --locked --target "$target" --bin ric3 -- \
        -L "native=$mi" -l static=mimalloc "$@"
}

bin="$CARGO_TARGET_DIR/$target/release/ric3"
if [[ $2 == --train ]]; then
    runtime="$(clang++ --print-resource-dir)/lib/linux/libclang_rt.profile-x86_64.a"
    require_file "$runtime"
    # Give each training run a distinct path so Cargo rebuilds the C++
    # dependency even if an earlier profile was collected in this directory.
    run=$(mktemp -d "$out/training.XXXXXXXX")
    CXXFLAGS="-fprofile-generate=$run" build_candidate \
        -Clink-arg=-Wl,-u,__llvm_profile_runtime -Clink-arg="$runtime" -Clink-arg=-lc
    profile="$run/sat.profdata"
    python3 -B benchmarks/profile_sample.py "$input" "$bin" "$profile" \
        --profdata "${LLVM_PROFDATA:-llvm-profdata}"
else
    # Cargo watches CXXFLAGS. Include the content hash so replacing a file
    # in place never silently reuses a build trained on the old counts.
    require_file "$input"
    digest=$(sha256sum < "$input")
    profile="$out/${digest%% *}.profdata"
    if [[ ! "$profile" -ef "$input" ]]; then
        cp "$input" "$profile"
    fi
fi
require_file "$profile"
CXXFLAGS="-fprofile-use=$profile" build_candidate
cp "$bin" "$out/ric3"
sha256sum "$profile" "$out/ric3"
