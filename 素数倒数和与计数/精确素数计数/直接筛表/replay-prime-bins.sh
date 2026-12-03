#!/usr/bin/env bash
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cache=${PRIME_BINS_CACHE:?Set PRIME_BINS_CACHE to a dedicated working directory}
cd -- "$cache"

case ${1:-} in
    --verify-existing)
        exec python3 -E -u "$source_dir/run-prime-bins.py" "$@"
        ;;
    ''|--benchmark-only) ;;
    *) printf 'usage: %s [--benchmark-only | --verify-existing]\n' "$0" >&2; exit 2 ;;
esac

archive=primesieve-v12.9.tar.gz
archive_sha=0638f82a3dc35c0dc0b598857dfd1bc280b6de71e930724a40a35af60b440278
source_url=https://codeload.github.com/kimwalisch/primesieve/tar.gz/refs/tags/v12.9
if [[ ! -f $archive ]]; then
    curl --fail --location --silent --show-error "$source_url" --output "$archive.pending"
    printf '%s  %s\n' "$archive_sha" "$archive.pending" | sha256sum --check
    mv -- "$archive.pending" "$archive"
fi
printf '%s  %s\n' "$archive_sha" "$archive" | sha256sum --check

build=prime-bins-replay-build
mkdir -p -- "$build"
tar -xzf "$archive" -C "$build"
primesieve="$build/primesieve-12.9"
sources=("$primesieve"/src/{CpuInfo,Erat,EratSmall,EratMedium,EratBig,LookupTables,MemoryPool,PreSieve,SievingPrimes}.cpp)

TMPDIR="$PWD/$build" g++ -std=c++20 -O3 -march=native -pipe -pthread \
    -I "$primesieve/include" -I "$primesieve/src" \
    "$source_dir/prime_bins.cpp" "${sources[@]}" -o "$build/prime_bins"

export PRIME_BINS_EXECUTABLE="$PWD/$build/prime_bins"
exec python3 -E -u "$source_dir/run-prime-bins.py" "$@"
