"""Cross-check representative production bins with a separate segmented sieve."""
from array import array
from hashlib import sha256
from math import isqrt
from pathlib import Path
import random
import sys

start = 1048576
width = 8192
stop = 10**12 + 1
bin_count = (stop - start + width - 1) // width


def base_primes():
    limit = isqrt(stop - 1)
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return [i for i, flag in enumerate(flags) if flag]


def checked_window(handle, index, primes):
    first = start + width * index
    end = min(first + 64 * width, stop)
    flags = bytearray(b"\x01") * (end - first)
    for p in primes:
        if p*p >= end:
            break
        multiple = max(p*p, ((first + p - 1) // p) * p)
        if multiple < end:
            flags[multiple - first::p] = bytes((end - 1 - multiple) // p + 1)
    expected = array("I", [flags.count(1, i, min(i+width, len(flags)))
                            for i in range(0, len(flags), width)])
    if expected.itemsize != 4:
        raise RuntimeError("uint32 unavailable")
    if sys.byteorder != "little":
        expected.byteswap()
    handle.seek(index * 4)
    if handle.read(len(expected) * 4) != expected.tobytes():
        raise ValueError(f"counts differ in [{first}, {end})")
    return len(expected)


def main(path):
    if path.stat().st_size != 4 * bin_count:
        raise ValueError("unexpected production certificate size")
    rng = random.Random(3719)
    indices = {0, bin_count - 64, (10**10-start)//width, (10**11-start)//width}
    for shard in range(1, 32):
        indices.add((shard * bin_count) // 32 - 32)
    indices.update(rng.randrange(bin_count-64) for _ in range(64))
    primes = base_primes()
    with path.open("rb") as handle:
        covered = sum(checked_window(handle, index, primes) for index in sorted(indices))
        handle.seek(0)
        digest = sha256()
        for part in iter(lambda: handle.read(2**20), b""):
            digest.update(part)
    print(f"windows={len(indices)} independently_checked_bins={covered}")
    print(f"certificate_bytes={path.stat().st_size} sha256={digest.hexdigest()}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
