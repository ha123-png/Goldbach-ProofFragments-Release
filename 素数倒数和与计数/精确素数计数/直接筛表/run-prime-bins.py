from argparse import ArgumentParser
from array import array
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from math import isqrt
from os import environ
from pathlib import Path
from subprocess import check_call, check_output
from sys import byteorder
from time import monotonic

START = 1048576
STOP = 1000000000001
STEP = 8192
WORKERS = 8
PARTS = 32
FINAL = Path("prime-counts-8192.u32")
EXECUTABLE = environ.get("PRIME_BINS_EXECUTABLE", "./prime_bins")
KNOWN_PI_1E9 = 50847534
KNOWN_PI_1E12 = 37607912018
KNOWN_PREFIX = 82025
EXPECTED_SHA256 = "819a877428636c83e2f4af1686507ef2fdaa5a7f589ac8d19a4ccf04457e4c40"


def read_counts(data):
    values = array("I")
    assert values.itemsize == 4
    values.frombytes(data)
    if byteorder != "little":
        values.byteswap()
    return values


def bin_count(start, stop, step):
    return (stop - start + step - 1) // step


def generate(start, stop, step, file=None):
    command = ["nice", "-n", "5", EXECUTABLE, str(start), str(stop), str(step)]
    if file is None:
        output = read_counts(check_output(command))
        assert len(output) == bin_count(start, stop, step)
        return output
    check_call(command + [str(file)])
    assert file.stat().st_size == 4 * bin_count(start, stop, step)


def reference_primes(limit):
    alive = bytearray(b"\x01") * (limit + 1)
    alive[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if alive[p]:
            alive[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p, prime in enumerate(alive) if prime]


BASE_PRIMES = reference_primes(isqrt(STOP - 1))


def reference_counts(start, stop, step):
    alive = bytearray(b"\x01") * (stop - start)
    for n in range(start, min(stop, 2)):
        alive[n - start] = 0
    for p in BASE_PRIMES:
        if p * p >= stop:
            break
        multiple = max(p * p, ((start + p - 1) // p) * p)
        if multiple < stop:
            alive[multiple - start :: p] = bytes((stop - 1 - multiple) // p + 1)
    return [sum(alive[i:i + step]) for i in range(0, len(alive), step)]


def benchmark():
    for start, stop, step in [
        (0, 0, 1), (0, 2, 7), (0, 7, 1), (7, 8, 1), (0, 50, 1),
        (11, 400, 6), (29, 607, 29), (31, 800, 31),
        (0, 3001000, 65537), (59, 3001000, 1000001),
        (1048576, 10048576, 8192), (999990700012, 999990999991, 8192),
    ]:
        assert list(generate(start, stop, step)) == reference_counts(start, stop, step), (start, stop, step)
    prefix = sum(generate(0, START, STEP))
    assert prefix == KNOWN_PREFIX
    t = monotonic()
    counts = generate(START, 10**9 + 1, STEP)
    print(f"BENCH low_seconds={monotonic() - t:.3f} bins={len(counts)} count={sum(counts)} prefix={prefix}", flush=True)
    assert sum(counts) + prefix == KNOWN_PI_1E9
    for index in (0, 19, 100, 263, 711, 6337, 16917, len(counts) - 1):
        start = START + index * STEP
        stop = min(start + STEP, 10**9 + 1)
        assert counts[index] == reference_counts(start, stop, STEP)[0], index
    t = monotonic()
    high_start = START + (STOP - 10**9 - START) // STEP * STEP
    high = generate(high_start, STOP, STEP)
    print(f"BENCH high_seconds={monotonic() - t:.3f} bins={len(high)} count={sum(high)}", flush=True)
    for offset in (0, 7, 1000, 79693, len(high) - 1):
        a = high_start + offset * STEP
        b = min(a + STEP, STOP)
        assert high[offset] == reference_counts(a, b, STEP)[0], offset
    return prefix


def produce(prefix):
    total_bins = bin_count(START, STOP, STEP)
    boundaries = [
        (START + total_bins * part // PARTS * STEP,
         min(START + total_bins * (part + 1) // PARTS * STEP, STOP))
        for part in range(PARTS)
    ]
    assert boundaries[0][0] == START and boundaries[-1][1] == STOP
    assert all(a_end == b_start for (_, a_end), (b_start, _) in zip(boundaries, boundaries[1:]))
    started = monotonic()

    def work(part):
        a, b = boundaries[part]
        path = Path(f"prime-counts-8192.part-{part:02d}.u32")
        temporary = path.with_suffix(".pending")
        generate(a, b, STEP, temporary)
        with temporary.open("rb") as stream:
            num_bins = bin_count(a, b, STEP)
            for bin_index in (0, num_bins // 2, num_bins - 1):
                stream.seek(4 * bin_index)
                given = read_counts(stream.read(4))[0]
                x = a + bin_index * STEP
                expected = reference_counts(x, min(x + STEP, b), STEP)[0]
                assert given == expected, (part, bin_index, given, expected)
        temporary.replace(path)
        return path

    paths = [None] * PARTS
    with ThreadPoolExecutor(WORKERS) as pool:
        futures = {pool.submit(work, part): part for part in range(PARTS)}
        for done, future in enumerate(as_completed(futures), 1):
            part = futures[future]
            paths[part] = future.result()
            print(f"PART {part:02d} completed={done}/{PARTS} seconds={monotonic() - started:.2f}", flush=True)

    temporary = FINAL.with_suffix(".pending")
    data_hash = sha256()
    count = 0
    with temporary.open("wb") as output:
        for path in paths:
            with path.open("rb") as stream:
                while data := stream.read(4 * 1024 * 1024):
                    count += sum(read_counts(data))
                    data_hash.update(data)
                    output.write(data)
    assert temporary.stat().st_size == 4 * total_bins
    assert count + prefix == KNOWN_PI_1E12, (count, prefix)
    assert data_hash.hexdigest() == EXPECTED_SHA256, data_hash.hexdigest()
    temporary.replace(FINAL)
    print(f"DONE seconds={monotonic() - started:.2f} bins={total_bins} covered_primes={count} "
          f"pi_1e12={count + prefix} bytes={FINAL.stat().st_size} sha256={data_hash.hexdigest()}", flush=True)


def verify_existing():
    expected_size = 4 * bin_count(START, STOP, STEP)
    assert FINAL.stat().st_size == expected_size
    data_hash = sha256()
    count = 0
    with FINAL.open("rb") as stream:
        while data := stream.read(4 * 1024 * 1024):
            data_hash.update(data)
            count += sum(read_counts(data))
    assert data_hash.hexdigest() == EXPECTED_SHA256, data_hash.hexdigest()
    assert count + KNOWN_PREFIX == KNOWN_PI_1E12, count
    print(f"VERIFIED bytes={expected_size} covered_primes={count} sha256={data_hash.hexdigest()}")


if __name__ == "__main__":
    parser = ArgumentParser(description="Regenerate and check the Mertens prime-bin input.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--benchmark-only", action="store_true")
    mode.add_argument("--verify-existing", action="store_true")
    args = parser.parse_args()
    if args.verify_existing:
        verify_existing()
    else:
        prefix = benchmark()
        if not args.benchmark_only:
            produce(prefix)
