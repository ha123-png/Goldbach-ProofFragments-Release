"""Test one real weighted-quotient update batch at the recorded tight-cell endpoint."""

import argparse
import ctypes
from ctypes import wintypes
from functools import cache
import itertools
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter, sleep

from benchmark_packed import CHECKOUT, INVERSE_BITS, LANE_BITS, STUDY, packed

sys.path.insert(0, str(STUDY.parent / "quotient"))
from replay_weighted import CONVERSION, DIRECT_LENGTH, SCALE, ceil_div, reciprocal_block


ENDPOINT = 717162635263
PRIMES = (2, 3, 5, 7)
PRIME = PRIMES[-1]
VALUE_BITS = 63


class MemoryCounters(ctypes.Structure):
    _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
        (field, ctypes.c_size_t) for field in ("PeakWorkingSetSize", "WorkingSetSize",
         "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
         "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]


def evaluate(lean, source):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(STUDY), env.get("LEAN_PATH"))))
    get_memory = ctypes.WinDLL("psapi", use_last_error=True).GetProcessMemoryInfo
    get_memory.argtypes = [wintypes.HANDLE, ctypes.POINTER(MemoryCounters), wintypes.DWORD]
    get_memory.restype = wintypes.BOOL
    stats = MemoryCounters()
    stats.cb = ctypes.sizeof(stats)
    peak_rss = peak_commit = 0
    output = source.with_suffix(".log")
    start = perf_counter()
    with output.open("wb") as handle:
        process = subprocess.Popen([lean, "-j1", "-R", str(STUDY), str(source)], cwd=CHECKOUT,
                                   env=env, stdout=handle, stderr=subprocess.STDOUT)
        while True:
            if get_memory(int(process._handle), ctypes.byref(stats), stats.cb):
                peak_rss = max(peak_rss, stats.PeakWorkingSetSize)
                peak_commit = max(peak_commit, stats.PeakPagefileUsage)
            if process.poll() is not None:
                break
            if perf_counter() - start > 90:
                process.kill()
                process.wait()
                break
            sleep(0.05)
    return process.returncode, perf_counter() - start, peak_rss, peak_commit, output.read_text(
        encoding="utf-8", errors="replace")


def base_bounds():
    bases = [(0, 0)]
    for prime in PRIMES[:-1]:
        lower, upper = bases[-1]
        bases.append((lower + SCALE // prime, upper + ceil_div(SCALE, prime)))
    return bases


def integer_step(base, source, target, prime):
    x_lower = max(0, source[1] - base[0]) + prime - 1
    x_upper = max(0, source[0] - base[1])
    return max(0, target[0] - x_lower // prime), target[1] - x_upper // prime


def stage_inputs(count):
    """Prepare only the prerequisites of the requested prefix of the p=7 stage."""
    live = (i for i in itertools.count(1) if all(i % p for p in PRIMES))
    indices = list(itertools.islice(live, count))
    requested = [ENDPOINT // i for i in indices]
    assert len(requested) == len(set(requested)) and min(requested) > PRIME**2
    seed_values = set()

    def demand(level, v):
        if level == 0:
            seed_values.add(v)
            return
        prime = PRIMES[level - 1]
        demand(level - 1, v)
        if v >= prime * prime:
            demand(level - 1, v // prime)

    for v in requested:
        demand(3, v)
        demand(3, v // PRIME)

    lower = upper = 0
    previous = 1
    seeds = {}
    for v in sorted(seed_values):
        while previous < v:
            if v - previous <= DIRECT_LENGTH or previous < DIRECT_LENGTH:
                following = min(v, previous + DIRECT_LENGTH)
            else:
                following = min(v, (16 * previous) // 15)
            lo, hi = reciprocal_block(previous, following)
            lower += lo
            upper += hi
            previous = following
        seeds[v] = lower // CONVERSION, ceil_div(upper, CONVERSION)

    bases = base_bounds()

    @cache
    def before(level, v):
        if level == 0:
            return seeds[v]
        prime = PRIMES[level - 1]
        target = before(level - 1, v)
        if v < prime * prime:
            return target
        return integer_step(bases[level - 1], before(level - 1, v // prime), target, prime)

    numerators, targets = [], []
    for v in requested:
        target = before(3, v)
        source = before(3, v // PRIME)
        lower_mass = max(0, source[1] - bases[-1][0]) + PRIME - 1
        upper_mass = max(0, source[0] - bases[-1][1])
        numerators.extend((lower_mass, upper_mass))
        targets.extend(target)
    return indices, numerators, targets, len(seeds)


def check_update(lean, path, count, numerator, target, mode):
    inverse = (1 << INVERSE_BITS) // PRIME
    digits = 2 * count
    numerator = numerator[:digits]
    target = target[:digits]
    expected_exact = [a - b // PRIME for a, b in zip(target, numerator)]
    expected_rounded = [a - (b * inverse // (1 << INVERSE_BITS) + (i % 2 == 0))
                        for i, (a, b) in enumerate(zip(target, numerator))]
    for i, (a, lo, ex) in enumerate(zip(target, expected_rounded, expected_exact)):
        assert 0 <= a < (1 << VALUE_BITS) and 0 <= min(lo, ex) <= max(lo, ex) < (1 << VALUE_BITS)
        assert 0 <= numerator[i] < (1 << VALUE_BITS)
        assert (0 <= ex - lo <= 1) if i % 2 == 0 else (0 <= lo - ex <= 1)
    source_word = packed(numerator)
    target_word = packed(target)
    mask = packed([(1 << VALUE_BITS) - 1] * digits)
    primitive = f"applyMask {INVERSE_BITS} {inverse} {hex(mask)} x"
    if mode == "exact":
        guard = LANE_BITS - 1
        ones = packed([1] * digits)
        removal = f"repair {guard} {PRIME} x q {hex(ones)} {hex(ones << guard)}"
        expected = expected_exact
        module = "PackedGuard"
    else:
        lower_ones = packed([1 - (i % 2) for i in range(digits)])
        removal = f"q + {hex(lower_ones)}"
        expected = expected_rounded
        module = "PackedReciprocal"
    if mode == "scalar":
        target_list, numerator_list, expected_list = (
            "[" + ", ".join(map(str, values)) + "]" for values in (target, numerator, expected_exact)
        )
        source = ("import Lean.Elab.Tactic.Decide\n\nset_option maxRecDepth 8192 in\n"
                  f"example : List.zipWith (fun (dest input : Nat) => dest - input / {PRIME}) "
                  f"{target_list} {numerator_list} = {expected_list} := by decide +kernel\n")
    else:
        source = (f"import {module}\n\nopen MertensPackedReciprocal\n\n"
                  f"example : (let x := {hex(source_word)}; let q := {primitive}; "
                  f"{hex(target_word)} - ({removal})) = {hex(packed(expected))} := by decide +kernel\n")
    path.write_text(source, encoding="utf-8")
    status, elapsed, peak_rss, peak_commit, output = evaluate(lean, path)
    tighter = sum(lo == ex for lo, ex in zip(expected_rounded, expected_exact))
    print(f"updates={count} lanes={digits} mode={mode} "
          f"rounded_equal_exact={tighter} seconds={elapsed:.3f} peak_rss_bytes={peak_rss} "
          f"peak_commit_bytes={peak_commit} source_bytes={path.stat().st_size} kernel_exit={status}", flush=True)
    if output:
        print(output, end="")
    if status:
        raise SystemExit(status)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, default=[16, 128, 1024])
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--repair", action="store_true")
    choices.add_argument("--scalar", action="store_true")
    choices.add_argument("--compare", action="store_true", help="run all three implementations")
    args = parser.parse_args()
    if not args.counts or min(args.counts) <= 0:
        parser.error("specify at least one positive batch size")
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=CHECKOUT, encoding="utf-8").strip()
    start = perf_counter()
    indices, numerators, targets, seeds = stage_inputs(max(args.counts))
    print(f"endpoint={ENDPOINT} prime={PRIME} initial_endpoints={seeds} last_slot={indices[-1]} "
          f"preparation_seconds={perf_counter() - start:.3f}", flush=True)
    with TemporaryDirectory(prefix="update-bench-", dir=STUDY) as folder:
        modes = (("enclosure", "exact", "scalar") if args.compare else
                 ("exact",) if args.repair else ("scalar",) if args.scalar else ("enclosure",))
        for mode in modes:
            for count in args.counts:
                path = Path(folder) / f"Update{count}{mode.title()}.lean"
                check_update(lean, path, count, numerators, targets, mode)


if __name__ == "__main__":
    main()
