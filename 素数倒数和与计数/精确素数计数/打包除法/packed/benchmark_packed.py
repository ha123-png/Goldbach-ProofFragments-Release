"""Exercise the locked Lean kernel's wide-natural multiply, shift and mask."""

import argparse
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter


STUDY = Path(__file__).resolve().parent
CHECKOUT = Path(os.environ.get("MERTENS_LEAN_WORKSPACE", ".")).resolve()
LANE_BITS = 128
VALUE_BITS = 60
INVERSE_BITS = 64
DIVISOR = 999983


def packed(values):
    result = 0
    for number in reversed(values):
        result = number | (result << LANE_BITS)
    return result


def tests(count):
    rng = random.Random(95481)
    limit = 1 << VALUE_BITS
    inverse = (1 << INVERSE_BITS) // DIVISOR
    witness = [0, 1, DIVISOR - 1, DIVISOR, DIVISOR + 1, limit - 1,
               ((limit - 1) // DIVISOR) * DIVISOR]
    witness.extend(rng.randrange(limit) for _ in range(count - len(witness)))
    expect = [(n * inverse) >> INVERSE_BITS for n in witness]
    exact = [n // DIVISOR for n in witness]
    misses = [q - got for q, got in zip(exact, expect)]
    assert all(delta in (0, 1) for delta in misses) and any(misses)
    return inverse, packed(witness), packed([limit - 1] * count), packed(expect), packed(exact), sum(misses)


def run_lean(path):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(STUDY), env.get("LEAN_PATH"))))
    return subprocess.run(["lean", "-j1", "-R", str(STUDY), str(path)], cwd=CHECKOUT,
                          env=env, capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=90)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, default=[32, 256, 2048])
    parser.add_argument("--repair", action="store_true", help="also apply the guarded exact correction")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="packed-bench-", dir=STUDY) as directory:
        folder = Path(directory)
        for count in args.counts:
            if count < 8:
                parser.error("at least eight lanes are required")
            inverse, source, mask, lower, exact, misses = tests(count)
            path = folder / f"Bench{count}.lean"
            calculation = f"applyMask {INVERSE_BITS} {inverse} {hex(mask)} {hex(source)}"
            module, expected = "PackedReciprocal", lower
            if args.repair:
                module, expected = "PackedGuard", exact
                ones = packed([1] * count)
                guard = LANE_BITS - 1
                calculation = (f"repair {guard} {DIVISOR} {hex(source)} ({calculation}) "
                               f"{hex(ones)} {hex(ones << guard)}")
            path.write_text(f"import {module}\n\nopen MertensPackedReciprocal\n\n"
                            f"example : {calculation} = {hex(expected)} := by decide +kernel\n",
                            encoding="utf-8")
            start = perf_counter()
            result = run_lean(path)
            elapsed = perf_counter() - start
            print(f"lanes={count} active_bits={count * LANE_BITS} lower_misses={misses} "
                  f"seconds={elapsed:.3f} kernel_exit={result.returncode}", flush=True)
            if result.stdout or result.stderr:
                print(result.stdout + result.stderr, end="")
            if result.returncode:
                raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
