import argparse
import ctypes
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
from time import perf_counter


SCALE = 1 << 58
INNER_SCALE = 1 << 90
CONVERSION = INNER_SCALE // SCALE
DIRECT_LENGTH = 32
MODES = {"dense": 0, "sparse": 1, "pruned": 2, "squarefree": 3}


class Bounds(ctypes.Structure):
    _fields_ = [("lower", ctypes.c_uint64), ("upper", ctypes.c_uint64)]


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def reciprocal_block(a, b):
    """Enclose INNER_SCALE * sum(1/j, a < j <= b), using integers only."""
    d = b - a
    if d <= DIRECT_LENGTH:
        lower = 0
        upper = 0
        for j in range(a + 1, b + 1):
            term, remainder = divmod(INNER_SCALE, j)
            lower += term
            upper += term + (remainder != 0)
        return lower, upper

    assert 16 * d <= b
    lower = 0
    upper = 0
    moments = []
    d_power = d
    b_power = b
    k = 0
    while True:
        # P_k = sum(t^k, 0 <= t < d). Sum (t+1)^(k+1)-t^(k+1).
        numerator = d_power - sum(comb(k + 1, j) * p for j, p in enumerate(moments))
        moment, remainder = divmod(numerator, k + 1)
        assert remainder == 0
        moments.append(moment)
        term, remainder = divmod(INNER_SCALE * moment, b_power)
        lower += term
        upper += term + (remainder != 0)

        # A geometric series with t/b <= d/b bounds all remaining terms.
        d_power *= d
        if INNER_SCALE * d_power <= b_power * a:
            return lower, upper + 1
        b_power *= b
        k += 1


def initial_bounds(n):
    root = isqrt(n)
    large_count = n // (root + 1)
    small = (Bounds * (root + 1))()
    large = (Bounds * (large_count + 1))()
    lower = 0
    upper = 0
    max_width = 0
    for v in range(2, root + 1):
        term, remainder = divmod(INNER_SCALE, v)
        lower += term
        upper += term + (remainder != 0)
        small[v].lower = lower // CONVERSION
        small[v].upper = ceil_div(upper, CONVERSION)
        max_width = max(max_width, small[v].upper - small[v].lower)

    previous = root
    for i in range(large_count, 0, -1):
        v = n // i
        while previous < v:
            if v - previous <= DIRECT_LENGTH or previous < DIRECT_LENGTH:
                following = min(v, previous + DIRECT_LENGTH)
            else:
                following = min(v, (16 * previous) // 15)
            lo, hi = reciprocal_block(max(1, previous), following)
            lower += lo
            upper += hi
            previous = following
        large[i].lower = lower // CONVERSION
        large[i].upper = ceil_div(upper, CONVERSION)
        max_width = max(max_width, large[i].upper - large[i].lower)
    assert 0 <= lower <= upper < (1 << 63) * CONVERSION
    return root, large_count, small, large, max_width


def trial_prime_reciprocal(n):
    return sum((Fraction(1, p) for p in range(2, n + 1)
                if all(p % d for d in range(2, isqrt(p) + 1))), Fraction())


def verify_blocks():
    examples = ((1, 32), (512, 546), (5000, 5333), (9999967, 10000010),
                (717162635200, 717162635263))
    for a, b in examples:
        expected = sum((Fraction(INNER_SCALE, j) for j in range(a + 1, b + 1)), Fraction())
        lower, upper = reciprocal_block(a, b)
        assert lower <= expected <= upper, (a, b, lower, expected, upper)
    print(f"harmonic_blocks_checked={len(examples)}")


def decimal_bound(q):
    # SCALE = 2^58, so decimal expansion terminates in at most 58 places.
    integer, remainder = divmod(q, SCALE)
    return f"{integer}.{remainder * 5**58:058d}".rstrip("0").rstrip(".")


def benchmark(sieve, n, modes, verify=False):
    before = perf_counter()
    root, large_count, small, large, max_width = initial_bounds(n)
    initial_seconds = perf_counter() - before
    initial = large[1] if large_count else small[n]
    print(f"n={n} root={root} large_cells={large_count} scale={SCALE}")
    print(f"initial=[{initial.lower},{initial.upper}] max_width={max_width} seconds={initial_seconds:.6f}")
    expected = trial_prime_reciprocal(n) * SCALE if verify else None
    merged_lower = 0
    merged_upper = (1 << 64) - 1
    for mode in modes:
        test_small = type(small).from_buffer_copy(small)
        test_large = type(large).from_buffer_copy(large)
        before = perf_counter()
        updates = sieve(n, root, large_count, test_small, test_large, MODES[mode])
        elapsed = perf_counter() - before
        result = test_large[1] if large_count else test_small[n]
        if verify:
            assert result.lower <= expected <= result.upper, (n, mode, result.lower, expected, result.upper)
        assert result.lower <= result.upper
        merged_lower = max(merged_lower, result.lower)
        merged_upper = min(merged_upper, result.upper)
        print(f"{mode}=[{result.lower},{result.upper}] width={result.upper - result.lower} "
              f"updates={updates} seconds={elapsed:.6f}")
        print(f"{mode}_decimal=[{decimal_bound(result.lower)},{decimal_bound(result.upper)}]")
    assert merged_lower <= merged_upper


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="shared object built from weighted_sieve.cpp")
    parser.add_argument("--endpoint", type=int, default=717162635263)
    parser.add_argument("--mode", choices=(*MODES, "all"), default="all")
    parser.add_argument("--smoke", action="store_true", help="cross-check small inputs by exact rational trial division")
    args = parser.parse_args()
    if not 1 <= args.endpoint <= 10**12:
        parser.error("endpoint must be in [1, 10^12]")
    sieve = ctypes.CDLL(str(args.library.resolve())).weighted_sieve
    sieve.argtypes = [ctypes.c_uint64, ctypes.c_uint32, ctypes.c_uint32,
                      ctypes.POINTER(Bounds), ctypes.POINTER(Bounds), ctypes.c_int]
    sieve.restype = ctypes.c_uint64
    modes = tuple(MODES) if args.mode == "all" else (args.mode,)
    if args.smoke:
        verify_blocks()
        for n in (1, 2, 4, 8, 9, 25, 97, 100, 121, 2357, 10001):
            benchmark(sieve, n, modes, verify=True)
    benchmark(sieve, args.endpoint, modes)


if __name__ == "__main__":
    main()
