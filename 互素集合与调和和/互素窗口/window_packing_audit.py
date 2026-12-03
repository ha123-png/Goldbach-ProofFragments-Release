"""Exact short-window maxima for pairwise coprime positive integers."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt


def primes_to(m):
    return [p for p in range(2, m + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def residue_masks(m, p):
    return [sum(1 << (i - 1) for i in range(1, m + 1) if i % p == r)
            for r in range(p)]


def parity_candidates(m, size):
    # At most one member of a coprime family is even.
    for parity in (0, 1):
        main = tuple(1 << (i - 1) for i in range(1, m + 1) if i % 2 == parity)
        other = tuple(1 << (i - 1) for i in range(1, m + 1) if i % 2 != parity)
        for parts in combinations(main, size):
            yield sum(parts)
        for parts in combinations(main, size - 1):
            subset = sum(parts)
            for exception in other:
                yield subset | exception


def eligible(bits, masks):
    return any((bits & mask).bit_count() <= 1 for mask in masks)


def maximum_window(m):
    primes = primes_to(m)
    masks = {p: residue_masks(m, p) for p in primes}
    for size in range(min(m, (m + 1) // 2 + 1), 0, -1):
        # When size < 2p some residue has at most one selected offset.
        checks = [masks[p] for p in primes if p > 2 and 2 * p <= size]
        for bits in parity_candidates(m, size):
            if not all(eligible(bits, residues) for residues in checks):
                continue
            offsets = [i for i in range(1, m + 1) if bits >> (i - 1) & 1]
            n, modulus = 0, 1
            for p in primes:
                r = next(r for r, mask in enumerate(masks[p])
                         if (bits & mask).bit_count() <= 1)
                n += modulus * (((r - n) * pow(modulus, -1, p)) % p)
                modulus *= p
            if n <= m:
                n += ((m - n) // modulus + 1) * modulus
            assert all(gcd(n - a, n - b) == 1 for a, b in combinations(offsets, 2))
            if m <= 12:
                brute = max(s.bit_count() for s in range(1 << m)
                            if all(eligible(s, residues) for residues in masks.values()))
                assert size == brute
            return size, len(primes), n, offsets
    raise AssertionError("singleton window missing")


if __name__ == "__main__":
    budget = Fraction(0)
    print("m\tmax_count\tpi(m)\twitness_n\toffsets")
    for m in range(1, 41):
        size, count, n, offsets = maximum_window(m)
        budget += Fraction(max(0, size - count), m * (m + 1))
        print(m, size, count, n, ",".join(map(str, offsets)), sep="\t")
    print("finite_positive_excess_budget", budget, float(budget), sep="\t")
