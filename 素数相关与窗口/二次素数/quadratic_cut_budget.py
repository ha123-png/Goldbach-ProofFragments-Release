"""Exact finite counterexample search for L-quadratic-primes-cut-527d11bf3f997273afb96be3."""

import argparse
import json
from math import isqrt
from pathlib import Path

import numpy as np
from sympy import factorint, integer_nthroot


def smallest_factors(bound):
    # Composite 4*k^2+1 has a prime factor below 2*k+1, necessarily 1 modulo 4.
    primes = np.ones(2*bound + 2, dtype=np.bool_)
    primes[:2] = False
    for p in range(2, isqrt(len(primes)-1) + 1):
        if primes[p]:
            primes[p*p::p] = False
    factors = np.zeros(bound + 1, dtype=np.int64)
    for offset in np.flatnonzero(primes[1::4])[::-1]:
        p = 4*int(offset) + 1
        nonresidue = 2
        while pow(nonresidue, (p-1)//2, p) == 1:
            nonresidue += 1
        root = pow(nonresidue, (p-1)//4, p)
        k = (root + (root % 2)*p)//2
        factors[k::p] = p
        factors[p-k::p] = p
    return factors


def add_interval(changes, lo, hi):
    if lo <= hi:
        changes[lo] += 1
        changes[hi+1] -= 1


def counts(bound):
    factors = smallest_factors(bound)
    num = np.zeros(bound+2, dtype=np.int64)
    total = np.zeros_like(num)
    for k in range(1, bound+1):
        end = min(2*k-1, bound)
        p = int(factors[k])
        value = 4*k*k+1
        smallest = p or value
        add_interval(total, k, min(end, isqrt(smallest**5-1)))
        if not p:
            continue
        q = value//p
        # 2*ceil(cuberoot(4*x^2+1)) < p excludes a composite q: its factors are >= p.
        upper = min(end, isqrt((((p-1)//2)**3 - 1)//4))
        start = k
        while start <= upper:
            log = (start+2).bit_length()-1
            last = min(upper, 2**(log+1)-3)
            add_interval(num, start, min(last, (q-p)*log*log-1))
            start = last+1
    return num.cumsum()[:bound+1], total.cumsum()[:bound+1]


def direct(x):
    z, exact = integer_nthroot(4*x*x+1, 3)
    z += not exact
    floor_root = integer_nthroot(x*x, 5)[0]
    h = x//((x+2).bit_length()-1)**2
    a = b = 0
    for k in range(x//2+1, x+1):
        value = 4*k*k+1
        prime_factors = factorint(value)
        p = min(prime_factors)
        q = value//p
        a += 2*z < p < q and q in prime_factors and h < q-p
        b += floor_root < p
    return a, b


def main(bound, output):
    num, total = counts(bound)
    for x in (*range(min(200, bound)+1), *(x for x in (253, 254, 255, 256, 511, 1009) if x <= bound)):
        assert (int(num[x]), int(total[x])) == direct(x)
    violations = np.flatnonzero(20*num > 7*total)
    best_x = 1
    for x in range(1, bound+1):
        if int(num[x])*int(total[best_x]) > int(num[best_x])*int(total[x]):
            best_x = x
    record = {"bound_inclusive": bound, "number_of_violations": int(len(violations)),
              "first_violation": int(violations[0]) if len(violations) else None,
              "maximum_at_x": best_x, "numerator": int(num[best_x]), "denominator": int(total[best_x])}
    print(record)
    if output:
        output.write_text(json.dumps(record, indent=2), encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    main(args.bound, args.output)
