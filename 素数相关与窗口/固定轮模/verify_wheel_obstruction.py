"""Exact finite checks for the wheel-model discrepancy lemma.

This checks rational identities and conservative constants.  It is not a Lean
proof or an enumeration proof of the asymptotic Goldbach target.
"""
from fractions import Fraction
from math import gcd, prod
import json


def prime_factors(n):
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors.append((p, e))
        p += 1
    if n > 1:
        factors.append((n, 1))
    return factors


def phi(n):
    return prod((p - 1) * p ** (e - 1) for p, e in prime_factors(n))


def mu(n):
    f = prime_factors(n)
    return 0 if any(e > 1 for _, e in f) else (-1) ** len(f)


def ramanujan(q, h):
    # Integer divisor identity, valid without a squarefree assumption.
    g = gcd(q, h)
    return sum(d * mu(q // d) for d in range(1, g + 1) if g % d == 0)


def check_case(wheel, cutoff, ell, window):
    assert wheel % 2 == 0 and mu(wheel) != 0
    assert cutoff >= wheel and 2 * ell <= cutoff
    assert phi(ell) == ell - 1 and wheel % ell != 0
    divisors = [q for q in range(1, wheel + 1) if wheel % q == 0]
    for h in range(2 * wheel):
        explicit = prod(
            1 + Fraction(p - 1 if h % p == 0 else -1, (p - 1) ** 2)
            for p, _ in prime_factors(wheel)
        )
        expansion = sum(
            (Fraction(mu(q) ** 2 * ramanujan(q, h), phi(q) ** 2) for q in divisors),
            Fraction(0),
        )
        assert explicit == expansion, (wheel, h)
    qs = [q for q in range(1, cutoff + 1) if mu(q) != 0 and wheel % q != 0]
    weights = {q: Fraction(1, phi(q) ** 2) for q in qs}
    d0 = sum((Fraction(1, phi(q)) for q in qs), Fraction(0))
    assert window >= (ell - 1) ** 2 * d0
    assert ell in qs and 2 * ell in qs
    assert Fraction(2 * ((ell + 1) // 2), ell) - Fraction(1, ell) == 1
    assert Fraction(2, 2 * ell) - Fraction(1, ell) == 0
    assert weights[ell] == weights[2 * ell] == Fraction(1, (ell - 1) ** 2)
    energy = Fraction(0)
    for j in range(1, window):
        delta = sum((weights[q] * ramanujan(q, 2 * j) for q in qs), Fraction(0))
        energy += delta * delta
    lower = Fraction(window, 4 * (ell - 1) ** 4)
    assert energy >= lower
    return {
        "wheel": wheel,
        "cutoff": cutoff,
        "omitted_prime": ell,
        "window": window,
        "model_identity_inputs": 2 * wheel,
        "d0_exact": str(d0),
        "threshold_exact": str((ell - 1) ** 2 * d0),
        "energy_exact": str(energy),
        "energy_decimal": float(energy),
        "lower_bound_exact": str(lower),
        "lower_bound_decimal": float(lower),
        "passed": True,
    }


if __name__ == "__main__":
    result = {
        "scope": "Exact finite rational identity and constant checks; not Lean compilation",
        "cases": [
            check_case(30, 30, 7, 512),
            check_case(30, 60, 7, 512),
            check_case(210, 210, 11, 512),
            check_case(210, 240, 11, 512),
        ],
    }
    print(json.dumps(result, ensure_ascii=False, indent=2))
