"""Recheck the wheel and rational constants for the lower Mertens endpoint."""

from fractions import Fraction
from math import factorial, gcd, prod


def main():
    start = 1_000_002_830_352
    extension = 1_014_000
    last = start + extension
    wheel_primes = (2, 3, 5, 7, 11, 13)
    wheel = prod(wheel_primes)
    reduced = sum(gcd(residue, wheel) == 1 for residue in range(wheel))
    assert wheel == 30_030 and reduced == 5_760

    for prime in wheel_primes:
        lower_power = 1
        while lower_power * prime <= start:
            lower_power *= prime
        upper_power = lower_power * prime
        assert lower_power <= start < last < upper_power
        print(f"p={prime}: consecutive powers {lower_power} and {upper_power}")

    exp_lower = sum(Fraction(1, factorial(j)) for j in range(5))
    assert exp_lower == Fraction(65, 24) > Fraction(27, 10)
    assert last < Fraction(27, 10) ** 28

    sqrt_anchor_upper = 1_000_002
    assert 1_000_000 ** 2 <= start < sqrt_anchor_upper ** 2
    slope = Fraction(28 * reduced, wheel) - 1
    assert slope > 0
    bound = Fraction(94, 100) * sqrt_anchor_upper + slope * extension + 28 * reduced
    margin = Fraction(554, 100) * 1_000_000 - bound
    assert bound == Fraction(1_521_602_517, 275)
    assert margin == Fraction(1_897_483, 275) > 0

    print(f"wheel={wheel}, reduced residues={reduced}")
    print(f"m0={start}, extension={extension}, last m={last}, last n={last + 1}")
    print(f"strict upper bound on psi(m)-m: {bound}")
    print(f"margin below 5.54 sqrt(m): at least {margin}")


if __name__ == "__main__":
    main()
