"""Büthe (1.9), one closed real cell [990, 1000]. Run with Python 3.

The target is IEANTN.Nodes.ButheNumerics.v1.li_minus_pi_below_1e7.
For x >= 2 the unshifted li(x) is the integral of 1/log(t) from 2 to x
plus the integral on (0, 2] of g(t) = 1/log(t) - 1/(t - 1).
That last integral is <= 2. The analytic inputs are g_mem_Icc, li_eq and
integral_g_Ioc_two in upstream Solutions/ButheNumerics.v3/Solution.lean.

We upper-bound the first integral with trapezoids: for t > 1 the integrand
has second derivative (log(t) + 2) / (t^2 * log(t)^3) > 0. An upper bound
at the right endpoint, and a prime count at the left endpoint, cover every
real x in the cell, including its two prime jumps. All calculations below
use integers or fractions. This is a Python certificate with stated analytic
inputs. It has not been replayed by Lean.
"""

from fractions import Fraction
from math import factorial, isqrt


def log_lower_unit(value):
    """Lower bound for log(value) on [1, 2] by six positive atanh terms."""
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    return 2 * sum(z**power / power for power in range(1, 12, 2))


LOG_TWO_LOWER = log_lower_unit(Fraction(2))


def log_lower(value):
    value = Fraction(value)
    exponent = 0
    while value >= 2:
        exponent += 1
        value /= 2
    return exponent * LOG_TWO_LOWER + log_lower_unit(value)


def li_upper(endpoint):
    scale = 10**8
    upper = Fraction(2)
    start = Fraction(2)
    panels = 0
    octave = 2
    while start < endpoint:
        step = Fraction(octave, 8)
        octave_end = min(2 * octave, endpoint)
        while start < octave_end:
            end = min(start + step, octave_end)
            trapezoid = (end - start) * (1 / log_lower(start) + 1 / log_lower(end)) / 2
            # Round upwards, keeping the accumulated denominator bounded.
            numerator = -(-trapezoid.numerator * scale // trapezoid.denominator)
            upper += Fraction(numerator, scale)
            panels += 1
            start = end
        octave *= 2
    return upper, panels


def is_prime(integer):
    return integer >= 2 and all(integer % d for d in range(2, isqrt(integer) + 1))


def main():
    left, right = 990, 1000
    primes_at_left = sum(is_prime(n) for n in range(2, left + 1))
    jumps = [n for n in range(left + 1, right + 1) if is_prime(n)]
    assert primes_at_left == 166 and jumps == [991, 997]
    upper, panels = li_upper(Fraction(right))

    # sqrt(x) >= 31 and 0 < log(x) < 7 throughout the cell.
    assert 31**2 <= left
    assert sum(Fraction(7**j, factorial(j)) for j in range(16)) > right
    lower = Fraction(31, 7) * (Fraction(195, 100) + Fraction(39, 10 * 7)
                               + Fraction(195, 10 * 7**2))
    slack = lower - (upper - primes_at_left)
    assert slack > 0
    print(f"cell = [{left}, {right}], pi(left) = {primes_at_left}, prime jumps = {jumps}")
    print(f"panels = {panels}, li(right) <= {upper}, RHS >= {lower}")
    print(f"certified slack >= {slack}")


if __name__ == "__main__":
    main()
