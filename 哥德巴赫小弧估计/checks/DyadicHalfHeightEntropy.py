"""Exact finite estimates for the half-height Markov block construction."""
from fractions import Fraction
from math import factorial


def cosine_lower(bound):
    # bound = 2 * maximal distance to an integer in the given cell.
    x = Fraction(22, 7) * bound
    taylor = sum((-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(8))
    return taylor - bound * (Fraction(22, 7) - Fraction(157, 50))


def expected_lower(bits):
    cells = 1 << bits
    average = Fraction()
    for word in range(cells // 2):
        flips = ((word ^ (word >> 1)) & ((1 << (bits - 1)) - 1)).bit_count()
        # Complementary words have identical weights and cosine minima.
        mass = Fraction(3**flips * 13 ** (bits - 1 - flips), 16 ** (bits - 1))
        average += mass * cosine_lower(Fraction(2 * (word + 1), cells))
    return average


if __name__ == "__main__":
    lower = expected_lower(9)
    assert lower > Fraction(501, 1000)
    assert 16**400 > 2**276 * 3**75 * 13**325
    print("floor(10^6 * lower cosine mean) =", lower * 10**6 // 1)
    print("binary entropy of 3/16 > 69/100")

