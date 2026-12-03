"""Check the rational estimates used by NearRootPacketDensity.txt."""

from fractions import Fraction
from math import factorial, log2


def arctan_partial(x: Fraction, terms: int) -> Fraction:
    return sum(
        ((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(terms)),
        Fraction(0),
    )


def cosine_partial(x: Fraction, terms: int) -> Fraction:
    return sum(
        ((-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(terms)),
        Fraction(0),
    )


def cosine_of_prefix_bounds(bits: int) -> tuple[Fraction, Fraction]:
    size = 2**bits
    denominator = 2 * 50 ** (bits - 1)
    lower = upper = Fraction(0)
    for word in range(size):
        adjacent_xor = word ^ (word >> 1)
        switches = (adjacent_xor & (size // 2 - 1)).bit_count()
        stays = bits - 1 - switches
        probability = Fraction(41**stays * 9**switches, denominator)
        circular_distance = min(word, size - word)
        x = Fraction(44 * circular_distance, 7 * size)
        lower += probability * cosine_partial(x, 8)
        upper += probability * cosine_partial(x, 7)
    return lower, upper


def main() -> None:
    # Alternating series and Machin's identity give rational bounds on pi.
    a, b = Fraction(1, 5), Fraction(1, 239)
    pi_lower = 16 * arctan_partial(a, 8) - 4 * arctan_partial(b, 5)
    pi_upper = 16 * arctan_partial(a, 9) - 4 * arctan_partial(b, 4)
    assert Fraction(157, 50) < pi_lower < pi_upper < Fraction(22, 7)

    # Cosine's terms decrease from j=1 on x in [0, 22/7].
    assert Fraction(22, 7) ** 2 < 12
    bits = 10
    prefix_lower, prefix_upper = cosine_of_prefix_bounds(bits)
    assert Fraction(519, 1000) < prefix_lower <= prefix_upper < Fraction(521, 1000)

    # The first error comes from replacing pi. The second drops the tail bits.
    approximation_error = Fraction(22, 7) - Fraction(157, 50)
    approximation_error += Fraction(44, 7 * 2**bits)
    assert approximation_error < Fraction(1, 100)
    assert Fraction(509, 1000) < prefix_lower - approximation_error
    assert prefix_upper + approximation_error < Fraction(531, 1000)

    # Equivalent to the entropy h(41/50) > 17/25.
    assert 50**50 > 2**34 * 41**41 * 9**9
    assert Fraction(4, 25) < Fraction(333, 2000)

    print(f"Finite prefix cosine bounds: {float(prefix_lower):.12f}, {float(prefix_upper):.12f}")
    print("Certified cosine expectation: 509/1000 < mu < 531/1000")
    print("Certified entropy: h(41/50) > 17/25 and (1-h)/2 < 4/25")
    p = 41 / 50
    h = -p * log2(p) - (1 - p) * log2(1 - p)
    print(f"Entropy (for reference): {h:.12f}")


if __name__ == "__main__":
    main()
