"""Check all sixteen strict integer inequalities for 1 <= x < 17."""

from fractions import Fraction
from math import factorial, gcd


def main():
    exp_lower = sum(Fraction(1, factorial(j)) for j in range(5))
    assert exp_lower == Fraction(65, 24) > Fraction(27, 10)
    lcm = 1
    for n in range(1, 17):
        lcm *= n // gcd(lcm, n)
        gap = 27 ** n - 10 ** n * lcm
        assert gap > 0, (n, lcm, gap)
        print(f"n={n:2d} lcm={lcm:6d} integer gap={gap}")
    print("16 exact inequalities passed")


if __name__ == "__main__":
    main()
