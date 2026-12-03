"""Exhaustively check Fejer window endpoint identities over small Gaussian integers."""
from fractions import Fraction
from itertools import product

VALUES = ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))

def test_case(coefficients, width):
    length = len(coefficients)
    starts = range(1 - width, length)
    windows = [
        (sum(x for k, (x, _) in enumerate(coefficients) if start <= k < start + width),
         sum(y for k, (_, y) in enumerate(coefficients) if start <= k < start + width))
        for start in starts
    ]
    total_x = sum(x for x, _ in coefficients)
    total_y = sum(y for _, y in coefficients)
    assert sum(x for x, _ in windows) == width * total_x
    assert sum(y for _, y in windows) == width * total_y

    gram = Fraction(sum(max(0, width - abs(k - l)) * (x * a + y * b)
                        for k, (x, y) in enumerate(coefficients)
                        for l, (a, b) in enumerate(coefficients)), width)
    assert gram == Fraction(sum(x*x + y*y for x, y in windows), width)

    count = len(starts)
    mean_x = Fraction(width * total_x, count)
    mean_y = Fraction(width * total_y, count)
    centered = sum((x - mean_x) ** 2 + (y - mean_y) ** 2 for x, y in windows) / width
    assert gram - Fraction(width * (total_x**2 + total_y**2), count) == centered
    assert centered >= 0

count = 0
for length in range(1, 5):
    for coefficients in product(VALUES, repeat=length):
        for width in range(1, length + 3):
            test_case(coefficients, width)
            count += 1
print(f"{count} exact complex-integer boundary cases passed, lengths 1..4 and widths 1..length+2.")
