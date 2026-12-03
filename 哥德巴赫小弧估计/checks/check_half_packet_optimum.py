"""Exact-rational checks for HalfPacketTransferOptimum.txt."""

from fractions import Fraction as Q
from math import comb, factorial


def chebyshev_weights(coefficients: tuple[str, ...]) -> list[Q]:
    """Convert a short Chebyshev expansion to coefficients in powers of x."""
    degree = len(coefficients)
    previous = [Q(1)] + [Q(0)] * degree
    current = [Q(0), Q(1)] + [Q(0)] * (degree - 1)
    result = previous.copy()
    for coefficient in map(Q, coefficients):
        result = [a + coefficient * b for a, b in zip(result, current)]
        previous, current = current, [
            2 * a - b for a, b in zip([Q(0)] + current[:-1], previous)
        ]
    return result


def taylor_exp(tilt: Q, degree: int) -> tuple[list[Q], Q]:
    """Taylor coefficients and a uniform error on [-tilt, tilt]."""
    assert 0 < tilt < 1
    polynomial = [tilt**j / factorial(j) for j in range(degree + 1)]
    next_term = tilt ** (degree + 1) / factorial(degree + 1)
    return polynomial, next_term / (1 - tilt / (degree + 2))


def bernstein(poly: list[Q]) -> list[Q]:
    """Coefficients relative to binom(m,k) u^k (1-u)^(m-k)."""
    degree = len(poly) - 1
    return [
        sum(
            (poly[j] * Q(comb(k, j), comb(degree, j)) for j in range(k + 1)),
            Q(0),
        )
        for k in range(degree + 1)
    ]


def check_sample(
    tilt: str, eigenvalue: str, coefficients: tuple[str, ...]
) -> tuple[Q, Q]:
    t = Q(tilt)
    lam = Q(eigenvalue)
    margin = Q("0.000000000001")
    assert sum(abs(Q(a)) for a in coefficients) <= Q(1, 4)
    weight = chebyshev_weights(coefficients)
    exp_poly, error = taylor_exp(t, 16)
    terms = (len(exp_poly) + len(weight)) // 2
    # Pairing x and -x discards odd powers, then set u=x².
    numerator = [Q(0)] * terms
    for i, a in enumerate(exp_poly):
        for j, b in enumerate(weight):
            if (i + j) % 2 == 0:
                numerator[(i + j) // 2] += a * b
    # The target point has cosine 2u-1.
    denominator = [Q(0)] * terms
    for j, b in enumerate(weight):
        for i in range(j + 1):
            denominator[i] += b * comb(j, i) * 2**i * (-1) ** (j - i)
    # The positive weight is everywhere at most 5/4.
    uniform_error = Q(5, 4) * error
    upper = [(lam + margin) * a - b for a, b in zip(denominator, numerator)]
    lower = [b - (lam - margin) * a for a, b in zip(denominator, numerator)]
    upper[0] -= uniform_error
    lower[0] -= uniform_error
    assert min(bernstein(upper)) > 0
    assert min(bernstein(lower)) > 0
    exp_half, half_error = taylor_exp(t / 2, 16)
    exp_lower = sum(exp_half)
    return (lam - margin) / (exp_lower + half_error), (lam + margin) / exp_lower


def log_bounds(x: Q) -> tuple[Q, Q]:
    assert x >= 1
    z = (x - 1) / (x + 1)
    terms = 25
    lower = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    remainder = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, lower + remainder


def main() -> None:
    samples = [
        ("0.64955", "1.155433362359194",
         ("0.1374984424598740", "0.0015984052930052", "0.0000072123391660",
          "0.0000000169958249", "0.0000000000244242", "0.0000000000000235")),
        ("0.64960", "1.155462246291178",
         ("0.1375210356709899", "0.0015989394642194", "0.0000072159583946",
          "0.0000000170071700", "0.0000000000244445", "0.0000000000000235")),
        ("0.64962", "1.155473800835605",
         ("0.1375300734431149", "0.0015991531704255", "0.0000072174065134",
          "0.0000000170117099", "0.0000000000244526", "0.0000000000000235")),
        ("0.64965", "1.155491133693321",
         ("0.1375436306237884", "0.0015994737701538", "0.0000072195791500",
          "0.0000000170185218", "0.0000000000244648", "0.0000000000000236")),
    ]
    outer, left, middle, right = [check_sample(*sample) for sample in samples]
    assert middle[1] < min(left[0], right[0])
    assert left[1] < outer[0]
    assert Q(samples[3][0]) - Q(samples[1][0]) == Q(samples[1][0]) - Q(samples[0][0])
    base_lower, base_upper = Q("0.835020064"), Q("0.835020067")
    assert left[0] ** 2 / outer[1] > base_lower
    assert middle[1] < base_upper
    log2_lower, log2_upper = log_bounds(Q(2))
    inverse_upper_log, _ = log_bounds(1 / base_upper)
    _, inverse_lower_log = log_bounds(1 / base_lower)
    assert inverse_upper_log > 2 * Q("0.130058613") * log2_upper
    assert inverse_lower_log < 2 * Q("0.13005862") * log2_lower
    for sample, (lower, upper) in zip(samples, [outer, left, middle, right]):
        print(f"tilt {sample[0]}: [{float(lower):.14f}, {float(upper):.14f}]")
    print("Certified: 0.835020064 < optimal tilt base < 0.835020067")
    print("Certified n-exponent range: (0.130058613, 0.13005862)")


if __name__ == "__main__":
    main()
