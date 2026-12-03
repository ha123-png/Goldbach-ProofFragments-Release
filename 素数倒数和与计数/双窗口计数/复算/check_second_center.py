"""Recompute the integer and rational witnesses around the second exact anchor."""

from fractions import Fraction
import json
from math import isqrt
from pathlib import Path

from check_anchor_bound import SCALE, li_log_bounds


CENTER = 717162635263
COUNT = 27313039356
BETA = Fraction("1.914")
DENOM, NUM, ERROR = 200560490130, 30656102400, 76858041073152


def allowance(a, b):
    _, log_upper = li_log_bounds(b)
    budget = Fraction(2964 * a, 10**9) + BETA * isqrt(a) - 28
    return budget * SCALE // log_upper, log_upper, budget


def loss(n):
    return Fraction(NUM * (CENTER - n) + ERROR, DENOM)


def point_left(n, integral):
    k, _, _ = allowance(n, CENTER)
    li, _ = li_log_bounds(n)
    reduction = loss(n)
    if integral:
        reduction = reduction.numerator // reduction.denominator
    return COUNT - reduction + k - li


def point_right(n):
    return COUNT + allowance(CENTER, n)[0] - li_log_bounds(n)[0]


def adjacent_tests(lo, hi, passed, passing_on_left):
    if not (passed(lo) == passing_on_left and passed(hi) != passing_on_left):
        raise ArithmeticError("invalid search bracket")
    while hi - lo > 1:
        m = (lo + hi) // 2
        if passed(m) == passing_on_left:
            lo = m
        else:
            hi = m
    return (lo, hi) if passing_on_left else (hi, lo)


def budget_witness(a, b):
    k, log_upper, budget = allowance(a, b)
    return {"left": a, "right": b, "sqrt_lower": isqrt(a), "log_upper_scaled": log_upper,
            "K": k, "rational_budget_margin": str(budget - Fraction(k * log_upper, SCALE))}


def main():
    low, low_previous = adjacent_tests(CENTER - 2**23, CENTER,
        lambda n: point_left(n, True) >= 0, passing_on_left=False)
    affine, _ = adjacent_tests(CENTER - 2**23, CENTER,
        lambda n: point_left(n, False) >= 0, passing_on_left=False)
    high, high_next = adjacent_tests(CENTER, CENTER + 2**23,
        lambda n: point_right(n) >= 0, passing_on_left=True)

    k, _, _ = allowance(low, CENTER)
    small = []
    u = low
    while u < affine:
        e = loss(u).numerator // loss(u).denominator
        count = COUNT - e
        passing = [v for v in range(u, affine) if li_log_bounds(v)[0] <= count + k]
        if not passing:
            raise ArithmeticError(f"no initial segment at {u}")
        v = max(passing)
        li, _ = li_log_bounds(v)
        small.append({"interval": [u, v], "integer_loss": e, "count_lower": count,
                      "li_upper": li, "count_margin": count + k - li})
        u = v + 1

    li_affine, log_upper_affine = li_log_bounds(affine)
    log_lower_affine = log_upper_affine - (affine.bit_length() - 1) * 500000 - 300000
    ka = allowance(affine, CENTER)[0]
    slope, density = Fraction(1, 27), Fraction(NUM, DENOM)
    margin = COUNT - loss(affine) + ka - li_affine
    if not (log_lower_affine >= 27 * SCALE and 0 < slope <= density and margin >= 0):
        raise ArithmeticError("the left tangent does not give a safe interval")
    if (low, affine, high, k, ka, allowance(CENTER, high)[0], li_affine) != (
            717161916518, 717161916531, 717164926069, 137242, 137242, 137242, 27313066355):
        raise ArithmeticError("computed witnesses differ from SecondCenterWindow.lean")
    if [s["interval"] for s in small] != [[717161916518, 717161916525], [717161916526, 717161916530]]:
        raise ArithmeticError("initial segments differ from SecondCenterWindow.lean")
    result = {"window": [low, high], "center_exact": [CENTER, COUNT], "beta": str(BETA),
              "length": high - low + 1, "extends_left": CENTER - low, "extends_right": high - CENTER,
              "prime_increment_scaled": {"denominator": DENOM, "slope_numerator": NUM, "error_numerator": ERROR},
              "left_budget": budget_witness(low, CENTER), "left_initial_segments": small,
              "left_affine": {"interval": [affine, CENTER], "li_upper_at_left": li_affine,
                              "log_lower_at_left_scaled": log_lower_affine, "slope": str(slope),
                              "margin_at_left": str(margin), "budget": budget_witness(affine, CENTER)},
              "right_monotone": {"interval": [CENTER + 1, high], "li_upper_at_right": li_log_bounds(high)[0],
                                 "count_margin": point_right(high), "budget": budget_witness(CENTER, high)},
              "adjacent_failed_tests": {"left": [low_previous, str(point_left(low_previous, True))],
                                        "right": [high_next, point_right(high_next)]}}
    output = json.dumps(result, indent=2) + "\n"
    Path(__file__).with_name("SecondCenterWindow.bounds.json").write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
