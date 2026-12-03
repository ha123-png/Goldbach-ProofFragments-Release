"""Find and verify an endpoint using the two existing exact prime-count anchors."""

import argparse
from fractions import Fraction
import json
from math import factorial, isqrt
from pathlib import Path


SCALE = 10**15
BETA = Fraction(1914, 1000)
FIRST_ANCHOR, FIRST_COUNT = 110485487615, 4531196877
SECOND_ANCHOR, SECOND_COUNT = 110485553151, 4531199508
OLD_RIGHT = 110485882769
SUFFIX_LEFT = OLD_RIGHT + 1
CAP = 10**12


def li_log_bounds(n):
    k = n.bit_length() - 1
    p = 2**k
    partial = sum(2 * SCALE * (n - p)**(2 * j + 1)
                  // ((2 * j + 1) * (n + p)**(2 * j + 1))
                  for j in range(10))
    lower_log = k * 693147180300000 + partial
    upper_log = k * 693147180800000 + partial + 300000
    upper_li = 71 + sum(n * factorial(j) * SCALE**(j + 1) // lower_log**(j + 1)
                       for j in range(16))
    return upper_li, upper_log


def check_endpoint(b):
    upper_li, upper_log = li_log_bounds(b)
    root = isqrt(SUFFIX_LEFT)
    budget = Fraction(2964 * SUFFIX_LEFT, 10**9) + BETA * root - 28
    k = budget * SCALE // upper_log
    used = Fraction(k * upper_log, SCALE)
    return {"right": b, "grid_li_upper": upper_li, "grid_log_upper": upper_log,
            "sqrt_floor": root, "root_square": root**2,
            "allowance_floor": k, "li_threshold": SECOND_COUNT + k,
            "count_margin": SECOND_COUNT + k - upper_li,
            "budget_available": str(budget), "budget_used": str(used),
            "budget_margin": str(budget - used)}


def locate():
    lo, hi = SUFFIX_LEFT, min(CAP, SUFFIX_LEFT + 65536)
    if not check_endpoint(lo)["count_margin"] >= 0 > check_endpoint(hi)["count_margin"]:
        raise ArithmeticError("search endpoints do not bracket a passing candidate")
    while hi - lo > 1:
        middle = (lo + hi) // 2
        if check_endpoint(middle)["count_margin"] >= 0:
            lo = middle
        else:
            hi = middle
    # Only assert the chosen witness and the adjacent failing comparison.
    # The floor-sum Li envelope has no global monotonicity premise here.
    result, next_trial = check_endpoint(lo), check_endpoint(hi)
    if not result["count_margin"] >= 0 > next_trial["count_margin"]:
        raise ArithmeticError("search did not return an adjacent pass/fail witness")
    return result, next_trial


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("AnchorWindow1914.bounds.json"))
    args = parser.parse_args()
    right, successor = locate()
    if not (SECOND_ANCHOR <= OLD_RIGHT < right["right"] <= CAP
            and right["root_square"] <= SUFFIX_LEFT
            and Fraction(right["budget_margin"]) >= 0):
        raise ArithmeticError("new suffix does not satisfy the endpoint proof premises")
    if (right["right"], right["allowance_floor"], right["grid_log_upper"]) != (
            110485903070, 37897, 25428153784680771):
        raise ArithmeticError("integer witness differs from AnchorWindow1914Count.lean")
    result = {"coefficient": str(BETA),
              "existing_exact_anchors": [[FIRST_ANCHOR, FIRST_COUNT], [SECOND_ANCHOR, SECOND_COUNT]],
              "previous_window": [FIRST_ANCHOR, OLD_RIGHT],
              "new_window": [FIRST_ANCHOR, right["right"]],
              "new_suffix_left": SUFFIX_LEFT,
              "new_suffix_count_lower_at_strict_prefix": SECOND_COUNT,
              "new_suffix_strict_prefix": OLD_RIGHT,
              "added_integers": right["right"] - OLD_RIGHT,
              "endpoint_witness": right, "successor_trial": successor}
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
