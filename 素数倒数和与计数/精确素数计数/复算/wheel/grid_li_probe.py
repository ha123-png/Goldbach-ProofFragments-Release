"""Reproduce the high-range Li envelopes using integer operations."""

import argparse
import json
from fractions import Fraction
from math import ceil, factorial, isqrt
from time import perf_counter


SCALE = 10**15
START = 10**11
END = 10**12
FACTORIALS = tuple(factorial(k) for k in range(16))
SCALE_POWERS = tuple(SCALE ** (k + 1) for k in range(16))
GRID_RATIO = Fraction(4194305, 4194304)
S1_SLOPE = Fraction(48 * 337605982925523258, 210 * 2**64)
S1_ERROR = Fraction(117501, 35)
GRID_FIXED_SCALE = 2**112
BUCKET_DENSITY = GRID_RATIO.denominator
BUCKET_SPAN = 1024
BUCKET_DENOMINATOR = 120 * BUCKET_DENSITY**6
BUCKET_PADDING = 240 * BUCKET_SPAN**6


def log_bounds(n):
    k = n.bit_length() - 1
    p = 1 << k
    low_power, high_power = n - p, n + p
    low_square, high_square = low_power**2, high_power**2
    log_partial = 0
    for j in range(10):
        log_partial += 2 * SCALE * low_power // ((2 * j + 1) * high_power)
        low_power *= low_square
        high_power *= high_square
    log_lower = k * 693147180300000 + log_partial
    log_upper = k * 693147180800000 + log_partial + 300000
    return log_lower, log_upper


def li_upper(n, log_lower):
    bound = 71
    log_power = log_lower
    for coefficient, scale_power in zip(FACTORIALS, SCALE_POWERS):
        bound += n * coefficient * scale_power // log_power
        log_power *= log_lower
    return bound


def allowance_lower(n, log_upper):
    numerator = 2964 * n + 1648000000 * isqrt(n) - 28000000000
    return numerator * SCALE // (10**9 * log_upper)


def grid_bounds(a, b):
    log_lower, log_upper = log_bounds(b)
    li_bound = li_upper(b, log_lower)
    return log_lower, log_upper, li_bound, li_bound - allowance_lower(a, log_upper)


def macro_codes(a, A, B, h):
    log_lower, _ = log_bounds(a)
    _, log_upper = log_bounds(min(B, END))
    inv_log = Fraction(SCALE, log_lower)
    slope = (inv_log - S1_SLOPE) * (B - A) / h
    intercept = (li_upper(a, log_lower) - allowance_lower(a, log_upper)
                 + (A - a) * inv_log - S1_SLOPE * A + S1_ERROR)
    return ceil(256 * intercept), ceil(256 * slope)


def grid_interval_times(left, right, scale=GRID_FIXED_SCALE):
    return left[0] * right[0] // scale, left[1] * right[1] // scale + 1


def grid_power_bounds(exponent, scale=GRID_FIXED_SCALE):
    numerator = scale + scale // GRID_RATIO.denominator

    result = (scale, scale)
    power = (numerator, numerator)
    while exponent:
        if exponent % 2:
            result = grid_interval_times(result, power, scale)
        power = grid_interval_times(power, power, scale)
        exponent //= 2
    return result


def grid_power_floor(exponent):
    scale = GRID_FIXED_SCALE
    lo, hi = grid_power_bounds(exponent)
    if lo // scale != hi // scale:
        raise ValueError("directed interval straddles an integer")
    return lo // scale


def grid_index(point):
    lower, upper = 0, 2**27
    target = point * GRID_FIXED_SCALE
    while upper > lower + 1:
        middle = (lower + upper) // 2
        lo, hi = grid_power_bounds(middle)
        if hi <= target:
            lower = middle
        elif target < lo:
            upper = middle
        else:
            raise ValueError("directed interval straddles the endpoint")
    return lower


def bucket_numerator(j):
    polynomial = (155768905756044828855914889876602880 + j *
                  (37138196751343534243997286424 + j *
                   (4427217522159360409550 + j * (351843595059235 + j * (20971510 + j)))))
    return BUCKET_DENSITY * polynomial


def scan_bucket_edges():
    started = perf_counter()
    first = grid_index(START)
    last = grid_index(END) + 1
    numerators = [bucket_numerator(j) for j in range(BUCKET_SPAN)]
    upper_numerators = [numerator + BUCKET_PADDING for numerator in numerators]
    denominator = GRID_FIXED_SCALE * BUCKET_DENOMINATOR
    ambiguous = []
    edge_xor = 0
    narrowest_margin = denominator
    for start in range(first // BUCKET_SPAN * BUCKET_SPAN, last + 1, BUCKET_SPAN):
        anchor_lo, anchor_hi = grid_power_bounds(start)
        for j in range(max(0, first - start), min(BUCKET_SPAN, last + 1 - start)):
            lower = anchor_lo * numerators[j]
            upper = anchor_hi * upper_numerators[j]
            edge, remainder = divmod(lower, denominator)
            gap = (edge + 1) * denominator - upper
            if gap <= 0:
                ambiguous.append(start + j)
                edge = grid_power_floor(start + j)
            else:
                narrowest_margin = min(narrowest_margin, remainder, gap)
            edge_xor ^= edge
    return {"first_exponent": first, "last_exponent": last, "edges": last - first + 1,
            "edge_xor": edge_xor, "ambiguous_exponents": ambiguous,
            "narrowest_integer_margin": narrowest_margin / denominator,
            "wall_seconds": round(perf_counter() - started, 6)}


def scan_packed_bucket_edges(left=START, right=END, reduced_floor_only=False):
    started = perf_counter()
    first = grid_index(left)
    last = grid_index(right) + 1
    if reduced_floor_only:
        scale_bits, width, quotient_bits, reciprocal_shift = 90, 256, 31, 36
    else:
        scale_bits, width, quotient_bits, reciprocal_shift = 112, 320, 44, 48
    scale = 2**scale_bits
    denominator_shift = scale_bits + 135
    reciprocal = (2**reciprocal_shift + 14) // 15
    lanes = BUCKET_SPAN
    ones = ((1 << (width * lanes)) - 1) // ((1 << width) - 1)
    quotient_mask = ones * ((1 << quotient_bits) - 1)
    polynomial = 0
    for j in range(lanes - 1, -1, -1):
        polynomial = (polynomial << width) | bucket_numerator(j)
    upper_polynomial = polynomial + BUCKET_PADDING * ones
    denominator = scale * BUCKET_DENOMINATOR
    guard_bit = 256
    guards = (ones << guard_bit) - ones

    def packed_quotient(numerators):
        truncated = (numerators >> denominator_shift) & quotient_mask
        return ((truncated * reciprocal) >> reciprocal_shift) & quotient_mask

    blocks = 0
    first_failed_block = None
    start_aligned = first // lanes * lanes
    anchor = grid_power_bounds(start_aligned, scale)
    step = grid_power_bounds(lanes, scale)
    for start in range(start_aligned, last + 1, lanes):
        anchor_lo, anchor_hi = anchor
        numerators = anchor_lo * polynomial
        edges = packed_quotient(numerators)
        if edges != packed_quotient(anchor_hi * upper_polynomial):
            first_failed_block = start
            break
        if not reduced_floor_only:
            required = ones - 1 if start == 0 else ones
            if ((numerators - edges * denominator + guards) >> guard_bit) & required != required:
                first_failed_block = start
                break
        blocks += 1
        anchor = grid_interval_times(anchor, step, scale)
    return {"first_exponent": first, "last_exponent": last,
            "blocks": blocks, "edges_with_end_padding": blocks * lanes,
            "lane_width": width, "first_failed_exponent": first_failed_block,
            "wall_seconds": round(perf_counter() - started, 6)}


def ideal_threshold(point, mp):
    exact_slope = mp.mpf(S1_SLOPE.numerator) / S1_SLOPE.denominator
    error = mp.mpf(S1_ERROR.numerator) / S1_ERROR.denominator
    allowance = (mp.mpf("2964e-9") * point + mp.mpf("1.648") * mp.sqrt(point) - 28) / mp.log(point)
    return mp.li(point) - allowance - exact_slope * point + error


def macro_diagnostics(a, h, mp):
    b = ceil(a * GRID_RATIO**h)
    intercept, slope = macro_codes(a, a, b, h)
    current = Fraction(a)
    max_excess = (mp.mpf(0), None)
    for i in range(h + 1):
        point = min(current.numerator // current.denominator, END)
        excess = mp.mpf(intercept + i * slope) / 256 - ideal_threshold(point, mp)
        if excess > max_excess[0]:
            max_excess = excess, i
        current *= GRID_RATIO
    return {"left": a, "geometric_upper": b, "buckets": h, "coefficients": [intercept, slope],
            "observed_max_right_edge_excess": float(max_excess[0]), "max_right_edge": max_excess[1]}


def aligned_diagnostics(point, exponent, h, mp):
    start = exponent // h * h
    a = grid_power_floor(start)
    A = a + 1
    B = grid_power_floor(start + h) + 1
    intercept, slope = macro_codes(a, A, B, h)
    right_edges = [min(END, grid_power_floor(start + j)) for j in range(1, h + 1)]
    excesses = [mp.mpf(intercept + j * slope) / 256 - ideal_threshold(edge, mp)
                for j, edge in enumerate(right_edges, start=1)]
    i = exponent - start
    return {"point": point, "geometric_exponent": start, "buckets": h, "left": a,
            "geometric_left_upper": A, "geometric_right_upper": B, "coefficients": [intercept, slope],
            "point_bucket": i, "point_bucket_right": right_edges[i],
            "observed_bucket_right_excess": float(excesses[i]),
            "observed_max_right_edge_excess": float(max(excesses))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=4096)
    parser.add_argument("--macro", action="store_true", help="include the macro-block diagnostics")
    parser.add_argument("--edge-scan", action="store_true", help="test all geometric bucket edge floors")
    parser.add_argument("--packed-edge-scan", action="store_true", help="test the packed geometric floors")
    parser.add_argument("--reduced-edge-scan", action="store_true", help="test packed floors up to 99,990,000")
    parser.add_argument("--reduced-floor-scan", action="store_true", help="use 256-bit lanes on the reduced domain")
    args = parser.parse_args()
    sample_count = args.samples

    from mpmath import mp

    mp.dps = 50
    examples = []
    for point in [START, 110485487615, 717162635263, END]:
        log_lower, log_upper, li_upper, threshold = grid_bounds(point, point)
        li = mp.li(point)
        allowance = (mp.mpf("2964e-9") * point + mp.mpf("1.648") * mp.sqrt(point) - 28) / mp.log(point)
        examples.append({"point": point, "log_lower_scaled": log_lower, "log_upper_scaled": log_upper,
                         "li_upper": li_upper, "pi_threshold": threshold,
                         "observed_li_excess": float(li_upper - li),
                         "observed_threshold_excess": float(threshold - (li - allowance))})

    started = perf_counter()
    digest = 0
    for k in range(sample_count):
        point = START + (END - START) * k // sample_count
        digest ^= grid_bounds(point, point)[3]
    result = {"examples": examples, "samples": sample_count,
              "integer_wall_seconds": round(perf_counter() - started, 6), "threshold_xor": digest}
    if args.macro:
        result["macro_examples"] = [macro_diagnostics(a, h, mp) for h in [1024, 2048]
                                    for a in [110485487615, 717162635263, 999000000000]]
        result["aligned_examples"] = [aligned_diagnostics(point, exponent, h, mp) for h in [1024, 2048]
                                     for point, exponent in [(110485487615, 106653404),
                                                             (717162635263, 114498508)]]
    if args.edge_scan:
        result["edge_scan"] = scan_bucket_edges()
    if args.packed_edge_scan:
        result["packed_edge_scan"] = scan_packed_bucket_edges()
    if args.reduced_edge_scan:
        result["reduced_edge_scan"] = scan_packed_bucket_edges(1, 99_990_000)
    if args.reduced_floor_scan:
        result["reduced_floor_scan"] = scan_packed_bucket_edges(1, 99_990_000, reduced_floor_only=True)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
