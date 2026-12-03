"""Replay existing signed grid channels. This program does not sieve or count primes."""

from fractions import Fraction
from hashlib import file_digest
import json
from math import isqrt
from pathlib import Path
import sys

import numpy as np


FIRST_N, LAST_N = 100_000_692_369, 10**12
FIRST_K, PAST_K = 106_235_202, 115_892_917
COUNT = PAST_K - FIRST_K
Q = 2**22
EDGE_SCALE = 2**112
CODE_SCALE = 256
STAGES = (97, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89)
SMALL_CHANNELS = tuple(f"p{p}" for p in STAGES)
CHANNEL_NAMES = (*SMALL_CHANNELS, "deg2", "deg3", "deg4", "deg5", "pairs")
SLOPE = Fraction(48 * 337605982925523258, 210 * 2**64)
COST = Fraction(117501, 35)
CONTINUATION = SLOPE.denominator * COST.denominator
SLOPE_NUM = SLOPE.numerator * COST.denominator
COST_NUM = COST.numerator * SLOPE.denominator

sys.dont_write_bytecode = True
replay = Path(__file__).resolve().parents[2] / "精确素数计数" / "复算"
sys.path[:0] = [str(replay / "primecount"), str(replay / "wheel")]
from grid_li_probe import SCALE as LOG_SCALE, li_upper, log_bounds
from integer_grid_slabs import bounds, edge


def sha256(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def residual_from_channels(directory, receipt):
    summaries = receipt["channels"]
    if len(summaries) != len(CHANNEL_NAMES):
        raise ValueError("expected 26 signed channels")
    twice = np.zeros(COUNT, dtype=np.int64)
    twice_initial = 2456
    for key, expected in zip(CHANNEL_NAMES, summaries, strict=True):
        meta = json.loads((directory / f"{key}.json").read_text(encoding="utf-8"))
        path = directory / f"{key}.npy"
        if (meta != expected or sha256(path) != meta["sha256"]
                or (meta["first"], meta["last"]) != (FIRST_K, PAST_K - 1)):
            raise ValueError(f"channel {key} does not match the source receipt")
        lane = np.load(path, mmap_mode="r", allow_pickle=False)
        if lane.shape != (COUNT,) or lane.dtype != np.dtype("<i4"):
            raise ValueError(f"channel {key} does not contain {COUNT} signed 32-bit lanes")
        scale = 2 if key in SMALL_CHANNELS else 1
        # A signed 32-bit lane multiplied by two fits in int64, but not in int32.
        twice += np.multiply(lane, scale, dtype=np.int64)
        twice_initial += scale * meta["initial"]
    if twice_initial % 2 or np.any(twice & 1):
        raise ValueError("nonintegral combined residual")
    twice //= 2
    net_min = int(twice.min())
    negative_steps = int(np.count_nonzero(twice[1:] < 0))
    np.cumsum(twice, out=twice)
    twice += twice_initial // 2
    return twice, {"initial_residual": twice_initial // 2,
                   "negative_steps_after_first": negative_steps, "minimum_step": net_min}


def floor_at(k):
    lo, hi = bounds(Q, k)
    integer = lo // EDGE_SCALE
    if not integer * EDGE_SCALE < lo <= hi < (integer + 1) * EDGE_SCALE:
        raise ArithmeticError(f"ambiguous strict integer edge at exponent {k}")
    return integer


def interval(k, past):
    return [max(FIRST_N, 1 + floor_at(k)), min(LAST_N, floor_at(past))]


def strict_prefixes():
    """Yield each bucket's preceding integer, with the first bucket clipped."""
    lo, hi = bounds(Q, FIRST_K)
    for i in range(COUNT):
        floor = lo >> 112
        if (floor << 112) >= lo or hi >= (floor + 1) << 112:
            raise ArithmeticError(f"ambiguous strict integer edge at exponent {FIRST_K + i}")
        yield max(floor, FIRST_N - 1)
        lo += lo >> 22
        hi += (hi + Q - 1) >> 22
        # Re-anchor at each original macro to prevent accumulated drift.
        if (i + 1) % 1024 == 0:
            lo, hi = bounds(Q, FIRST_K + i + 1)


def ordinary_ceil(n):
    return -((COST_NUM - SLOPE_NUM * n) // CONTINUATION)


def strict_count_floors(residual):
    first_prefix_index = edge(Q, FIRST_N - 1)[0] - FIRST_K
    if first_prefix_index != 0:
        raise ValueError("first strict prefix lies outside the cached first bucket")
    ordinary = np.fromiter(map(ordinary_ceil, strict_prefixes()), dtype=np.int64, count=COUNT)
    ordinary[0] += residual[0]
    ordinary[1:] += residual[:-1]
    return ordinary


def allowance(a, log_hi, beta):
    numerator = 2964 * a - 28 * 10**9 + beta * isqrt(a) * 10**9
    return numerator * LOG_SCALE // (10**9 * log_hi)


def verify_points(residual, receipt, points_path):
    import csv

    with points_path.open(encoding="ascii", newline="") as stream:
        native_points = {int(row["x"]): int(row["pi_bound"]) for row in csv.DictReader(stream)
                         if int(row["side"]) == -1}
    expected_points = [100000692369, 110485487615, 717162635263, 717163315199, 1000000000000]
    if receipt["points"] != expected_points:
        raise ValueError("the original five independent check points have changed")
    replayed = [ordinary_ceil(n) + int(residual[edge(Q, n)[0] - FIRST_K]) for n in receipt["points"]]
    if replayed != receipt["pi_lower"] or replayed != [native_points[n] for n in receipt["points"]]:
        raise ValueError("cached signed channels do not reproduce the five independent point bounds")
    return dict(zip(receipt["points"], replayed, strict=True))


