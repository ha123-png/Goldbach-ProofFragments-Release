"""Certify strict overlap and perturbation boxes for the 611f incircle witness.

Replay from anywhere with: python -B verify_overlap_boxes.py
For w(t) = ((1-t²)/(1+t²), 2t/(1+t²)), the squared chord length is
4(s-t)² / ((1+s²)(1+t²)). Each coordinate changes by at most 2|s-t|.
For the new direction, |a|+|b| <= 3/2 by a²+b² = 1. With a fixed
witness point, these bounds give the local-coordinate error budget in
local_record for independently perturbed centers and half-angles.
"""
import argparse
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


INPUT_SHA256 = "f178c39eea72a29359836d1381731179b29b33f71a547529b65559cb8a468f95"
HALF = F(1, 2)
POS_SCALE = 1_000_000


def determinant(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def best_witness(first, second):
    # Minimize r subject to all eight signed local coordinates being <= r.
    # An optimal vertex has three independent active planes.
    planes = []
    for x, y, a, b in (first, second):
        for u, v in ((a, b), (-a, -b), (-b, a), (b, -a)):
            planes.append((u, v, u * x + v * y))
    best = None
    for active in combinations(planes, 3):
        u, v, c = map(tuple, zip(*active))
        minus_one = (-1, -1, -1)
        denominator = determinant((u, v, minus_one))
        if not denominator:
            continue
        r = determinant((u, v, c)) / denominator
        if r >= HALF or (best is not None and r >= best[0]):
            continue
        x = determinant((c, v, minus_one)) / denominator
        y = determinant((u, c, minus_one)) / denominator
        if all(a * x + b * y - r <= other for a, b, other in planes):
            best = (r, x, y)
    return best


def local_record(pose, point):
    x, y, a, b = pose
    px, py = point
    dx, dy = px - x, py - y
    u, v = a * dx + b * dy, -b * dx + a * dy
    slack = HALF - max(abs(u), abs(v))
    assert slack > 0 and a * a + b * b == 1 and a != -1
    t = b / (1 + a)
    assert ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)) == (a, b)
    # Local-coordinate change <= (3/2) h_center + 2 (|dx|+|dy|) h_t.
    return {
        "center": (x, y),
        "direction": (a, b),
        "t": t,
        "local_coordinates": (u, v),
        "slack": slack,
        "direction_coefficient": 2 * (abs(dx) + abs(dy)),
    }


def certify_pairs(poses):
    certified = {}
    sat_count = 0
    for i, j in combinations(range(len(poses)), 2):
        x, y, a, b = poses[i]
        X, Y, A, B = poses[j]
        dx, dy = X - x, Y - y
        span = (1 + abs(a * A + b * B) + abs(a * B - b * A)) / 2
        sat_overlap = max(abs(a * dx + b * dy), abs(-b * dx + a * dy),
                          abs(A * dx + B * dy), abs(-B * dx + A * dy)) < span
        sat_count += sat_overlap
        witness = best_witness(poses[i], poses[j])
        assert (witness is not None) == sat_overlap, (i, j)
        if witness is None:
            continue
        r, px, py = witness
        locals_ = [local_record(poses[k], (px, py)) for k in (i, j)]
        assert min(local["slack"] for local in locals_) == HALF - r
        limiting = min(local["slack"] / (F(3, 2) + local["direction_coefficient"])
                       for local in locals_)
        # Largest multiple of 10^-6 strictly below the limiting radius.
        scaled = limiting * POS_SCALE
        radius = F((scaled.numerator - 1) // scaled.denominator, POS_SCALE)
        assert radius > 0
        for local in locals_:
            local["remaining_slack"] = (
                local["slack"] - (F(3, 2) + local["direction_coefficient"]) * radius
            )
            assert local["remaining_slack"] > 0
        certified[(i, j)] = {
            "pair": (i, j),
            "point": (px, py),
            "slack": HALF - r,
            "halfwidth": radius,
            "local": locals_,
        }
    assert sat_count == len(certified) == 24
    return certified


def best_matching(candidates, size):
    def quality(edges):
        return len(edges), min((candidates[edge]["halfwidth"] for edge in edges), default=F(1))

    @cache
    def pick(available):
        if not available:
            return ()
        first = available & -available
        i = first.bit_length() - 1
        remaining = available ^ first
        best = pick(remaining)
        for j in range(i + 1, size):
            edge = (i, j)
            if not remaining & (1 << j) or edge not in candidates:
                continue
            proposed = (edge,) + pick(remaining ^ (1 << j))
            if quality(proposed) > quality(best):
                best = proposed
        return best

    return pick((1 << size) - 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("poses", type=Path)
    args = parser.parse_args()
    data = args.poses.read_bytes()
    input_hash = sha256(data).hexdigest()
    assert input_hash == INPUT_SHA256, input_hash
    rows = json.loads(data)
    assert len(rows) == 17
    poses = [(F(x, POS_SCALE), F(y, POS_SCALE), F(p, r), F(q, r))
             for x, y, p, q, r in rows]

    pairs = certify_pairs(poses)
    matching = best_matching(pairs, len(poses))
    broadest = max(pairs, key=lambda edge: pairs[edge]["halfwidth"])
    print(json.dumps({
        "input_sha256": input_hash,
        "index_convention": "zero based, same order as input",
        "strict_overlap_pairs": len(pairs),
        "all_pairs": [pairs[edge] for edge in sorted(pairs)],
        "widest_certified_pair_box": broadest,
        "maximum_disjoint_witness_matching": matching,
        "matching_common_halfwidth": min(pairs[edge]["halfwidth"] for edge in matching),
    }, indent=2, default=str))


if __name__ == "__main__":
    main()
