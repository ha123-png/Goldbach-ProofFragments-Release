"""Replay the 13-clique bound on closed boxes about 374 frozen poses.

The boxes constrain (x, y, a, b) componentwise; a²+b²=1 still applies.
For each of the four unit separating axes n, and other-square axes m,k,
the nominal slack is g=(1+|n·m|+|n·k|)/2 - |n·d|,
where d is the nominal difference of centers.

Independent perturbations of radius r change d by at most 2r per
component. For perturbed axis n', |n'|_1<=3/2, so the center projection
changes by at most (3+|dx|+|dy|)r. A dot product between two axes changes
by at most 3r, from (n'-n)·m+n'·(m'-m) and both L1 axis bounds.
Taking absolute values cannot increase an error. The support half-sum
therefore falls by at most 3r. Each strict SAT gap stays positive if
g > (6+|dx|+|dy|)r. Strictness on all four axes gives intersecting
interiors. Same-box pairs are included with the same calculation.
"""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path


COVER_HASH = "fe6a8bd72946f2e11a021f917a9062dbbb73749083943a52a33cac4599922fdf"
WALL_HASH = "624331c95b4fb2dc2b8ac06d3436630118f51aa410af22a3d396b3d91fdf82d2"
SCALE = 1_000_000
RADIUS_SCALE = 1_000_000_000_000


def load(path, expected_hash):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected_hash:
        raise ValueError(f"Unexpected input bytes: {path}")
    return json.loads(data)


def edge(i, j, poses):
    x, y, a, b = poses[i]
    X, Y, c, d = poses[j]
    dx, dy = X - x, Y - y
    supports = (1 + abs(a * c + b * d) + abs(a * d - b * c)) / 2
    projections = tuple(abs(u * dx + v * dy) for u, v in ((a, b), (-b, a), (c, d), (-d, c)))
    gap = supports - max(projections)
    coefficient = 6 + abs(dx) + abs(dy)
    if gap <= 0:
        raise ValueError(f"Non-strict overlap at {i}, {j}: {gap}")
    return {
        "pair": (i, j),
        "half_support": supports,
        "absolute_projections": projections,
        "nominal_minimum_gap": gap,
        "error_coefficient": coefficient,
        "strict_radius_limit": gap / coefficient,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--poses", type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    cover = load(here.parent / "联合冲突/conflict_certificate.json", COVER_HASH)
    wall = load(args.poses, WALL_HASH)
    if cover["input_sha256"]["wall_rule_obstruction.json"] != WALL_HASH:
        raise ValueError("Pose pool does not belong to the clique certificate")
    poses = [(F(x, SCALE), F(y, SCALE), F(a, r), F(b, r))
             for x, y, a, b, r, *_ in wall["rows"]]
    groups = cover["conflict_cliques"]
    if (len(poses) != 374 or len(groups) != 13 or any(not group for group in groups)
            or sorted(i for group in groups for i in group) != list(range(len(poses)))
            or any(a * a + b * b != 1 for _, _, a, b in poses)):
        raise ValueError("Invalid pose pool or clique partition")

    buckets = [[edge(i, j, poses) for i, j in combinations_with_replacement(group, 2)]
               for group in groups]
    edges = [item for bucket in buckets for item in bucket]
    bottleneck = min(edges, key=lambda item: item["strict_radius_limit"])
    strict_limit = bottleneck["strict_radius_limit"]
    scaled = strict_limit * RADIUS_SCALE
    radius = F((scaled.numerator - 1) // scaled.denominator, RADIUS_SCALE)
    if radius <= 0:
        raise ValueError("Increase the radius precision")
    for item in edges:
        remaining = item["nominal_minimum_gap"] - item["error_coefficient"] * radius
        if remaining <= 0:
            raise ValueError(f"Perturbed gap fails at {item['pair']}")
        item["remaining_gap_lower_bound"] = remaining

    print(json.dumps({
        "input_sha256": {"conflict_certificate.json": COVER_HASH, "wall_rule_obstruction.json": WALL_HASH},
        "indices": "zero based",
        "boxes": len(poses),
        "packing_upper_bound_in_union": len(groups),
        "uniform_closed_box_radius": radius,
        "within_clique_distinct_pairs": len(edges) - len(poses),
        "same_box_pairs": len(poses),
        "worst_unperturbed_edge": min(edges, key=lambda item: item["nominal_minimum_gap"]),
        "worst_radius_edge": bottleneck,
        "worst_perturbed_edge": min(edges, key=lambda item: item["remaining_gap_lower_bound"]),
        "per_clique": [
            {"clique": index, "box_count": len(group), "pair_count_with_diagonal": len(bucket),
             "worst_radius_edge": min(bucket, key=lambda item: item["strict_radius_limit"])}
            for index, (group, bucket) in enumerate(zip(groups, buckets))
        ],
    }, indent=2, default=str))


if __name__ == "__main__":
    main()
