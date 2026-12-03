"""Exact capacity certificate for neighborhoods of the 374 published poses.

Coordinates use millionths of a tile side. The center's two coordinates may
each change by 1/50 of a side, and the two unit-direction components by 1/50.
Pass --poses to replay using only Python's standard library.
--build OUTPUT rediscovers weights using NumPy and SciPy.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE_SHA = "624331c95b4fb2dc2b8ac06d3436630118f51aa410af22a3d396b3d91fdf82d2"
UNIT = 1_000_000
SIDE = 4_661_000
DIRECTION_DENOMINATOR = 50
CENTER_RADIUS = UNIT // 50


def load_poses(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError("Source pose list differs from the checked version")
    source = json.loads(raw)
    poses = [row[:5] for row in source["rows"]]
    if len(poses) != 374 or not all(r > 0 and a*a + b*b == r*r for _, _, a, b, r in poses):
        raise ValueError("Invalid base poses")
    return source["anchor"], poses


def covered(pose, px, py, robust=True):
    x, y, a, b, r = pose
    dx, dy = px - x, py - y
    projection = max(abs(a*dx + b*dy), abs(a*dy - b*dx))
    if not robust:
        return 2*projection < r*UNIT
    d = DIRECTION_DENOMINATOR
    # Triangle inequality for each of the two local axes. This reserves
    # the full possible change in direction and in both center coordinates.
    direction_error = r*(abs(dx) + abs(dy))
    center_error = CENTER_RADIUS*(d*(abs(a) + abs(b)) + 2*r)
    return 2*(d*projection + direction_error + center_error) < d*r*UNIT


def tally(pose, probes, robust=True):
    return sum(weight for px, py, weight in probes if covered(pose, px, py, robust))


def fits_and_avoids_anchor(pose, anchor):
    x, y, a, b, r = pose
    u, v, p, q, s = anchor
    if r <= 0 or a*a + b*b != r*r:
        return False
    if UNIT*(abs(a)+abs(b)) > 2*r*min(x, y, SIDE-x, SIDE-y):
        return False
    dx, dy = x-u, y-v
    projections = (s*(a*dx+b*dy), s*(a*dy-b*dx),
                   r*(p*dx+q*dy), r*(p*dy-q*dx))
    threshold = UNIT*(r*s + abs(a*p+b*q) + abs(a*q-b*p))
    return 2*max(map(abs, projections)) >= threshold


def build(anchor, poses, output):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix

    edges = np.arange(0, SIDE+1, 50_000, dtype=np.int64)
    xs, ys = np.meshgrid(edges, edges)
    points = np.column_stack((xs.ravel(), ys.ravel()))
    x, y, a, b, r = np.asarray(poses, dtype=np.int64).T
    d = DIRECTION_DENOMINATOR
    incidence = []
    for batch in np.array_split(points, 24):
        dx = batch[:, 0, None] - x
        dy = batch[:, 1, None] - y
        projected = np.maximum(np.abs(a*dx + b*dy), np.abs(a*dy - b*dx))
        margin = r*(np.abs(dx) + np.abs(dy)) + CENTER_RADIUS*(d*(np.abs(a) + np.abs(b)) + 2*r)
        incidence.append(2*(d*projected + margin) < d*r*UNIT)
    incidence = np.vstack(incidence)
    unique = np.unique(np.packbits(incidence, axis=1), axis=0, return_index=True)[1]
    constraints = csr_matrix(incidence[unique])
    result = linprog(-np.ones(len(poses)), A_ub=constraints, b_ub=np.ones(len(unique)),
                     bounds=(0, None), method="highs")
    if not result.success:
        raise ValueError(result.message)
    weights = np.ceil(np.maximum(0, -result.ineqlin.marginals)*1_000_000).astype(np.int64)
    probes = [[int(points[i, 0]), int(points[i, 1]), int(w)] for i, w in zip(unique, weights) if w]
    minimum = min(tally(pose, probes) for pose in poses)
    budget = sum(row[2] for row in probes)
    if minimum <= 0 or budget >= 16*minimum:
        raise ValueError("The weights give no exclusion")
    # A fit, anchor-separated pose with direct charge below the certified
    # threshold makes the limit of this certificate independently testable.
    candidates = ([x, y, 1, 0, 1] for x in range(500_000, SIDE-499_999, 50_000)
                  for y in range(500_000, SIDE-499_999, 50_000))
    outside = next(pose for pose in candidates
                   if fits_and_avoids_anchor(pose, anchor) and tally(pose, probes, False) < minimum)
    result = {"pose_source_sha256": SOURCE_SHA, "center_radius_micro": CENTER_RADIUS,
              "direction_component_radius": "1/50", "weight_budget": budget,
              "minimum_guaranteed_charge": minimum, "outside_pose": outside,
              "outside_direct_charge": tally(outside, probes, False), "probes": probes}
    output.write_text(json.dumps(result, indent=1)+"\n", encoding="utf8")


def verify(anchor, poses, source):
    cert = json.loads(source.read_text(encoding="utf8"))
    probes = cert["probes"]
    if cert["pose_source_sha256"] != SOURCE_SHA or cert["center_radius_micro"] != CENTER_RADIUS or cert["direction_component_radius"] != "1/50":
        raise ValueError("Mismatched certificate domain")
    if len({(x, y) for x, y, _ in probes}) != len(probes) or not all(
            type(w) is int and w > 0 and type(x) is int and type(y) is int
            and 0 <= x <= SIDE and 0 <= y <= SIDE for x, y, w in probes):
        raise ValueError("Invalid probe table")
    minimum = min(tally(pose, probes) for pose in poses)
    budget = sum(row[2] for row in probes)
    if (budget, minimum) != (cert["weight_budget"], cert["minimum_guaranteed_charge"]):
        raise ValueError("Charge totals disagree")
    if minimum <= 0 or budget >= 16*minimum:
        raise ValueError("Capacity certificate did not exclude 16 tiles")
    outside = cert["outside_pose"]
    charge = tally(outside, probes, robust=False)
    if not fits_and_avoids_anchor(outside, anchor) or charge != cert["outside_direct_charge"] or charge >= minimum:
        raise ValueError("Invalid outside witness")
    print(f"{len(poses)} pose boxes, {len(probes)} probes, budget {budget}, minimum charge {minimum}.")
    print(f"Disjoint tiles in the union <= {budget//minimum}; below 16 by {16*minimum-budget} weight units.")
    print(f"Legal pose outside the certificate: {outside}, exact charge {charge}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, metavar="OUTPUT")
    parser.add_argument("--certificate", type=Path, default=HERE / "weighted_probes.json")
    parser.add_argument("--poses", type=Path, required=True)
    args = parser.parse_args()
    anchor, poses = load_poses(args.poses)
    if args.build:
        build(anchor, poses, args.build)
    verify(anchor, poses, args.build or args.certificate)
