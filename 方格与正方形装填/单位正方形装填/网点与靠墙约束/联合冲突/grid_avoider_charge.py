"""Replay exact branch-and-bound for weighted probes on a grid-avoiding tile."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import time


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "加权探针" / "weighted_probes.json"
DEPTH = 24
DYADIC = 1 << DEPTH
S = 3_000_000 * DYADIC
T = 12 * DYADIC
C = 1 << 36
MICRO = S // 1_000_000
SIDE = 4_661_000 * MICRO
AX = AY = 546_000 * MICRO
P, Q, R = 220, 21, 221
TARGET = 224_000
GRID_VALUES = [(2997 + 2663 * i) * (S // 3000) for i in range(4)]
GRID = list(product(GRID_VALUES, repeat=2))
CENTERS = list(zip([9 * S // 16] + [g + 23 * S // 100 for g in GRID_VALUES],
                   [g - 23 * S // 100 for g in GRID_VALUES] + [SIDE - 9 * S // 16]))
START = [(*x, *y, *t) for x, y, t in product(CENTERS, CENTERS, ((-5 * DYADIC, 0), (0, 5 * DYADIC)))]


def ceiling(numerator, denominator):
    return -((-numerator) // denominator)


@lru_cache(maxsize=65536)
def direction_bounds(lo, hi):
    near, far = (0 if lo <= 0 <= hi else min(abs(lo), abs(hi))), max(abs(lo), abs(hi))
    a0 = C * (T * T - far * far) // (T * T + far * far)
    a1 = ceiling(C * (T * T - near * near), T * T + near * near)
    b0 = C * 2 * T * lo // (T * T + lo * lo)
    b1 = ceiling(C * 2 * T * hi, T * T + hi * hi)
    return a0, a1, b0, b1


def minabs(lo, hi):
    return 0 if lo <= 0 <= hi else min(abs(lo), abs(hi))


def projection_data(box):
    xl, xh, yl, yh, tl, th = box
    a0, a1, b0, b1 = direction_bounds(tl, th)
    a_abs, b_abs = max(abs(a0), abs(a1)), max(abs(b0), abs(b1))
    rx, ry = xh - xl, yh - yl
    return (xl + xh, yl + yh, rx, ry, a0 + a1, b0 + b1, a1 - a0, b1 - b0,
            2 * (a_abs * rx + b_abs * ry), 2 * (b_abs * rx + a_abs * ry))


def point_projection(u, v, data):
    xm, ym, _, _, a, b, da, db, mt, nt = data
    dx, dy = 2 * u - xm, 2 * v - ym
    return max(abs(a * dx + b * dy) + da * abs(dx) + db * abs(dy) + mt,
               abs(a * dy - b * dx) + da * abs(dy) + db * abs(dx) + nt)


def classify(box, probes, target):
    xl, xh, yl, yh, tl, th = box
    a0, a1, b0, b1 = direction_bounds(tl, th)
    if 2 * min(xh, yh, SIDE - xl, SIDE - yl) * C < S * (a0 + minabs(b0, b1)):
        return "walls", 0
    data = projection_data(box)
    xm, ym, rx, ry = data[:4]
    for u, v in GRID:
        dx, dy = abs(2 * u - xm) + rx, abs(2 * v - ym) + ry
        if dx * dx + dy * dy < S * S:
            return "grid_incircle", 0
        if point_projection(u, v, data) < 2 * S * C:
            return "grid_projection", 0
    threshold = S * (C * R + minabs(P * a0 + Q * b0, P * a1 + Q * b1)
                     + minabs(P * b0 - Q * a1, P * b1 - Q * a0))
    if R * point_projection(AX, AY, data) < 2 * threshold:
        dx, dy = xm - 2 * AX, ym - 2 * AY
        fixed_bound = max(abs(P * dx + Q * dy) + P * rx + Q * ry,
                          abs(P * dy - Q * dx) + Q * rx + P * ry)
        if C * fixed_bound < threshold:
            return "anchor_overlap", 0
    weight = 0
    for u, v, w in probes:
        if point_projection(u, v, data) < 2 * S * C:
            weight += w
            if weight >= target:
                return "charge", weight
    return None, weight


def interval_linear(a, x, b, y):
    terms = [tuple(u * v for u, v in product(left, right))
             for left, right in ((a, x), (b, y))]
    return sum(map(min, terms)), sum(map(max, terms))


def audit_leaf(box, reason, weight, probes):
    """Independent replay using exact rational endpoint products, with no rounding."""
    xl, xh, yl, yh, tl, th = box
    tlo, thi = Fraction(tl, T), Fraction(th, T)

    def cosine(t):
        return (1 - t * t) / (1 + t * t)

    def sine(t):
        return 2 * t / (1 + t * t)

    a = (min(cosine(tlo), cosine(thi)),
         Fraction(1) if tlo <= 0 <= thi else max(cosine(tlo), cosine(thi)))
    b = (sine(tlo), sine(thi))
    negative_b = (-b[1], -b[0])

    def coordinates(u, v):
        return (u - xh, u - xl), (v - yh, v - yl)

    def projection(u, v, first, second):
        dx, dy = coordinates(u, v)
        normal_a = interval_linear(first, dx, second, dy)
        normal_b = interval_linear((-second[1], -second[0]), dx, first, dy)
        return max(map(abs, normal_a + normal_b))

    if reason == "walls":
        return 2 * min(xh, yh, SIDE - xl, SIDE - yl) < S * (a[0] + minabs(*b))
    if reason == "grid_incircle":
        return any(4 * sum(max(map(abs, interval)) ** 2 for interval in coordinates(u, v)) < S * S
                   for u, v in GRID)
    if reason == "grid_projection":
        return any(2 * projection(u, v, a, b) < S for u, v in GRID)
    if reason == "anchor_overlap":
        na, nb = Fraction(P, R), Fraction(Q, R)
        dot = interval_linear(a, (na, na), b, (nb, nb))
        cross = interval_linear(negative_b, (na, na), a, (nb, nb))
        threshold = S * (1 + minabs(*dot) + minabs(*cross))
        return (2 * projection(AX, AY, a, b) < threshold and
                2 * projection(AX, AY, (na, na), (nb, nb)) < threshold)
    if reason == "charge":
        checked = 0
        for u, v, w in probes:
            if 2 * projection(u, v, a, b) < S:
                checked += w
                if checked >= weight:
                    return True
    return False


def exact_pose(x, y, t, probes):
    a, b, r = T * T - t * t, 2 * T * t, T * T + t * t
    if 2 * min(x, y, SIDE - x, SIDE - y) * r < S * (abs(a) + abs(b)):
        return None
    threshold = S * (r * R + abs(a * P + b * Q) + abs(b * P - a * Q))
    dx, dy = x - AX, y - AY
    separation = max(R * abs(a * dx + b * dy), R * abs(a * dy - b * dx),
                     r * abs(P * dx + Q * dy), r * abs(P * dy - Q * dx))
    if 2 * separation < threshold:
        return None

    def inside(u, v):
        dx, dy = u - x, v - y
        return 2 * max(abs(a * dx + b * dy), abs(a * dy - b * dx)) < S * r

    if any(inside(u, v) for u, v in GRID):
        return None
    charge = sum(w for u, v, w in probes if inside(u, v))
    return {"center_scaled": [x, y, S], "half_angle": [t, T], "charge": charge}


def witness(box, probes, target):
    xl, xh, yl, yh, tl, th = box
    pose = exact_pose((xl + xh) // 2, (yl + yh) // 2, (tl + th) // 2, probes)
    return pose if pose and pose["charge"] < target else None


def split(box):
    axis = max(range(0, 6, 2), key=lambda i: (box[i + 1] - box[i]) * (5_000_000 if i == 4 else 6))
    lo, hi = box[axis:axis + 2]
    if hi - lo < 2:
        return ()
    mid = (lo + hi) // 2
    return (box[:axis] + (lo, mid) + box[axis + 2:], box[:axis] + (mid, hi) + box[axis + 2:])


def run(probes, target, node_limit, audit=False):
    pending = list(reversed(START))
    exhausted = []
    counts = Counter()
    lower = sum(w for _, _, w in probes)
    example = None
    digest = sha256()
    while pending and (not node_limit or counts.total() < node_limit):
        box = pending.pop()
        reason, weight = classify(box, probes, target)
        if reason:
            if audit and not audit_leaf(box, reason, weight, probes):
                raise ValueError(f"Independent interval replay failed on {reason}: {box}")
            counts[reason] += 1
            if reason == "charge":
                lower = min(lower, weight)
            digest.update((f"{box}:{reason}:{weight}\n").encode())
            continue
        example = witness(box, probes, target)
        if example:
            pending.append(box)
            break
        children = split(box)
        if children:
            pending.extend(reversed(children))
            counts["split"] += 1
        else:
            exhausted.append(box)
            counts["precision_exhausted"] += 1
    return {"counts": dict(counts), "minimum_certified_charge": lower, "leaf_sha256": digest.hexdigest(),
            "counterexample": example, "undecided_boxes": exhausted + pending}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--target", type=int, default=TARGET)
    parser.add_argument("--nodes", type=int, default=0, help="Stop after this number of visited nodes, or zero for no limit")
    parser.add_argument("--minimum-witness", type=int, nargs=3, metavar=("SCALED_X", "SCALED_Y", "SCALED_T"))
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    source = args.source.read_bytes()
    rows = json.loads(source)["probes"]
    if len(rows) != 170 or not all(len(row) == 3 and all(type(n) is int for n in row)
                                    and row[2] > 0 for row in rows):
        raise ValueError("Invalid 170-probe input")
    if len({(x, y) for x, y, _ in rows}) != len(rows):
        raise ValueError("Duplicate probe coordinates")
    probes = sorted([(x * MICRO, y * MICRO, w) for x, y, w in rows], key=lambda row: -row[2])
    wanted = json.loads(args.verify.read_bytes()) if args.verify else None
    target, node_limit = (wanted["target"], wanted["node_limit"]) if wanted else (args.target, args.nodes)
    attaining_pose = args.minimum_witness
    if wanted and "minimum_witness" in wanted:
        record = wanted["minimum_witness"]
        attaining_pose = record["center_scaled"][:2] + record["half_angle"][:1]
    if target <= 0 or node_limit < 0:
        raise ValueError("Invalid target charge or node limit")
    start = time.monotonic()
    result = run(probes, target, node_limit, audit=bool(args.verify))
    result["source_sha256"] = sha256(source).hexdigest()
    result["node_limit"] = node_limit
    result["target"] = target
    if attaining_pose:
        pose = exact_pose(*attaining_pose, probes)
        if not pose or result["undecided_boxes"] or result["counterexample"] or pose["charge"] != result["minimum_certified_charge"]:
            raise ValueError("The claimed minimum witness does not attain a certified lower bound")
        result["minimum_witness"] = pose
    if wanted:
        if json.loads(json.dumps(result)) != wanted:
            raise ValueError("Certificate failed deterministic replay")
        if result["undecided_boxes"] or result["counterexample"]:
            raise ValueError("Certificate contains an unresolved case")
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print(result["counts"], "undecided", len(result["undecided_boxes"]),
          "minimum certified", result["minimum_certified_charge"],
          "witness", result.get("minimum_witness") or result["counterexample"],
          f"{time.monotonic() - start:.2f} seconds")


if __name__ == "__main__":
    main()
