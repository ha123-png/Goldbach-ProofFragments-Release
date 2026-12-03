"""Test the published 4.661 inner-core charge rules on rational unit squares."""

import argparse
import ast
import hashlib
import json
import re
from pathlib import Path


HERE = Path(__file__).resolve().parent
UNIT = 1_000_000
SIDE = 4_661_000
CERTIFICATE = HERE / "靠墙探针权重-有理核对.json"


def read_orbits(module):
    source = module.read_text(encoding="utf-8")
    batches = source.split("noncomputable def batch0 ", 1)[1].split("noncomputable def resourceBatches", 1)[0]
    entries = re.findall(r"⟨([0-9]+), (\[\[.*?\]\])⟩", batches)
    points, group_starts, rule_starts, weights = [], [], [], []
    for weight, text in entries:
        weights.append(int(weight))
        base = ast.literal_eval(text)
        for swap in (False, True):
            for flip_x in (False, True):
                for flip_y in (False, True):
                    rule_starts.append(len(group_starts))
                    for group in base:
                        group_starts.append(len(points))
                        for first, second in group:
                            x, y = (second, first) if swap else (first, second)
                            points.append((SIDE - x if flip_x else x, SIDE - y if flip_y else y))
    assert len(weights) == 381 and 8 * sum(weights) == 16_940_160
    return points, group_starts, rule_starts, weights


def coverage(square, points, group_starts, rule_starts):
    import numpy as np

    x, y, a, b, den = square
    assert a*a + b*b == den*den
    assert UNIT*(abs(a)+abs(b)) <= 2*den*min(x, y, SIDE-x, SIDE-y)
    dx, dy = points[:, 0] - x, points[:, 1] - y
    hits = (2*abs(a*dx+b*dy) < UNIT*den) & (2*abs(-b*dx+a*dy) < UNIT*den)
    hit_groups = np.logical_and.reduceat(hits, group_starts)
    hit_rules = np.logical_or.reduceat(hit_groups, rule_starts)
    return hit_rules.reshape(-1, 8).sum(axis=1).astype(np.int8)


def rational_squares():
    # Include the witnessed shortfall and sample the whole domain after reflection.
    yield (703967, 2223967, 8704, 7200, 11296)
    for angle in range(0, 42, 2):
        a, b, den = 10000-angle*angle, 200*angle, 10000+angle*angle
        bound = (UNIT*(a+b) + 2*den - 1) // (2*den)
        for x in range(bound, SIDE//2 + 1, 45000):
            for y in range(bound, SIDE//2 + 1, 45000):
                yield (x, y, a, b, den)


def near_wall(square):
    x, y, a, b, den = square
    return min(x, y, SIDE-x, SIDE-y) <= UNIT and 100*(abs(a)+abs(b)) > 109*den


def verify(module):
    # Re-evaluate the saved witnesses with Python integers, independently of the LP and NumPy.
    record = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    assert hashlib.sha256(module.read_bytes()).hexdigest() == record["source_sha256"]
    points, groups, rules, weights = read_orbits(module)
    groups = groups + [len(points)]
    rules = rules + [len(groups)-1]
    sums = [0] * len(weights)
    wall_mass = total_mass = 0
    wall_tile_charge = None
    assert len(weights) == record["rules"] and 8 * sum(weights) == record["published_budget"]
    for entry in record["dual_support"]:
        x, y, a, b, den = entry["square"]
        mass = entry["numerator"]
        assert mass > 0 and den > 0 and a*a+b*b == den*den
        assert UNIT*(abs(a)+abs(b)) <= 2*den*min(x, y, SIDE-x, SIDE-y)
        hits = [2*abs(a*(px-x)+b*(py-y)) < UNIT*den and
                2*abs(-b*(px-x)+a*(py-y)) < UNIT*den for px, py in points]
        won = [all(hits[lo:hi]) for lo, hi in zip(groups, groups[1:])]
        won_rules = [any(won[lo:hi]) for lo, hi in zip(rules, rules[1:])]
        for i, is_won in enumerate(won_rules):
            if is_won:
                sums[i//8] += mass
        if entry["square"] == record["wall_tile"]:
            assert near_wall(entry["square"])
            wall_tile_charge = sum(weights[i//8] for i, is_won in enumerate(won_rules) if is_won)
        total_mass += mass
        if near_wall(entry["square"]):
            wall_mass += mass
    scale = record["dual_mass_denominator"]
    assert max(sums) <= 8*scale
    assert total_mass == record["dual_mass_numerator"] and total_mass > 17*scale
    assert wall_mass >= scale
    assert wall_tile_charge == record["published_charge"] < record["published_required_charge"]
    print(f"{len(record['dual_support'])} exact witnesses, mass {total_mass}/{scale}, "
          f"wall mass {wall_mass}/{scale}, maximum orbit load {max(sums)}/{scale}, "
          f"wall-tile charge {wall_tile_charge}")


def build(module, output):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix

    points, group_starts, rule_starts, published = read_orbits(module)
    points = np.array(points, dtype=np.int64)
    published = np.array(published)
    squares = list(rational_squares())
    counts = np.array([coverage(z, points, group_starts, rule_starts) for z in squares])
    budget = np.full(len(published), 8)
    fit = linprog(budget, A_ub=-csr_matrix(counts), b_ub=-np.ones(len(squares)),
                  bounds=(0, None), method="highs")
    if not fit.success:
        raise RuntimeError(fit.message)
    scale = 1_000_000_000
    mass = np.floor(np.maximum(0, -fit.ineqlin.marginals)*scale).astype(np.int64)
    # Raise the denominator if floating-point solver tolerances were material.
    numerators = counts.T @ mass
    scale = max(scale, (int(numerators.max())+7)//8)
    assert np.all(numerators <= 8*scale)
    result = {
        "source": module.name, "source_sha256": hashlib.sha256(module.read_bytes()).hexdigest(),
        "rules": len(published), "samples": len(squares), "coordinate_denominator": UNIT,
        "wall_tile": squares[0], "published_charge": int(counts[0] @ published),
        "published_required_charge": 996481, "published_budget": int(8*published.sum()),
        "optimal_sample_budget_float": fit.fun, "dual_mass_numerator": int(mass.sum()),
        "dual_mass_denominator": scale, "exceeds_17_exactly": bool(mass.sum() > 17*scale),
        "dual_support": [{"square": z, "numerator": int(w)}
                         for z, w in zip(squares, mass) if w],
    }
    output.write_text(json.dumps(result, ensure_ascii=False, indent=1), encoding="utf-8")
    print({k: v for k, v in result.items() if k != "dual_support"})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", type=Path, required=True)
    parser.add_argument("--build", type=Path)
    args = parser.parse_args()
    if args.build:
        build(args.module, args.build)
    else:
        verify(args.module)
