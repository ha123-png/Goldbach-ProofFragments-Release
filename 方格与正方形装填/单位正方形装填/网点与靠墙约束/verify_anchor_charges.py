import argparse
import ast
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def image(point, side, swap, flip_x, flip_y):
    x, y = point[::-1] if swap else point
    return side - x if flip_x else x, side - y if flip_y else y


def load_platform(section, filename):
    raw = filename.read_bytes()
    assert sha256(raw).hexdigest() == section['source_sha256']
    source = raw.decode('utf-8')
    start = source.index('noncomputable def batch0 : List IntFee')
    stop = source.index('noncomputable def resourceBatches', start)
    source = source[start:stop]
    rows = re.findall(r'⟨(\d+), (\[\[.*?\]\])⟩', source)
    assert len(rows) == section['orbit_count']
    side = 4_661_000
    inverse = {}
    rules = []
    for weight, encoded_groups in rows:
        groups = ast.literal_eval(encoded_groups)
        for transform in product((False, True), repeat=3):
            members = []
            for group in groups:
                ids = []
                for point in group:
                    moved = image(point, side, *transform)
                    ids.append(inverse.setdefault(moved, len(inverse)))
                members.append(ids)
            rules.append((int(weight), members))
    return list(inverse), [0] * len(inverse), rules, 1_000_000


def load_r071(section, filename):
    raw = filename.read_bytes()
    assert sha256(raw).hexdigest() == section['source_sha256']
    source = json.loads(raw)
    scale = source['coordinate_denominator']
    side = int(Fraction(source['L']) * scale)
    points, weights, rules = [], [], []
    for x, y, weight in source['point_orbits']:
        orbit = sorted({image((x, y), side, *t) for t in product((False, True), repeat=3)})
        points.extend(orbit)
        weights.extend([weight] * len(orbit))
    assert len(points) == len(set(points)) == section['point_count']
    for rule in source['threshold_orbits']:
        size = len(rule['sets'][0])
        coeffs = rule.get('coefficients', [1] * size)
        threshold = rule['threshold']
        masks = rule.get('winning_masks', [])
        if masks:
            assert all(first & second for first in masks for second in masks)
            winners = [[i for i in range(size) if mask >> i & 1] for mask in masks]
        else:
            assert sum(coeffs) // threshold == 1
            winners = []
            for mask in range(1 << size):
                members = [i for i in range(size) if mask >> i & 1]
                weight = sum(coeffs[i] for i in members)
                if weight >= threshold and all(weight - coeffs[i] < threshold for i in members):
                    winners.append(members)
        for sites in rule['sets']:
            rules.append((rule['weight'], [[sites[i] for i in group] for group in winners]))
    assert sum(weights) + sum(weight for weight, _ in rules) == source['budget_units']
    return points, weights, rules, scale


def charges(points, point_weights, rules, scale, sample, side, parent_side):
    x, y = map(Fraction, sample['center_physical'])
    t = Fraction(sample['half_angle'])
    a = (1 - t * t) / (1 + t * t)
    b = 2 * t / (1 + t * t)
    support = parent_side * (a + b) / 2
    assert a * a + b * b == 1 and a + b > Fraction(109, 100)
    assert support <= x <= side - support and support <= y <= side - support
    assert min(x, side - x, y, side - y) <= parent_side
    radius = parent_side / 2 - Fraction(sample['inset_physical'])
    assert radius > 0
    projected = []
    for px, py in points:
        dx, dy = Fraction(px, scale) - x, Fraction(py, scale) - y
        projected.append((a * dx + b * dy, -b * dx + a * dy))
    inside = {i for i, p in enumerate(projected) if max(map(abs, p)) < radius}

    def crosses(i, j):
        lo, hi = Fraction(0), Fraction(1)
        for start, end in zip(projected[i], projected[j]):
            if start == end:
                if abs(start) >= radius:
                    return False
                continue
            left, right = sorted(((-radius - start) / (end - start), (radius - start) / (end - start)))
            lo, hi = max(lo, left), min(hi, right)
            if lo >= hi:
                return False
        return True

    def center_in_triangle(i, j, k):
        p, q, r = projected[i], projected[j], projected[k]
        signs = [u[0] * v[1] - u[1] * v[0] for u, v in ((p, q), (q, r), (r, p))]
        return min(signs) > 0 or max(signs) < 0

    def hits(group):
        # If the open square meets a hull without meeting its edges, it lies
        # inside the hull. Caratheodory then reduces its center to a triangle.
        return (any(i in inside for i in group)
                or any(crosses(*edge) for edge in combinations(group, 2))
                or any(center_in_triangle(*tri) for tri in combinations(group, 3)))

    core_charge = blocked = sum(point_weights[i] for i in inside)
    for weight, winners in rules:
        if any(all(i in inside for i in group) for group in winners):
            core_charge += weight
        if all(hits(group) for group in winners):
            blocked += weight
    return core_charge, blocked


def verify(name, section, certificate):
    points, weights, rules, scale = (load_platform(section, certificate) if name == 'platform'
                                     else load_r071(section, certificate))
    budget = sum(weights) + sum(weight for weight, _ in rules)
    assert len(rules) == section['rule_count'] and budget == section['budget']
    threshold = budget - 16 * section['comparison_per_square']
    assert threshold == section['one_anchor_threshold']
    side = Fraction(section['container_side'])
    size = Fraction(section['parent_side'])
    for sample in section['samples']:
        actual = charges(points, weights, rules, scale, sample, side, size)
        assert actual == (sample['core_charge'], sample['blocked_charge']), (sample['id'], actual)
        print(f'{name} {sample["id"]}: core={actual[0]}, blocked={actual[1]}, surplus={actual[1] - threshold}')


def main():
    parser = argparse.ArgumentParser(description='Recheck square-packing anchor charges in memory.')
    parser.add_argument('--module', type=Path, required=True)
    parser.add_argument('--r071-file', type=Path)
    args = parser.parse_args()
    cases = json.loads((HERE / 'anchor_charge_cases.json').read_text(encoding='utf-8'))
    verify('platform', cases['platform'], args.module)
    if args.r071_file:
        verify('r071', cases['r071'], args.r071_file)


if __name__ == '__main__':
    main()
