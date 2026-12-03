import argparse
from fractions import Fraction
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
HALF = Fraction(1, 2)


def orientation(t):
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def intervals(source):
    return tuple(tuple(map(Fraction, source[name])) for name in ('x', 'y', 't'))


def verify_geometry(data):
    side = Fraction(data['container_side'])
    tilt = Fraction(data['tilt_threshold'])
    box = intervals(data['anchor_box'])
    inner_box = intervals(data['fully_legal_subbox'])
    (xlo, xhi), (ylo, yhi), (tlo, thi) = box
    assert 0 <= tlo < thi < 1 and 1 - 2 * thi - thi * thi > 0

    # For 0 <= u <= v <= thi, c decreases and s increases. The difference
    # of c+s has numerator 2(v-u)(1-u-v-uv) over a positive denominator.
    min_width = sum(orientation(tlo))
    max_wall_offset = sum(orientation(thi)) / 2
    assert min_width > tilt and xhi <= 1
    assert Fraction(data['minimum_width']) == min_width
    assert Fraction(data['maximum_wall_offset']) == max_wall_offset

    anchor_x, anchor_y, anchor_t = map(Fraction, data['original_anchor'])
    assert all(lo <= p <= hi for (lo, hi), p in zip(box, (anchor_x, anchor_y, anchor_t)))
    anchor_offset = sum(orientation(anchor_t)) / 2
    assert anchor_offset <= anchor_x <= side - anchor_offset
    assert anchor_offset <= anchor_y <= side - anchor_offset

    volume = Fraction(1)
    for (box_lo, box_hi), (lo, hi) in zip(box, inner_box):
        assert box_lo <= lo < hi <= box_hi
        volume *= hi - lo
    for lo, hi in inner_box[:2]:
        assert max_wall_offset < lo < hi < side - max_wall_offset
    assert volume == Fraction(data['legal_subbox_volume'])

    core = data['core']
    x, y = map(Fraction, core['center_physical'])
    t = Fraction(core['half_angle'])
    radius = Fraction(core['radius'])
    assert 0 <= t <= 1 and 0 < radius < HALF
    assert radius == HALF - Fraction(core['inset_physical'])
    dx = max(abs(xlo - x), abs(xhi - x))
    dy = max(abs(ylo - y), abs(yhi - y))
    dt = max(abs(tlo - t), abs(thi - t))
    max_cos = orientation(tlo)[0]
    max_sin = orientation(thi)[1]
    translation = max(max_cos * dx + max_sin * dy, max_sin * dx + max_cos * dy)

    # The relative-frame half angle is u=(tau-t)/(1+tau*t). Thus
    # |dot|+|cross| <= 1+2|u|, uniformly for tau in the interval.
    rotation = 1 + 2 * dt / (1 + tlo * t)
    projection = radius * rotation + translation
    margin = HALF - projection
    assert projection == Fraction(data['parent_projection_upper_bound'])
    assert margin == Fraction(data['strict_projection_margin']) and margin > 0
    return side, volume, margin


def verify_charge(data, side, module):
    shared_tools = runpy.run_path(str(HERE.parent / 'verify_anchor_charges.py'))
    platform = data['platform']
    points, point_weights, rules, scale = shared_tools['load_platform'](platform, module)
    assert len(rules) == platform['rule_count']
    for weight, winners in rules:
        assert weight > 0 and winners and all(winners)
        winning_sets = tuple(map(set, winners))
        assert all(a & b for a in winning_sets for b in winning_sets)
    budget = sum(point_weights) + sum(weight for weight, _ in rules)
    assert budget == platform['budget']
    threshold = budget - 16 * platform['comparison_per_square']
    assert threshold == platform['one_anchor_threshold']
    direct, blocked = shared_tools['charges'](points, point_weights, rules, scale,
                                              data['core'], side, Fraction(1))
    assert direct == data['direct_charge'] and blocked == data['blocked_charge']
    surplus = blocked - threshold
    assert surplus == data['blocked_charge_surplus'] and surplus > 0
    return blocked, threshold, surplus


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--module', type=Path, required=True)
    args = parser.parse_args()
    data = json.loads((HERE / 'continuous_anchor_certificate.json').read_text(encoding='utf-8'))
    side, volume, margin = verify_geometry(data)
    blocked, threshold, surplus = verify_charge(data, side, args.module)
    print(f'Strict projection margin: {margin} ({float(margin):.9f})')
    print(f'Fully legal subbox volume: {volume} ({float(volume):.9f})')
    print(f'Blocked charge: {blocked}; comparison threshold: {threshold}; surplus: {surplus}')


if __name__ == '__main__':
    main()
