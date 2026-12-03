"""Replay one legal companion pose missed by both proposed coverage tests."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from verify_weighted_probes import UNIT, fits_and_avoids_anchor, load_poses, tally


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--poses", type=Path, required=True)
    anchor, _ = load_poses(parser.parse_args().poses)
    table = json.loads(Path(__file__).with_name("weighted_probes.json").read_text(encoding="utf-8"))
    pose = [3_050_000, 3_220_000, 20, 21, 29]
    x, y, a, b, r = pose
    grid = [Fraction(2997 + 2663*i, 3000) for i in range(4)]
    side = Fraction(4661, 1000)
    clearance = Fraction(23, 100)
    intervals = list(zip(
        [Fraction(9, 16)] + [q + clearance for q in grid],
        [q - clearance for q in grid] + [side - Fraction(9, 16)],
    ))
    assert all(left < right for left, right in intervals)
    assert [(side-right, side-left) for left, right in reversed(intervals)] == intervals
    length = sum(right-left for left, right in intervals)
    assert length**2 == Fraction(44944, 15625)
    # Reflection in each coordinate and exchange of the two axes reduce the
    # 25 location boxes to six classes when the wall hypothesis is symmetric.
    classes = {tuple(sorted((min(i, 4-i), min(j, 4-j)))) for i in range(5) for j in range(5)}
    assert len(classes) == 6
    assert intervals[3][0] < Fraction(x, UNIT) < intervals[3][1]
    assert intervals[3][0] < Fraction(y, UNIT) < intervals[3][1]
    distances = []
    for u in grid:
        for v in grid:
            dx, dy = u - Fraction(x, UNIT), v - Fraction(y, UNIT)
            distances.append(max(abs(a*dx + b*dy), abs(a*dy - b*dx)) / r)
    minimum_distance = min(distances)
    weight = tally(pose, table["probes"], robust=False)
    assert fits_and_avoids_anchor(pose, anchor)
    assert minimum_distance == Fraction(14629, 29000) > Fraction(1, 2)
    assert weight == 426631 < table["minimum_guaranteed_charge"]
    budget_after_fifteen = table["weight_budget"] - 15 * table["minimum_guaranteed_charge"]
    assert budget_after_fifteen == 223999 < weight
    # A second legal tile shows why a uniform positive lower bound on charge
    # would require an extra geometric hypothesis, such as avoiding the grid.
    empty_pose = [4_020_000, 560_000, 2491, -300, 2509]
    assert fits_and_avoids_anchor(empty_pose, anchor)
    assert tally(empty_pose, table["probes"], robust=False) == 0
    ex, ey, ea, eb, er = empty_pose
    edx, edy = grid[3] - Fraction(ex, UNIT), grid[0] - Fraction(ey, UNIT)
    assert max(abs(ea*edx + eb*edy), abs(ea*edy - eb*edx)) < Fraction(er, 2)
    print("Anchor-compatible pose (3.05, 3.22, 20/29, 21/29).")
    print(f"All 16 grid points are outside; minimum local-axis maximum = {minimum_distance}.")
    print(f"Weight from the 170 probes = {weight}.")
    print(f"Weight left after 15 covered companions = {budget_after_fifteen}.")
    print("The different legal tile at (4.02, 0.56) has weight zero and hits a grid point.")
    print(f"25 possible center boxes from the Lean axis separation, area = {length**2}.")
    print(f"Six classes under container symmetry: {sorted(classes)}.")


if __name__ == "__main__":
    main()
