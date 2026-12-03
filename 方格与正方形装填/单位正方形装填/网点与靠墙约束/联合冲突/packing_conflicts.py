"""Analyze and replay exact separating-axis certificates for the two saved pose pools."""

import argparse
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import random
import time


SCALE = 1_000_000
SIDE = 4_661_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_pose(pose):
    x, y, p, q, r = pose
    require(r > 0 and p * p + q * q == r * r, f"Invalid direction: {pose}")
    reach = SCALE * (abs(p) + abs(q))
    require(reach <= 2 * r * min(x, y, SIDE - x, SIDE - y), f"Outside walls: {pose}")


def verify_anchor(pose):
    x, _, p, q, r = pose
    require(x <= SCALE and 100 * (abs(p) + abs(q)) > 109 * r, f"Invalid anchor: {pose}")


def separate(first, second):
    x, y, p, q, r = first
    u, v, a, b, c = second
    dx, dy = x - u, y - v
    projections = (
        c * (p * dx + q * dy), c * (p * dy - q * dx),
        r * (a * dx + b * dy), r * (a * dy - b * dx),
    )
    threshold = SCALE * (r * c + abs(p * a + q * b) + abs(p * b - q * a))
    return 2 * max(map(abs, projections)) >= threshold


def scaled_corners(pose):
    x, y, p, q, r = pose
    corners = [
        (2 * r * x + SCALE * (i * p - j * q), 2 * r * y + SCALE * (i * q + j * p))
        for i, j in product((-1, 1), repeat=2)
    ]
    return corners, r


def separate_by_corners(first, second, first_corners, second_corners):
    _, _, p, q, _ = first
    _, _, a, b, _ = second
    first_points, r = first_corners
    second_points, c = second_corners
    for s, t in ((p, q), (-q, p), (a, b), (-b, a)):
        px = [c * (s * x + t * y) for x, y in first_points]
        py = [r * (s * x + t * y) for x, y in second_points]
        if max(px) <= min(py) or max(py) <= min(px):
            return True
    return False


def avoids_other_incircle(square, circle):
    x, y, p, q, r = square
    u, v, _, _, _ = circle
    dx, dy = u - x, v - y
    half_side = r * SCALE
    beyond_first = max(0, 2 * abs(p * dx + q * dy) - half_side)
    beyond_second = max(0, 2 * abs(p * dy - q * dx) - half_side)
    return beyond_first ** 2 + beyond_second ** 2 > half_side ** 2


def read_inputs(source):
    wall_path = source / "wall_rule_obstruction.json"
    circle_path = source / "incircle_obstruction.json"
    wall_bytes, circle_bytes = wall_path.read_bytes(), circle_path.read_bytes()
    wall = json.loads(wall_bytes)
    anchor = tuple(wall["anchor"])
    poses = [tuple(row[:5]) for row in wall["rows"]]
    circle_poses = [tuple(pose) for pose in json.loads(circle_bytes)]
    require(len(poses) == len(set(poses)) == 374, "Expected 374 distinct listed poses")
    require(len(circle_poses) == len(set(circle_poses)) == 17, "Expected 17 distinct incircle poses")
    for pose in [anchor, *poses, *circle_poses]:
        verify_pose(pose)
    verify_anchor(anchor)
    require(all(separate(anchor, pose) for pose in poses), "Candidate overlaps the fixed anchor")
    require(all(separate_by_corners(anchor, pose, scaled_corners(anchor), scaled_corners(pose))
                for pose in poses), "Corner replay found a candidate overlapping the anchor")
    verify_anchor(circle_poses[0])
    require(all(avoids_other_incircle(square, circle)
                for square, circle in product(circle_poses, repeat=2) if square != circle),
            "An ordered pair fails the incircle condition")
    hashes = {wall_path.name: sha256(wall_bytes).hexdigest(), circle_path.name: sha256(circle_bytes).hexdigest()}
    return anchor, poses, circle_poses, hashes


def construct_graph(poses):
    adjacency = [0] * len(poses)
    conflicts = []
    corners = [scaled_corners(pose) for pose in poses]
    for first, second in combinations(range(len(poses)), 2):
        disjoint = separate(poses[first], poses[second])
        require(disjoint == separate_by_corners(poses[first], poses[second], corners[first], corners[second]),
                f"Projection disagreement at poses {first}, {second}")
        if disjoint:
            adjacency[first] |= 1 << second
            adjacency[second] |= 1 << first
        else:
            conflicts.append([first, second])
    return adjacency, conflicts


def unpack(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def greedy_packing(adjacency, seed=0, runs=1200):
    rng = random.Random(seed)
    all_vertices = (1 << len(adjacency)) - 1
    best = []
    for _ in range(runs):
        candidates = all_vertices
        packing = []
        while candidates:
            bias = rng.randint(1, max(2, candidates.bit_count() // 3))
            vertex = max(unpack(candidates), key=lambda v: (adjacency[v] & candidates).bit_count() + rng.randrange(bias))
            packing.append(vertex)
            candidates &= adjacency[vertex]
        if len(packing) > len(best):
            best = packing
    return sorted(best)


def conflict_cover(adjacency):
    size = len(adjacency)
    classes = []
    labels = [0] * size
    unresolved = set(range(size))
    while unresolved:
        vertex = max(unresolved, key=lambda v: (labels[v].bit_count(), adjacency[v].bit_count(), -v))
        colors = len(classes)
        available = ((1 << (colors + 1)) - 1) ^ labels[vertex]
        bit = available & -available
        color = bit.bit_length() - 1
        if color == colors:
            classes.append([])
        classes[color].append(vertex)
        unresolved.remove(vertex)
        for neighbor in unpack(adjacency[vertex]):
            labels[neighbor] |= bit
    return [sorted(group) for group in classes]


def color_bound(adjacency, candidates):
    ordered = []
    bounds = []
    color = 0
    while candidates:
        color += 1
        independent = candidates
        while independent:
            bit = independent & -independent
            vertex = bit.bit_length() - 1
            independent &= ~(bit | adjacency[vertex])
            candidates ^= bit
            ordered.append(vertex)
            bounds.append(color)
    return ordered, bounds


def search_packing(adjacency, goal, limit):
    """Return a witness, exhaustion data, or a timed-out search frontier count."""
    order = sorted(range(len(adjacency)), key=lambda v: (-adjacency[v].bit_count(), v))
    inverse = {vertex: i for i, vertex in enumerate(order)}
    ordered_graph = [sum(1 << inverse[u] for u in unpack(adjacency[v])) for v in order]
    nodes = 0
    deadline = time.monotonic() + limit
    found = []

    def visit(path, candidates):
        nonlocal nodes, found
        nodes += 1
        if nodes % 1024 == 0 and time.monotonic() >= deadline:
            raise TimeoutError
        if len(path) + candidates.bit_count() < goal:
            return False
        if len(path) == goal:
            found = sorted(order[v] for v in path)
            return True
        vertices, colors = color_bound(ordered_graph, candidates)
        for v, bound in zip(reversed(vertices), reversed(colors)):
            if len(path) + bound < goal:
                return False
            if visit([*path, v], candidates & ordered_graph[v]):
                return True
            candidates ^= 1 << v
        return False

    timed_out = False
    try:
        visit([], (1 << len(adjacency)) - 1)
    except TimeoutError:
        timed_out = True
    return found, nodes, timed_out


def verify_certificate(certificate, adjacency, conflicts, circle_conflicts, hashes, replay_seconds):
    require(certificate["input_sha256"] == hashes, "Input content does not match certificate")
    require(certificate["conflict_pairs"] == conflicts, "Conflict graph does not match certificate")
    require(certificate["incircle_conflicts"] == circle_conflicts, "Incircle graph does not match certificate")
    require(len(circle_conflicts) == 24, "Expected 24 conflicts among the 17 incircle poses")
    packing = certificate["compatible_indices"]
    require(packing == sorted(set(packing)) and all(0 <= v < len(adjacency) for v in packing), "Invalid witness")
    require(all(adjacency[u] & (1 << v) for u, v in combinations(packing, 2)), "Witness contains a conflict")
    cover = certificate["conflict_cliques"]
    require(sorted(v for group in cover for v in group) == list(range(len(adjacency))), "Invalid partition")
    require(all(not (adjacency[u] & (1 << v)) for group in cover for u, v in combinations(group, 2)),
            "A partition class contains compatible poses")
    upper = len(cover)
    if "exhausted_target" in certificate:
        goal = certificate["exhausted_target"]
        witness, nodes, timed_out = search_packing(adjacency, goal, replay_seconds)
        require(not timed_out and not witness and nodes == certificate["search_nodes"], "Exhaustion failed to replay")
        upper = min(upper, goal - 1)
    return len(packing), upper


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=30)
    parser.add_argument("--target", type=int, default=13)
    args = parser.parse_args()
    _, poses, circle_poses, hashes = read_inputs(args.source)
    adjacency, conflicts = construct_graph(poses)
    _, circle_conflicts = construct_graph(circle_poses)
    if args.verify:
        certificate = json.loads(args.verify.read_bytes())
        lower, upper = verify_certificate(certificate, adjacency, conflicts, circle_conflicts, hashes, args.seconds)
        print(f"Verified {len(poses)} poses, {len(conflicts)} conflicts, and {lower} <= optimum <= {upper}")
        return
    packing = greedy_packing(adjacency)
    cover = conflict_cover(adjacency)
    print(f"{len(poses)} poses, {len(conflicts)} conflicts, greedy packing {len(packing)}, cover {len(cover)}", flush=True)
    certificate = {"input_sha256": hashes, "compatible_indices": packing, "conflict_cliques": cover,
                   "conflict_pairs": conflicts, "incircle_conflicts": circle_conflicts}
    if len(packing) < args.target <= len(cover):
        witness, nodes, timed_out = search_packing(adjacency, args.target, args.seconds)
        print(f"Search target {args.target}, nodes {nodes}, witness {len(witness)}, timeout {timed_out}", flush=True)
        if witness:
            certificate["compatible_indices"] = witness
        elif not timed_out:
            certificate["exhausted_target"] = args.target
            certificate["search_nodes"] = nodes
    if args.output:
        lower, upper = verify_certificate(certificate, adjacency, conflicts, circle_conflicts, hashes, args.seconds)
        args.output.write_text(json.dumps(certificate, separators=(",", ":")) + "\n", encoding="utf-8")
        print(f"Wrote certificate for {lower} <= optimum <= {upper}", flush=True)


if __name__ == "__main__":
    main()
