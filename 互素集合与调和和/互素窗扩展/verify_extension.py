"""Independently verify the short-window upper bounds and write CRT witnesses."""

import argparse
import hashlib
import json
from collections import Counter
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path


def primes_through(limit):
    return [
        p for p in range(2, limit + 1)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]


def verify_upper(width, target):
    """Return number of visited nodes, or reject any surviving full residue tuple."""
    primes = primes_through(target // 2)
    classes = {
        p: [set(range(r, width, p)) for r in range(p)]
        for p in primes
    }
    nodes = 0

    def walk(level, union):
        nonlocal nodes
        nodes += 1
        if width - len(union) + level < target:
            return
        if level == len(primes):
            raise ValueError(f"upper certificate failed for target {target}, width {width}")
        for residue_class in classes[primes[level]]:
            walk(level + 1, union | residue_class)

    walk(0, set())
    return nodes


def make_witness(width, target, offsets):
    offsets = sorted(offsets)
    if len(offsets) != target or len(set(offsets)) != target:
        raise ValueError(f"expected {target} distinct offsets")
    if offsets[0] != 0 or offsets[-1] != width - 1:
        raise ValueError(f"witness does not have full width {width}")

    start, modulus = 0, 1
    for p in primes_through(width - 1):
        counts = Counter(i % p for i in offsets)
        r = next(r for r in range(p) if counts[r] <= 1)
        start += modulus * ((-r - start) * pow(modulus, -1, p) % p)
        modulus *= p
    start = start or modulus
    pairs = verify_witness(start, width, target, offsets)
    return {
        "target": target,
        "width": width,
        "diameter": width - 1,
        "start": str(start),
        "end": str(start + width - 1),
        "offsets": offsets,
        "gcd_pairs_verified": pairs,
    }


def verify_witness(start, width, target, offsets):
    if not 0 < start or not 0 < width:
        raise ValueError("window must have positive start and width")
    if len(offsets) != target or len(set(offsets)) != target:
        raise ValueError("invalid witness cardinality")
    if any(not 0 <= i < width for i in offsets):
        raise ValueError("offset outside window")
    count = 0
    for i, j in combinations(offsets, 2):
        if gcd(start + i, start + j) != 1:
            raise ValueError(f"noncoprime offsets {i} and {j}")
        count += 1
    return count


def build_receipt(log_path):
    results = {}
    for line in log_path.read_text(encoding="utf-8-sig").splitlines():
        status, target, width, _, leaves, *offsets = line.split()
        target, width, leaves = int(target), int(width), int(leaves)
        if status == "YES":
            results[target] = make_witness(width, target, list(map(int, offsets)))
        elif status != "NO" or offsets or leaves:
            raise ValueError(f"unexpected line: {line}")
    if set(results) != set(range(47, 51)):
        raise ValueError("expected witnesses for 47 through 50")
    for result in results.values():
        width = result["width"] - 1
        result["upper_bound_width"] = width
        result["independent_upper_nodes"] = verify_upper(width, result["target"])
    return {
        "search_log_sha256": hashlib.sha256(log_path.read_bytes()).hexdigest(),
        "results": list(results.values()),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--build", type=Path, metavar="SEARCH_LOG")
    action.add_argument("--replay", type=Path, metavar="RECEIPT_JSON")
    args = parser.parse_args()
    if args.build:
        print(json.dumps(build_receipt(args.build), indent=2))
        return
    receipt = json.loads(args.replay.read_text(encoding="utf-8-sig"))
    results = receipt["results"]
    if [row["target"] for row in results] != list(range(47, 51)):
        raise ValueError("expected four consecutive targets, 47 through 50")
    for row in results:
        width, target = row["width"], row["target"]
        if row["diameter"] != width - 1 or row["upper_bound_width"] != width - 1:
            raise ValueError("inconsistent diameter or upper-bound width")
        start = int(row["start"])
        if int(row["end"]) != start + width - 1:
            raise ValueError("inconsistent window end")
        pairs = verify_witness(start, width, target, row["offsets"])
        nodes = verify_upper(width - 1, target)
        if (pairs, nodes) != (row["gcd_pairs_verified"], row["independent_upper_nodes"]):
            raise ValueError("independent replay count mismatch")
        print(f"k={target} width={width} D(k)={width - 1} gcd_pairs={pairs} upper_nodes={nodes}")


if __name__ == "__main__":
    main()
