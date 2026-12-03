"""Test reweighting the public 4.661 inner-region certificate at a fixed wall square."""

import argparse
import ast
import hashlib
import itertools
import json
import re
from pathlib import Path

import numpy as np


UNIT = 1_000_000
SIDE = 4_661_000
FEE_SHA256 = "fc7780bebd059c8fae04c11744c7ae669e3feff749157324014fe566a69f9ea8"
ORBIT_SHA256 = "7591f08996c0e615d2de078f604295adaf771119db5a44a2d4d088ef340353ad"
ANCHOR = (700_000, 2_200_000, 4, 3, 5)


def read_rules(source):
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != FEE_SHA256:
        raise ValueError("unexpected upstream fee table")
    blocks = re.findall(r"def batch\d+ : List IntFee := \[(.*?)⟩\]", raw.decode(), re.S)
    weights, groups, rule_starts, group_starts, point_ids = [], [], [], [], {}
    for block in blocks:
        for weight, nested in re.findall(r"⟨(\d+), (\[.*?\])⟩", block + "⟩"):
            rule = ast.literal_eval(nested)
            group_sets = [set(g) for g in rule]
            assert all(a & b for a, b in itertools.product(group_sets, repeat=2))
            for swap, flip_x, flip_y in itertools.product((False, True), repeat=3):
                rule_starts.append(len(group_starts))
                weights.append(int(weight))
                for group in rule:
                    group_starts.append(len(groups))
                    for x, y in group:
                        if swap:
                            x, y = y, x
                        pt = (SIDE - x if flip_x else x, SIDE - y if flip_y else y)
                        groups.append(point_ids.setdefault(pt, len(point_ids)))
    assert len(weights) == 3048 and sum(weights) == 16_940_160
    return (np.array(list(point_ids)), np.array(groups), np.array(group_starts),
            np.array(rule_starts), np.array(weights))


def fits(pose):
    x, y, p, q, r = pose
    return (r > 0 and p*p + q*q == r*r
            and UNIT * (abs(p) + abs(q)) <= 2*r*min(x, y, SIDE-x, SIDE-y))


def separated(first, second):
    x, y, p, q, r = first
    u, v, a, b, c = second
    dx, dy = x-u, y-v
    projections = (c*(p*dx + q*dy), c*(p*dy - q*dx),
                   r*(a*dx + b*dy), r*(a*dy - b*dx))
    limit = UNIT*(r*c + abs(p*a + q*b) + abs(p*b - q*a))
    return 2*max(map(abs, projections)) >= limit


def winners(poses, rules):
    points, ids, group_starts, rule_starts, _ = rules
    chunks = []
    for start in range(0, len(poses), 48):
        x, y, p, q, r = np.asarray(poses[start:start+48], dtype=np.int64).T[:, :, None]
        dx, dy = points[:, 0]-x, points[:, 1]-y
        inside = np.maximum(abs(p*dx+q*dy), abs(p*dy-q*dx))*2 < r*UNIT
        hit_groups = np.logical_and.reduceat(inside[:, ids], group_starts, axis=1)
        chunks.append(np.logical_or.reduceat(hit_groups, rule_starts, axis=1))
    return np.vstack(chunks)


def sample(grid_step, source):
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != ORBIT_SHA256:
        raise ValueError("unexpected upstream orbit table")
    text = raw.decode("utf-8")
    block = text.split("def orbits70", 1)[1].split("def expandOrbit", 1)[0]
    rows = re.findall(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩", block)
    assert len(rows) == 70
    poses = set()
    for row in rows:
        x, y, p, q, r, _ = map(int, row)
        for swap, sx, sy in itertools.product((False, True), (1,-1), (1,-1)):
            u, v, a, b = (y,x,q,p) if swap else (x,y,p,q)
            poses.add((u*1000 if sx==1 else SIDE-u*1000, v*1000 if sy==1 else SIDE-v*1000,
                       sx*a, sy*b, r))
    angles = [(1,0,1), (24,7,25), (4,3,5), (21,20,29), (99,20,101)]
    for p, q, r in angles:
        edge = ((p+q)*UNIT + 2*r-1)//(2*r)
        lo = list(range(edge, SIDE//2+1, grid_step))
        coords = sorted(set(lo + [SIDE-u for u in lo] + [SIDE//2]))
        for x, y, sign in itertools.product(coords, coords, (1,-1)):
            poses.add((x,y,p,sign*q,r))
    return sorted(s for s in poses if fits(s) and separated(s,ANCHOR))


def verify(rows, rules):
    poses = [tuple(x[:5]) for x in rows]
    masses = np.array([x[5] for x in rows], dtype=np.int64)
    assert fits(ANCHOR) and ANCHOR[0] <= UNIT and 100*(abs(ANCHOR[2])+abs(ANCHOR[3])) > 109*ANCHOR[4]
    assert len(set(poses)) == len(poses) and all(fits(p) and separated(p,ANCHOR) for p in poses)
    assert all(masses > 0) and sum(map(int,masses)) < 2**62
    table = winners(poses,rules)
    denom = int((masses @ table).max())
    num = sum(map(int,masses))
    return num, denom


def search(grid_step, outfile, fee_source, orbit_source):
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix

    rules = read_rules(fee_source)
    anchor_score = int(winners([ANCHOR],rules)[0] @ rules[-1])
    print(f"anchor score = {anchor_score}", flush=True)
    poses = sample(grid_step, orbit_source)
    mask = csr_matrix(winners(poses,rules)).T.tocsr()
    print(f"{len(poses)} eligible poses, {mask.shape[0]} rules", flush=True)
    res = linprog(-np.ones(len(poses)), A_ub=mask, b_ub=np.ones(mask.shape[0]),
                  bounds=(0,None), method="highs")
    if not res.success:
        raise RuntimeError(res.message)
    masses = np.rint(res.x * 10**8).astype(np.int64)
    rows = [list(p)+[int(m)] for p,m in zip(poses,masses) if m > 0]
    num,denom = verify(rows,rules)
    print(f"{len(rows)} positive entries, verified ratio {num}/{denom} = {num/denom:.9f}",flush=True)
    if num >= 16*denom and outfile:
        outfile.write_text(json.dumps({"anchor":ANCHOR,"rows":rows},separators=(",",":")),encoding="utf8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--fee-source", type=Path, required=True)
    parser.add_argument("--orbit-source", type=Path)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--step",type=int,default=200_000)
    parser.add_argument("--anchor",type=int,nargs=5,metavar=("X","Y","P","Q","R"))
    args = parser.parse_args()
    if args.verify:
        certificate = json.loads(args.verify.read_text(encoding="utf8"))
        ANCHOR = tuple(certificate["anchor"])
        rows = certificate["rows"]
        num,den = verify(rows, read_rules(args.fee_source))
        assert num > 16*den > 0
        print(f"{len(rows)} poses, {num}/{den} > 16")
    else:
        if args.orbit_source is None:
            parser.error("--orbit-source is required for candidate search")
        if args.anchor:
            ANCHOR = tuple(args.anchor)
        search(args.step, args.output, args.fee_source, args.orbit_source)
