"""Exact replay for the combined 170 probe and 16 grid point obstruction."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import argparse
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
TEAM_PROBES = (HERE / "网点与靠墙约束/加权探针/weighted_probes.json")
SIDE = F(4661, 1000)


def corners(pose):
    x, y, a, b = pose
    return [(x+(u*a-v*b)/2, y+(u*b+v*a)/2) for u,v in product((-1,1),repeat=2)]


def separated(pose, other):
    axes = [(a,b) for _,_,a,b in (pose,other)]
    for a,b in axes + [(-b,a) for a,b in axes]:
        left = [a*x+b*y for x,y in corners(pose)]
        right = [a*x+b*y for x,y in corners(other)]
        if max(left) <= min(right) or max(right) <= min(left):
            return True
    return False


def inside(pose, point):
    x,y,a,b = pose
    dx,dy = point[0]-x,point[1]-y
    return 2*max(abs(a*dx+b*dy),abs(a*dy-b*dx)) < 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe-source", type=Path, default=TEAM_PROBES)
    args = parser.parse_args()
    raw = args.probe_source.read_bytes()
    assert sha256(raw).hexdigest()=="be178fb2652eb63b8897d9857aa7c4131aad96389ffc6ce87c18971130c54aad"
    probes={(F(x,10**6),F(y,10**6)) for x,y,_ in json.loads(raw)["probes"]}
    grid=set(product([F(2997+2663*i,3000) for i in range(4)],repeat=2))
    assert len(probes|grid)==186
    cert=json.loads((HERE/"combined_probe_obstruction.json").read_text("utf8"))
    poses=[(F(x,10**6),F(y,10**6),F(p,r),F(q,r)) for x,y,p,q,r in [cert["anchor"]]+cert["poses"]]
    assert len(poses)==17 and len(set(poses))==17
    x,y,a,b=poses[0]
    assert x<=1 and y<=SIDE/2 and abs(a)+abs(b)>F(109,100)
    assert all(a*a+b*b==1 for _,_,a,b in poses)
    assert all(0<=u<=SIDE and 0<=v<=SIDE for pose in poses for u,v in corners(pose))
    assert all(separated(poses[0],other) for other in poses[1:])
    max_hits=max(sum(inside(pose,z) for pose in poses) for z in probes|grid)
    assert max_hits==1
    high_avoiders=sum(abs(a)+abs(b)>F(9,8) and not any(inside((x,y,a,b),z) for z in grid)
                      for x,y,a,b in poses)
    assert high_avoiders==5
    overlaps=sum(not separated(u,v) for u,v in combinations(poses,2))
    assert overlaps==19
    print(f"{len(poses)} poses, {len(probes|grid)} points, maximum hits per point {max_hits}, "
          f"{high_avoiders} tilted grid avoiders, {overlaps} overlapping pairs")


if __name__ == "__main__":
    main()
