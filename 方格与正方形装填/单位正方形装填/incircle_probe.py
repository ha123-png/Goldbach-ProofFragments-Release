"""Find and check a 17-pose obstruction to square-versus-inscribed-disk pruning."""
import argparse
import json
import math
from fractions import Fraction as F
from pathlib import Path



SIDE = F(4661, 1000)
UNIT = 1_000_000


def energy(flat):
    import numpy as np

    coords = flat.reshape(17, 3)
    x, y, theta = coords.T
    c, s = np.cos(theta), np.sin(theta)
    dx, dy = x[None, :] - x[:, None], y[None, :] - y[:, None]
    u, v = c[:, None]*dx + s[:, None]*dy, -s[:, None]*dx + c[:, None]*dy
    du = np.maximum(abs(u)-.5, 0)*np.sign(u)
    dv = np.maximum(abs(v)-.5, 0)*np.sign(v)
    gap = np.maximum(.50035**2 - du**2 - dv**2, 0)
    np.fill_diagonal(gap, 0)
    loss = (gap**2).sum()
    dg_u, dg_v = -4*gap*du, -4*gap*dv
    gx = dg_u*c[:, None] - dg_v*s[:, None]
    gy = dg_u*s[:, None] + dg_v*c[:, None]
    gradient = np.column_stack((gx.sum(0)-gx.sum(1), gy.sum(0)-gy.sum(1),
                                (dg_u*v-dg_v*u).sum(1)))
    halfwidth = (abs(c)+abs(s))*.5 + .00035
    derivative = (-np.sign(c)*s+np.sign(s)*c)*.5
    for axis, pos in enumerate((x,y)):
        near = np.maximum(halfwidth-pos, 0)
        far = np.maximum(halfwidth+pos-float(SIDE), 0)
        loss += (near**2 + far**2).sum()
        gradient[:,axis] += 2*(far-near)
        gradient[:,2] += 2*(near+far)*derivative
    return loss, gradient.ravel()


def rationalize(poses):
    result = []
    for x,y,theta in poses:
        t = F(math.tan(theta/2)).limit_denominator(2048)
        a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        r = math.lcm(a.denominator,b.denominator)
        result.append([round(x*UNIT),round(y*UNIT),int(a*r),int(b*r),r])
    return result


def verify(rows):
    assert len(rows) == 17
    poses = [(F(x,UNIT),F(y,UNIT),F(p,r),F(q,r)) for x,y,p,q,r in rows]
    x, y, a, b = poses[0]
    assert x <= 1 and y <= SIDE/2 and abs(a)+abs(b) > F(109,100)
    wall_gaps = []
    distances = []
    conflicts = 0
    for i, (x,y,a,b) in enumerate(poses):
        assert a*a+b*b == 1
        wall_gaps.append(min(x,y,SIDE-x,SIDE-y)-(abs(a)+abs(b))/2)
        for j, (X,Y,A,B) in enumerate(poses):
            if i == j:
                continue
            dx,dy = X-x,Y-y
            u,v = abs(a*dx+b*dy),abs(a*dy-b*dx)
            distances.append(max(u-F(1,2),0)**2+max(v-F(1,2),0)**2-F(1,4))
            if i < j:
                span = (1+abs(a*A+b*B)+abs(a*B-b*A))/2
                if max(u,v,abs(A*dx+B*dy),abs(A*dy-B*dx)) < span:
                    conflicts += 1
    assert min(wall_gaps) >= 0 and min(distances) > 0
    return min(wall_gaps),min(distances),conflicts


def search(outfile, trials):
    import numpy as np
    from scipy.optimize import minimize

    rng = np.random.default_rng(611)
    # Four outer rows and a central band give 17 distinct centers.
    initial = [(x,y) for y,xs in ((.5,[.75,1.75,2.75,3.75]),
                (1.5,[1.53,2.66,3.78]),(2.33,[.90,2.10,3.22]),
                (3.16,[1.46,2.66,3.78]),(4.16,[.75,1.75,2.75,3.75])) for x in xs]
    initial.insert(0,initial.pop(7))
    bounds = [(0.54,.9998),(.55,float(SIDE)/2-.0002),(.103,.782)]
    bounds += [(0.499,float(SIDE)-.499),(0.499,float(SIDE)-.499),(-.795,.795)]*16
    best = math.inf
    for attempt in range(trials):
        xyz = np.column_stack((initial,rng.uniform(-.48,.48,17)))
        xyz[:,:2] += rng.normal(0,.10, (17,2))
        xyz[0,2] = rng.uniform(.19,.72)
        res = minimize(energy,xyz.ravel(),jac=True,bounds=bounds,method="L-BFGS-B",
                       options={"maxiter":900,"ftol":1.e-16,"gtol":1.e-10,"maxls":35})
        best = min(best,float(res.fun))
        if res.fun < 1.e-9:
            rows = rationalize(res.x.reshape(17,3))
            walls, distance, conflicts = verify(rows)
            outfile.write_text(json.dumps(rows,indent=1),encoding="utf8")
            print(f"trial {attempt+1}: verified 68 walls and 272 ordered disk checks; "
                  f"{conflicts} overlapping square pairs; margins {float(walls):.8g}, {float(distance):.8g}")
            return
    print(f"{trials} trials; minimum search energy {best:.9g}; no verified obstruction")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify",type=Path)
    parser.add_argument("--output",type=Path,default=Path("incircle_obstruction.json"))
    parser.add_argument("--trials",type=int,default=25)
    args = parser.parse_args()
    if args.verify:
        wall,distance,conflicts=verify(json.loads(args.verify.read_text(encoding="utf8")))
        print(f"17 poses; minimum wall margin {float(wall):.9g}; minimum squared distance surplus "
              f"{float(distance):.9g}; square overlaps {conflicts}")
    else:
        search(args.output,args.trials)
