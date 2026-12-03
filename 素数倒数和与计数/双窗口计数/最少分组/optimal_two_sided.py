"""Find an optimal partition for each fixed two-endpoint integer certificate model."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import numpy as np

import grid_inputs as grid

SLOPE_SCALE = 2**24

def ceildiv(num, den):
    return (num + den - 1) // den


def anchors(residual, include_positions=False):
    first_prefix_index = grid.edge(grid.Q, grid.FIRST_N - 1)[0] - grid.FIRST_K
    if first_prefix_index != 0:
        raise ValueError("first strict prefix lies outside the saved labels")
    if include_positions:
        values = ((grid.ordinary_ceil(q), grid.ordinary_ceil(q + 1) - 1, q)
                  for q in grid.strict_prefixes())
        columns = 3
    else:
        values = ((grid.ordinary_ceil(q), grid.ordinary_ceil(q + 1) - 1)
                  for q in grid.strict_prefixes())
        columns = 2
    counts = np.fromiter(values, dtype=np.dtype((np.int64, columns)), count=grid.COUNT)
    counts[0, 0] += residual[0]
    counts[1:, 0] += residual[:-1]
    counts[:, 1] += residual
    return counts





def macro_parameters(width):
    first = np.arange(0, grid.COUNT, width, dtype=np.int64)
    past = np.minimum(first + width, grid.COUNT)
    rows = []
    for i, j in zip(first, past):
        a = max(10**11, grid.floor_at(grid.FIRST_K + int(i)))
        b = min(grid.LAST_N, grid.floor_at(grid.FIRST_K + int(j)) + 1)
        lower_log, _ = grid.log_bounds(a)
        _, upper_log = grid.log_bounds(b)
        intercept = grid.li_upper(a, lower_log) - grid.allowance(a, upper_log, Fraction("1.914"))
        slope = ceildiv(grid.LOG_SCALE * SLOPE_SCALE, lower_log)
        assert 256*slope*(b-a)+SLOPE_SCALE < 2**63
        rows.append((a, int(intercept), slope))
    return first, past, np.asarray(rows, dtype=np.int64).T


def solve(q, counts, first, past, params, rho, error):
    num, den = rho.numerator, rho.denominator
    gaps = np.diff(q)
    changes = np.diff(counts)
    falling_intercepts = int((num*gaps-den*changes).min())
    if int(changes.min()) < 0 or falling_intercepts < 0 or int(gaps.min()) < 1:
        raise ValueError("the regression of the stored endpoint counts is not monotone")
    anchor, intercept, slope = params
    if int(slope.max()) * den >= num*SLOPE_SCALE:
        raise ValueError("a tangent slope exceeds the count envelope")
    # Rounding changes the increase of either line by less than one code unit.
    if 256*num//den < ceildiv(256*int(slope.max()), SLOPE_SCALE):
        raise ValueError("the rounded right margin need not increase at consecutive integers")
    max_span = int((q[past]-q[first]).max())
    assert 256*num*max_span+den < 2**63

    def margin(m, start, end):
        left, right = counts[start], counts[end]
        u, v = q[start]+1, q[end]
        t = v-ceildiv(den*(right-left-error), num)
        p = np.minimum(v, np.maximum(u,t))
        p1 = np.minimum(v, np.maximum(u,t+1))
        def code(n):
            line = 256*intercept[m]+ceildiv(256*slope[m]*(n-anchor[m]), SLOPE_SCALE)
            r = 256*(right-error) - ceildiv(256*num*(v-n), den)
            return np.maximum(256*left, r) - line
        return np.minimum(code(p), code(p1))

    starts = first.copy()
    groups = np.zeros_like(first)
    first_reach = np.zeros_like(first)
    hist = {}
    min_spare = None
    min_where = None
    next_rejections = 0
    schedule = sha256()
    while (starts < past).any():
        m = np.flatnonzero(starts < past)
        i, ends = starts[m], past[m]
        lo, hi = i+1, ends+1
        if (margin(m,i,lo) < 0).any():
            raise ValueError("a single bucket is infeasible")
        while (lo+1 < hi).any():
            mid = (lo+hi)//2
            good = margin(m,i,mid) >= 0
            lo, hi = np.where(good,mid,lo), np.where(good,hi,mid)
        chosen = lo
        first_in_macro = i == first[m]
        first_reach[m[first_in_macro]] = chosen[first_in_macro] - i[first_in_macro]
        spare = margin(m,i,chosen)
        if (spare < 0).any():
            raise ArithmeticError("infeasible selected edge")
        j = int(spare.argmin())
        if min_spare is None or int(spare[j]) < min_spare:
            min_spare = int(spare[j])
            min_where = [int(q[i[j]])+1, int(q[chosen[j]])]
        inside = chosen < ends
        if inside.any() and (margin(m[inside],i[inside],chosen[inside]+1) >= 0).any():
            raise ArithmeticError("the selected endpoint was not the last feasible endpoint")
        next_rejections += int(inside.sum())
        schedule.update(np.column_stack((i,chosen)).astype("<i4",copy=False).tobytes())
        for width, freq in zip(*np.unique(chosen-i, return_counts=True)):
            hist[int(width)] = hist.get(int(width),0)+int(freq)
        groups[m] += 1
        starts[m] = chosen
    total = int(groups.sum())
    if sum(w*f for w,f in hist.items()) != grid.COUNT or total != next_rejections+len(first):
        raise ArithmeticError("partition does not cover the specified cells exactly")
    # Compare a smaller certificate whose entire schedule is one width per macro.
    # A width exceeding first_reach cannot even cover its first group.
    fixed = np.zeros_like(first)
    uniform_spare = 2**62
    for w in range(int(first_reach.max()), 0, -1):
        m = np.flatnonzero((fixed == 0) & (first_reach >= w))
        if len(m) == 0:
            continue
        offsets = np.arange(0,int((past[m]-first[m]).max()),w)
        i = first[m,None] + offsets
        valid = i < past[m,None]
        # Reuse the last legal singleton only as padding in the masked rectangular arrays.
        i = np.minimum(i, past[m,None]-1)
        j = np.minimum(i+w, past[m,None])
        minimum = np.where(valid, margin(m[:,None], i, j), 2**62).min(axis=1)
        passed = minimum >= 0
        fixed[m[passed]] = w
        if passed.any():
            uniform_spare = min(uniform_spare, int(minimum[passed].min()))
    if (fixed == 0).any() or int(fixed.max()) > 255:
        raise ArithmeticError("the macro schedule cannot be represented by a byte for every width")
    uniform_groups = int(((past-first+fixed-1)//fixed).sum())
    if uniform_groups < total:
        raise ArithmeticError("uniform schedule beats the purported optimum")
    uniform = dict(groups=uniform_groups, unique_endpoints=uniform_groups+1,
                   min_margin_256=uniform_spare, min_width=int(fixed.min()), max_width=int(fixed.max()),
                   widths_u8_hex=fixed.astype('u1').tobytes().hex())
    return dict(slope=str(rho), cost=error, groups=total, unique_endpoints=total+1,
                uncovered=0, min_count_increment=int(changes.min()),
                min_right_intercept_drop_times_den=falling_intercepts,
                rejected_one_bucket_extensions=next_rejections, uniform_per_macro=uniform,
                min_margin_256=min_spare, worst_interval=min_where,
                widths=dict(sorted(hist.items())), schedule_sha256=schedule.hexdigest())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("channels", type=Path, help="directory of the 26 checked channel pairs")
    parser.add_argument("receipt", type=Path, help="JSON produced by finish_compact_grid.py")
    parser.add_argument("points", type=Path, help="archived exact-grid-points.csv")
    parser.add_argument("--width", type=int, default=4095)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    receipt = json.loads(args.receipt.read_text(encoding="utf-8"))
    residual, stats = grid.residual_from_channels(args.channels, receipt)
    points = grid.verify_points(residual, receipt, args.points)
    values = anchors(residual, include_positions=True)
    q = np.append(values[:,2],grid.LAST_N)
    counts = np.append(values[:,1],grid.ordinary_ceil(grid.LAST_N)+int(residual[-1]))
    del residual, values
    first, past, params = macro_parameters(args.width)
    models = [(Fraction(48,210),48),(Fraction(164,1000),96),
              (Fraction(158,1000),192),(Fraction(153,1000),384)]
    result = dict(coverage=[grid.FIRST_N,grid.LAST_N], macro_width=args.width, macros=len(first),
                  source_receipt_sha256=grid.sha256(args.receipt), validated_points=points,
                  channel_statistics=stats, coefficient="1.914", results=[])
    for rho, error in models:
        row = solve(q, counts, first, past, params, rho, error)
        print(f"{rho} + {error}: {row['groups']} groups, min {row['min_margin_256']}/256", flush=True)
        result["results"].append(row)
    args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
