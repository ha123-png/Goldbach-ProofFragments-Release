"""Compare every coefficient prefix to an outward integer Li bound on the whole bucket."""
from fractions import Fraction
import math
from pathlib import Path
import sys

import numpy as np
from integer_grid_slabs import SCALE as EDGE_SCALE, bounds
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"wheel"))
from grid_li_probe import SCALE, grid_bounds

SLOPE=Fraction(48*337605982925523258,210*2**64)
COST=Fraction(117501,35)

def geom_bounds(q,k):
    lo,hi=bounds(q,k)
    # Return a valid floor lower edge and ceil upper edge even in the rare
    # case that the rational enclosure straddles an integer.
    return lo//EDGE_SCALE,(hi+EDGE_SCALE-1)//EDGE_SCALE


def audit_band(grid,net,constant,xmin,xmax,width):
    from gmpy2 import f_mod_2exp
    base,word=net
    first=grid.bucket(xmin)
    top=grid.bucket(xmax)
    if base<first:
        raise ValueError("untrimmed signed prefix")
    count=top-first+1
    raw=np.frombuffer(f_mod_2exp(word,64*(top-base+1)).to_bytes(8*(top-base+1),"little"),dtype="<i8")
    prior=0
    carry=0
    residual=np.empty(count,dtype=np.int64)
    for k in range(first,top+1,width):
        stop=min(top+1,k+width)
        terms=np.zeros(stop-k,dtype=np.int64)
        start=max(k,base)
        if start<stop:
            signed=raw[start-base:stop-base]
            terms[start-k:]+=signed
            terms[start-k]+=carry
            terms[start-k+1:]+=(signed[:-1]<0)
            carry=int(signed[-1]<0)
        partial=np.cumsum(terms)+prior
        prior=int(partial[-1])
        residual[k-first:stop-first]=partial+constant
    assert prior==grid.signed_prefix(net,top)
    return audit_array(grid,residual,xmin,xmax,width)


def audit_array(grid,residual,xmin,xmax,width):
    first=grid.bucket(xmin)
    top=grid.bucket(xmax)
    count=top-first+1
    assert len(residual)==count
    worst=None
    failed=0
    macro_count=0
    for k in range(first,top+1,width):
        stop=min(top+1,k+width)
        right=stop-k
        a,A=geom_bounds(grid.density,k)
        _,B=geom_bounds(grid.density,stop)
        a=max(10**11,a)
        b=min(10**12,B)
        lg,_,li,_=grid_bounds(a,a)
        _,_,top_li,threshold=grid_bounds(a,b)
        allowance=top_li-threshold
        inv_log=Fraction(SCALE,lg)
        intercept=math.ceil(256*(li-allowance+(A-a)*inv_log-SLOPE*A+COST))
        slope=math.ceil(256*(inv_log-SLOPE)*(B-A)/right)
        targets=intercept+slope*np.arange(1,right+1,dtype=np.int64)
        spare=256*residual[k-first:stop-first]-targets
        idx=int(np.argmin(spare))
        entry=(int(spare[idx]),k+idx)
        if worst is None or entry<worst:
            worst=entry
        failed+=int(np.count_nonzero(spare<0))
        macro_count+=1

    return dict(buckets=count,macros=macro_count,failed_buckets=failed,
                minimum_spare_256=worst[0],critical_exponent=worst[1],
                critical_physical_edges=[*geom_bounds(grid.density,worst[1]),*geom_bounds(grid.density,worst[1]+1)],
                scaled_slope_numerator=337605982925523258,macro_width=width)

