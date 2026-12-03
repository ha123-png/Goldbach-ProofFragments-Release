"""Construct fixed-point logarithmic bucket enclosures from rational integer powers."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import math
from pathlib import Path
import struct
from time import perf_counter

ROOT = Path(__file__).resolve().parent
CACHE = ROOT.parents[1]/"外置编译缓存/round3/primecount"
SCALE = 1 << 112
FIX = 1 << 32
BLOCKS = 4096


def bounds(q,k):
    lo,hi=SCALE,SCALE
    num=SCALE+SCALE//q
    assert SCALE%q==0
    assert 0<=k<1<<27
    for bit in format(k,"027b"):
        lo,hi=lo*lo//SCALE,hi*hi//SCALE+1
        if bit=="1":
            lo,hi=lo*num//SCALE,hi*num//SCALE+1
    return lo,hi


def edge(q,n):
    if n==1:
        return 0,SCALE,SCALE
    # Logs propose the integer only. Both inequalities are then checked with integers.
    k=math.floor(math.log(n)/math.log1p(1/q))
    while True:
        lo,hi=bounds(q,k)
        nextlo,nexthi=bounds(q,k+1)
        if hi<=SCALE*n<nextlo:
            return k,lo,hi
        if SCALE*n<lo:
            k-=1
        elif nexthi<=SCALE*n:
            k+=1
        else:
            raise ArithmeticError(("precision",q,n,k))


def row(q,a):
    width=max(1,1<<(max(0,a.bit_length()-13)))
    b=a+width-1
    k,lo,hi=edge(q,a)
    constant_lo=FIX*q*(SCALE*a-hi)//(SCALE*b)
    slope_lo=FIX*q//b
    constant_hi=-(-(FIX*q*(SCALE*a-lo))//lo)
    slope_hi=-(-(FIX*q*SCALE)//lo)
    # Within each slab the label gap must be at most 2. For singleton slabs,
    # only the constant is used, even for the smallest integers.
    spread=max(constant_hi-constant_lo,
               constant_hi-constant_lo+(slope_hi-slope_lo)*(width-1))
    assert 0<=spread<FIX, (a,spread)
    return width,(k,constant_lo,slope_lo,constant_hi,slope_hi),spread


def main():
    parser=ArgumentParser()
    parser.add_argument("--density",type=int,default=4194304)
    parser.add_argument("--limit",type=int,required=True)
    parser.add_argument("--anchors",nargs="+",type=int,required=True)
    args=parser.parse_args()
    stamp=perf_counter()
    a=1
    slab_rows=[]
    max_spread=(0,0)
    while a<=args.limit:
        width,record,spread=row(args.density,a)
        slab_rows.append(record)
        max_spread=max(max_spread,(spread,a))
        a+=width
    # The next edge caps the upper index from above, preserving monotonicity.
    next_index=edge(args.density,a)[0]
    anchors=[(n,edge(args.density,n)[0]) for n in args.anchors]
    path=CACHE/f"q{args.density}-n{args.limit}-slabs.bin"
    with path.open("wb") as out:
        out.write(struct.pack("<8sQQQQ",b"LmoGrid1",args.density,args.limit,len(slab_rows),len(anchors)))
        for i,(k,c0,s0,c1,s1) in enumerate(slab_rows):
            nk=slab_rows[i+1][0] if i+1<len(slab_rows) else next_index
            out.write(struct.pack("<6Q",k,c0,s0,c1,s1,nk+1))
        for n,k in anchors:
            out.write(struct.pack("<2Q",n,k))
    print(json.dumps(dict(density=args.density,limit=args.limit,slabs=len(slab_rows),
        fixed_denominator=FIX,edge_scale=SCALE,largest_scaled_affine_gap=max_spread,
        anchors=anchors,path=path.name,bytes=path.stat().st_size,
        sha256=sha256(path.read_bytes()).hexdigest(),seconds=round(perf_counter()-stamp,3)),indent=2))

if __name__=="__main__":
    main()
