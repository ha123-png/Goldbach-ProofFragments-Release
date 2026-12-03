"""Outward-rounded starting enclosures for the consecutive rational grid sweep."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from integer_grid_slabs import bounds,edge
import struct

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("shift",type=int)
    parser.add_argument("cap",type=int)
    parser.add_argument("path",type=Path)
    args=parser.parse_args()
    q=1<<args.shift
    top=edge(q,args.cap)[0]+2
    with args.path.open("wb") as stream:
        for k in range(131072,top+1,131072):
            lo,hi=bounds(q,k)
            lo=lo>>18
            hi=(hi+(1<<18)-1)>>18
            stream.write(struct.pack("<4Q",lo%2**64,lo>>64,hi%2**64,hi>>64))
    print(args.path.stat().st_size,sha256(args.path.read_bytes()).hexdigest())

