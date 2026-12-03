"""Compute the multiset and semiprime channels using bounded 32-bit coefficients."""
from argparse import ArgumentParser
import json
import math
from pathlib import Path
import sys
from time import perf_counter

import numpy as np
from shared_count_grid import PackedGrid,mpz,sieve
from hard_compact_stages import A,X,POINTS,sparse_word,filehash,native_peak
from gmpy2 import f_mod_2exp

Q=4194304

def write_json(path,obj):
    tmp=path.with_suffix(".partial.json")
    tmp.write_text(json.dumps(obj,indent=2)+"\n",encoding="utf-8")
    tmp.replace(path)

def raw_word(path,word):
    tmp=path.with_suffix(".partial")
    size=(word.bit_length()+31)//32
    tmp.write_bytes(word.to_bytes(4*size,"little"))
    tmp.replace(path)
    return size

def load_word(path):
    return mpz.from_bytes(path.read_bytes(),"little")

def trunc(w,bits):
    return f_mod_2exp(w,bits) if w.bit_length()>bits else w

def multiply(x,y,bits):
    return trunc(trunc(x,bits)*trunc(y,bits),bits)

def put_window(directory,key,grid,parts,t0,extra):
    first=grid.bucket(A)
    stop=grid.top
    buf=np.zeros(stop-first+1,dtype="<i8")
    initial=0
    for base,word,weight in parts:
        size=min(stop-base+1,(word.bit_length()+31)//32)
        if size<=0:continue
        raw=np.frombuffer(trunc(word,32*size).to_bytes(4*size,"little"),"<u4")
        before=max(0,min(size,first-base))
        initial+=weight*int(raw[:before].sum(dtype=np.uint64))
        if before<size:
            start=base+before-first
            buf[start:start+size-before]+=weight*raw[before:].astype(np.int64)
    if np.max(np.abs(buf))>2**31-1:raise ArithmeticError("difference width")
    tmp=directory/f"{key}.partial.npy"
    path=directory/f"{key}.npy"
    np.save(tmp,buf.astype("<i4"))
    tmp.replace(path)
    obj=dict(channel=key,first=first,last=stop,initial=initial,sha256=filehash(path),
             points=POINTS,contributions=[initial+int(buf[:grid.bucket(x)-first+1].sum()) for x in POINTS],
             **extra,total_s=round(perf_counter()-t0,3),peak_working_set_bytes=native_peak())
    write_json(directory/f"{key}.json",obj)
    print(json.dumps(obj),flush=True)

def small_labels(grid):
    table=sieve(10000)
    return [grid.bucket(p) for p in range(101,10000,2) if table[p//2]==0]

def build_big(directory,grid):
    t0=perf_counter()
    cap=X//10001
    lpf=sieve(cap)
    base=grid.bucket(10001)
    hist=np.zeros(grid.bucket(cap)-base+1,dtype=np.uint8)
    for i in range(5000,len(lpf),262144):
        end=min(i+262144,len(lpf))
        primes=2*np.arange(i,end,dtype=np.int64)[lpf[i:end]==0]+1
        if len(primes):
            bins=grid.indices(primes)-base
            start=int(bins[0])
            counts=np.bincount(bins-start)
            hist[start:start+len(counts)]+=counts.astype(np.uint8)
    top=int(hist.max()); mass=int(hist.sum(dtype=np.uint64))
    if top>cap//Q+2:raise ArithmeticError("prime density per bucket")
    path=directory/"big-hist.u8"
    tmp=path.with_suffix(".partial")
    hist.tofile(tmp)
    tmp.replace(path)
    write_json(directory/"big.json",dict(base=base,mass=mass,maximum=top,sha256=filehash(path),
               seconds=round(perf_counter()-t0,3),peak_working_set_bytes=native_peak()))
    print("saved reduced prime histogram",flush=True)

def get_big(directory):
    meta=json.loads((directory/"big.json").read_text())
    arr=np.memmap(directory/"big-hist.u8",dtype=np.uint8,mode="r")
    return meta,mpz.from_bytes(arr.astype("<u4").tobytes(),"little")

def degree(directory,grid,j):
    t0=perf_counter()
    small=small_labels(grid)
    smin=min(small)
    powers={d:sparse_word([d*s for s in small if d*s<=grid.top],32,d*smin) for d in range(1,j+1)}
    bounds={1:1}
    def previous(k):
        if k==1:return powers[1]
        data=json.loads((directory/f"H{k}.json").read_text())
        bounds[k]=data["maximum"]
        return load_word(directory/f"H{k}.u32")
    bits=32*(grid.top-j*smin+1)
    prev=previous(j-1)
    marked=multiply(prev,powers[1],bits)
    del prev
    total=marked
    bound=len(small)*bounds[j-1]
    for d in range(2,j):
        prev=previous(j-d)
        total+=multiply(prev,powers[d],bits)
        bound+=len(small)*bounds[j-d]
        del prev
    total+=powers[j]
    bound+=1
    # Sum of coefficient maxima bounds the Newton numerator before dividing by j.
    if bound>=2**32:raise ArithmeticError(("Newton numerator width",j,bound))
    hj,rem=divmod(total,j)
    if rem:raise ArithmeticError("Newton division")
    del total
    if j<5:
        path=directory/f"H{j}.u32"
        size=raw_word(path,hj)
        hmax=int(np.memmap(path,dtype="<u4",mode="r").max())
        write_json(directory/f"H{j}.json",dict(size=size,maximum=hmax,sha256=filehash(path)))
    diff=marked-hj
    del hj,marked,powers
    if diff<0:raise ArithmeticError("distinct weights")
    base=j*smin
    size=(diff.bit_length()+31)//32
    vec=np.frombuffer(diff.to_bytes(4*size,"little"),"<u4")
    maximum=int(vec.max())
    mass=int(vec.sum(dtype=np.uint64))
    if maximum>bound:raise ArithmeticError("multiset subtraction")
    del vec
    parts=[(base+j,diff,2)]
    mb=0
    if j<=3:
        big,word=get_big(directory)
        mb=min(maximum*big["mass"],mass*big["maximum"])
        if mb>=2**32:raise ArithmeticError(("mixed column width",j,mb))
        mixed_base=base+big["base"]
        mixed=multiply(diff,word,32*(grid.top-mixed_base+1))
        del word
        parts.append((mixed_base+j+1,mixed,2))
    put_window(directory,f"deg{j}",grid,parts,t0,dict(degree=j,maximum_d=maximum,
              total_d=mass,newton_column_bound=bound,mixed_column_bound=mb))

def pairs(directory,grid):
    t0=perf_counter()
    big,w=get_big(directory)
    bound=big["maximum"]*big["mass"]+big["maximum"]
    if bound>=2**32:raise ArithmeticError("ordered pairs width")
    base=2*big["base"]
    square=multiply(w,w,32*(grid.top-base+1))
    del w
    end=grid.last_through(grid.top//2,X//10001)
    least=sieve(end)
    ps=2*np.flatnonzero(least==0)+1
    diag=sparse_word(2*grid.indices(ps[ps>10000]),32,base)
    put_window(directory,"pairs",grid,[(base,square+diag,-1)],t0,dict(ordered_pair_bound=bound))

def main():
    arg=ArgumentParser()
    arg.add_argument("directory",type=Path)
    arg.add_argument("labels",type=Path)
    arg.add_argument("stage",choices=["big","2","3","4","5","pairs"])
    a=arg.parse_args()
    a.directory.mkdir(exist_ok=True,parents=True)
    grid=PackedGrid(Q,X,True,a.labels)
    if a.stage=="big":build_big(a.directory,grid)
    elif a.stage=="pairs":pairs(a.directory,grid)
    else:degree(a.directory,grid,int(a.stage))

if __name__=="__main__":main()

