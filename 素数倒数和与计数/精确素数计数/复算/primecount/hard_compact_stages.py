"""Persist exact signed LMO stage differences so interrupted runs can resume on D."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import math
from pathlib import Path
from time import perf_counter
import numpy as np
from shared_count_grid import PackedGrid,affine_wheel,mpz,sieve
from gmpy2 import f_mod_2exp

A=100000692369
X=10**12
POINTS=[A,110485487615,717162635263,717163315199,X]

def sparse_word(keys,bits,origin):
    if len(keys)==0:return mpz(0)
    labels,counts=np.unique(keys,return_counts=True)
    def make(a,b):
        if a+1==b:return mpz(int(counts[a]))
        c=(a+b)//2
        return make(a,c)+(make(c,b)<<(bits*int(labels[c]-labels[a])))
    return make(0,len(labels))<<(bits*int(labels[0]-origin))

def compact_rough(grid,lpf,p,cut):
    first=(cut+1)//2
    last=len(lpf)
    low=grid.bucket(2*first+1)
    high=grid.bucket(2*last-1)
    hist=np.zeros(high-low+1,dtype=np.uint8)
    prior=0
    for i in range(0,last,262144):
        end=min(last,i+262144)
        odds=2*np.arange(i,end,dtype=np.int64)+1
        least=lpf[i:end]
        live=((least==0)|(least>=p))&((odds==1)|(odds>=p))
        if i<first:
            prior+=int(np.count_nonzero(live[:min(end,first)-i]))
            live[:min(end,first)-i]=False
        vals=odds[live]
        if len(vals):
            bins=grid.indices(vals)-low
            off=int(bins[0])
            add=np.bincount(bins-off)
            hist[off:off+len(add)]+=add.astype(np.uint8)
    # 24-bit little endian digits. Every odd slot lies in an interval
    # of length at most cap/Q+1, hence each real multiplicity is <256.
    raw=np.zeros((len(hist),3),dtype=np.uint8)
    raw[:,0]=hist
    del hist
    return prior,low,mpz.from_bytes(raw.tobytes(),"little")

def filehash(path):
    h=sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda:stream.read(4*1024*1024),b""):h.update(chunk)
    return h.hexdigest()

def native_peak():
    import ctypes
    from ctypes import wintypes
    class Stats(ctypes.Structure):
        _fields_=[("size",wintypes.DWORD),("faults",wintypes.DWORD),("peak",ctypes.c_size_t),
                  ("rest",ctypes.c_size_t*7)]
    s=Stats()
    s.size=ctypes.sizeof(s)
    fn=ctypes.WinDLL("psapi").GetProcessMemoryInfo
    fn.argtypes=[wintypes.HANDLE,ctypes.POINTER(Stats),wintypes.DWORD]
    return int(s.peak) if fn(wintypes.HANDLE(-1),ctypes.byref(s),s.size) else None

def run(directory,labels,p):
    clock=perf_counter()
    q=4194304
    grid=PackedGrid(q,X,True,labels)
    bottom=grid.bucket(A); cap=X//10001
    lpf=sieve(cap)
    ps=[2]+[z for z in range(3,10001,2) if not lpf[z//2]]
    assert p in ps and 7<p<=100 and cap//q+2<256
    lp,mu,*_=affine_wheel(10000,ps)
    rows=[(grid.bucket(p*m)+(2 if mu[m]<0 else 0),-mu[m])
          for m in range(10000//p+1,10001) if lp[m]>p and mu[m]]
    limit=len(rows)*(cap//q+2)
    assert limit<1<<23
    cut=grid.last_through(bottom-grid.bucket(10000*p)-2,cap)
    prior,origin,hist=compact_rough(grid,lpf,p,cut)
    dmin=min(i for i,_ in rows)
    dword=sparse_word([i for i,s in rows if s>0],24,dmin)-sparse_word([i for i,s in rows if s<0],24,dmin)
    pre=perf_counter()
    word=dword*hist
    mul_stop=perf_counter()
    del dword,hist
    origin+=dmin
    size=grid.top-origin+1
    modulus_bits=24*size
    # Each byte lane of the signed integer is converted to the balanced
    # coefficient, including the borrow into the previous lane.
    raw=np.frombuffer(f_mod_2exp(word,modulus_bits).to_bytes(size*3,"little"),dtype=np.uint8).reshape(-1,3)
    del word
    beg=bottom-origin
    assert beg>=0
    low=raw[:beg]
    negative=int(np.count_nonzero(low[:,2]&128))
    prior_borrow=int(beg>0 and raw[beg-1,2]>=128)
    initial=prior*sum(s for _,s in rows)+sum(int(low[:,i].sum(dtype=np.uint64))<<(8*i) for i in range(3))
    initial-=negative*((1<<24)-1)+prior_borrow
    path=directory/f"p{p}.npy"
    tmp=directory/f"p{p}.partial.npy"
    output=np.lib.format.open_memmap(tmp,mode="w+",dtype="<i4",shape=(grid.top-bottom+1,))
    for i in range(beg,size,262144):
        sub=raw[i:min(i+262144,size)]
        sign=(sub[:,2]>=128)
        v=sub[:,0].astype(np.int32)+(sub[:,1].astype(np.int32)<<8)+(sub[:,2].astype(np.int32)<<16)
        v-=sign.astype(np.int32)<<24
        v[0]+=prior_borrow
        v[1:]+=sign[:-1]
        if int(abs(v).max())>limit:raise ArithmeticError("coefficient bound")
        prior_borrow=int(sign[-1])
        output[i-beg:i-beg+len(v)]=v
    sums=[initial+int(output[:grid.bucket(x)-bottom+1].sum(dtype=np.int64)) for x in POINTS]
    if p==97 and sums!=[82823584,91526834,594270814,594271391,828444657]:
        raise ArithmeticError("independent 97-stage rank comparison")
    output.flush()
    del output
    tmp.replace(path)
    meta=dict(stage=p,rows=len(rows),first=bottom,last=grid.top,initial=initial,
              sha256=filehash(path),points=POINTS,contributions=sums,
              coefficient_bound=limit,preparation_s=round(pre-clock,3),multiply_s=round(mul_stop-pre,3),
              total_s=round(perf_counter()-clock,3),peak_working_set_bytes=native_peak())
    receipt=directory/f"p{p}.json"
    partial=receipt.with_suffix(".partial.json")
    partial.write_text(json.dumps(meta,indent=2)+"\n",encoding="utf-8")
    partial.replace(receipt)
    print(json.dumps(meta),flush=True)

if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("directory",type=Path)
    ap.add_argument("labels",type=Path)
    ap.add_argument("stage",type=int)
    args=ap.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    run(args.directory,args.labels,args.stage)

