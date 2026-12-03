"""Measure the shared LMO histograms at real endpoints, using a reduced odd sieve only."""
import argparse
from fractions import Fraction
import ctypes
import json
import math
from pathlib import Path
import sys
from time import perf_counter

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1] / "外置编译缓存/round3/primecount/python-libs"))
from gmpy2 import f_mod_2exp, mpz


class PackedGrid:
    """64-bit nonnegative coefficients with a common integer origin and upper truncation."""
    def __init__(self, density, ceiling, rational, label_file=None):
        self.density = density
        self.step = math.log1p(1/density) if rational else 1/density
        self.labels = np.memmap(label_file,dtype='<u4',mode='r') if label_file else None
        self.anchors = {}
        self.top = self.bucket(ceiling)

    def bucket(self, n):
        if self.labels is not None:
            if n%2 and n//2<len(self.labels):
                return int(self.labels[n//2])
            if n not in self.anchors:
                from integer_grid_slabs import edge
                self.anchors[n]=edge(self.density,n)[0]
            return self.anchors[n]
        return int(math.log(n)/self.step)

    def indices(self,odd):
        if self.labels is not None:
            return self.labels[odd//2].astype(np.int64)
        return (np.log(odd)/self.step).astype(np.int64)

    def last_through(self,k,cap):
        if k<0:
            return 0
        if self.labels is not None:
            count=int(np.searchsorted(self.labels[:(cap+1)//2],np.uint32(k),side='right'))
            return max(0,2*count-1)
        if k>=self.bucket(cap):
            return cap
        n=min(cap,math.floor(math.exp((k+1)*self.step)))
        while n and self.bucket(n)>k:
            n-=1
        while n<cap and self.bucket(n+1)<=k:
            n+=1
        return n

    def truncate(self, base, word):
        if not word or base > self.top:
            return (0, mpz(0))
        bits = 64 * (self.top - base + 1)
        return (base, f_mod_2exp(word,bits) if word.bit_length() > bits else word)

    def centered_word(self, word, bits):
        if word.bit_length() < bits:
            return word
        rem = f_mod_2exp(word,bits)
        return rem-(mpz(1)<<bits) if rem.bit_test(bits-1) else rem

    def signed_add(self,left,right,shift=0,sign=1):
        a,u=left
        b,v=right
        b+=shift
        if not v or b>self.top:
            return left
        if not u:
            return b,self.centered_word(sign*v,64*(self.top-b+1))
        low=min(a,b)
        value=(u << (64*(a-low)))+sign*(v << (64*(b-low)))
        return low,self.centered_word(value,64*(self.top-low+1))

    def signed_mul(self,left,right):
        a,u=left
        b,v=right
        if not u or not v or a+b>self.top:
            return 0,mpz(0)
        bits=64*(self.top-a-b+1)
        return a+b,self.centered_word(self.centered_word(u,bits)*self.centered_word(v,bits),bits)

    def signed_prefix(self,packed,k):
        base,w=packed
        if not w or k<base:
            return 0
        low=self.centered_word(w,64*(k-base+1))
        radix_minus_one=2**64-1
        residue=int(low % radix_minus_one)
        return residue if 2*residue<radix_minus_one else residue-radix_minus_one

    def add(self, left, right, sign=1):
        a, u = left
        b, v = right
        if not v:
            return left
        if not u and sign == 1:
            return right
        low = min(a, b)
        word = (u << (64*(a-low))) + sign*(v << (64*(b-low)))
        if word < 0:
            raise ArithmeticError("negative compressed multiplicity")
        return self.truncate(low, word)

    def mul(self, left, right):
        a, u = left
        b, v = right
        if not u or not v or a+b > self.top:
            return (0, mpz(0))
        bits = 64*(self.top-a-b+1)
        if u.bit_length() > bits:
            u=f_mod_2exp(u,bits)
        if v.bit_length() > bits:
            v=f_mod_2exp(v,bits)
        return self.truncate(a+b, u*v)

    def divide(self, packed, d):
        base, value = packed
        quo, rem = divmod(value, d)
        if rem:
            raise ArithmeticError("inhomogeneous coefficient division")
        return (base, quo)

    def bins(self, base, arr):
        upto = max(0, self.top-base+1)
        return self.truncate(base, mpz.from_bytes(np.asarray(arr[:upto],dtype="<u8").tobytes(), "little"))

    def atoms(self, indices):
        indices = np.asarray(indices, dtype=np.int64)
        indices = indices[indices <= self.top]
        if len(indices) == 0:
            return 0, mpz(0)
        base = int(indices.min())
        if len(indices)<5000 and int(indices.max())-base>100000:
            keys,weights=np.unique(indices,return_counts=True)
            def build(lo,hi):
                if hi-lo==1:
                    return mpz(int(weights[lo]))
                mid=(lo+hi)//2
                return build(lo,mid)+(build(mid,hi)<<(64*int(keys[mid]-keys[lo])))
            return base,build(0,len(keys))
        return self.bins(base, np.bincount(indices-base))

    def prefix(self, packed, k):
        base, word = packed
        if k < base or not word:
            return 0
        size = (word.bit_length()+63)//64
        data = np.frombuffer(word.to_bytes(8*size,"little"), dtype="<u8")
        return int(data[:k-base+1].sum(dtype=np.uint64))


def sieve(cap):
    # Zero denotes an odd prime or one. Reverse marking retains the least prime factor.
    root = math.isqrt(cap)
    small = bytearray([1])*(root+1)
    small[:2] = bytes(2)
    for p in range(2,math.isqrt(root)+1):
        if small[p]:
            small[p*p::p] = bytes((root-p*p)//p+1)
    lpf = np.zeros((cap+1)//2,dtype=np.uint16)
    for p in reversed(range(3,root+1,2)):
        if small[p]:
            lpf[(p*p)//2::p] = p
    return lpf


def rough_histogram(grid, lpf, cap, stage, through=0):
    start = 10001 if stage is None else 1
    split=max(start//2,(through+1)//2)
    def mask(least,odds):
        return (least == 0) if stage is None else (
            ((least == 0) | (least >= stage)) & ((odds == 1) | (odds >= stage)))
    mass=0
    for i in range(start//2,split,131072):
        end=min(i+131072,split)
        odds=2*np.arange(i,end,dtype=np.int64)+1
        mass+=int(np.count_nonzero(mask(lpf[i:end],odds)))
    if split>=len(lpf):
        return mass,(0,mpz(0))
    base = grid.bucket(2*split+1)
    out = np.zeros(grid.bucket(cap)-base+1,dtype=np.uint64)
    for i in range(split,len(lpf),131072):
        least = lpf[i:i+131072]
        odds = 2*np.arange(i,i+len(least),dtype=np.int64)+1
        valid = mask(least,odds)
        vals = odds[valid]
        if len(vals):
            idx = grid.indices(vals)-base
            bottom = int(idx[0])
            hist = np.bincount(idx-bottom)
            out[bottom:bottom+len(hist)] += hist.astype(np.uint64)
    return mass,grid.bins(base, out)


def affine_wheel(y, primes):
    period = 210
    wheel = [0]
    for a in range(1,period+1):
        wheel.append(wheel[-1]+(math.gcd(a,period)==1))
    mass = wheel[-1]
    errors = [period*w-mass*i for i,w in enumerate(wheel)]
    mu, least = [0]*(y+1), [y+1]*(y+1)
    mu[1] = 1
    for p in reversed(primes):
        for m in range(p,y+1,p):
            least[m]=p
    for m in range(2,y+1):
        p = least[m]
        mu[m] = 0 if (m//p)%p==0 else -mu[m//p]
    rows = [(m,mu[m]) for m in range(1,y+1) if mu[m] and least[m]>7]
    slope = sum(Fraction(w*mass,period*m) for m,w in rows)
    low,high = min(errors)-mass,max(errors)
    lower = Fraction(sum(low if w>0 else -high for _,w in rows),period)
    upper = Fraction(sum(high if w>0 else -low for _,w in rows),period)
    return least,mu,slope,lower,upper


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--density",type=int,required=True)
    parser.add_argument("--rational",action="store_true")
    parser.add_argument("--labels",type=Path)
    parser.add_argument("--audit-bins",type=int,metavar='MACRO_WIDTH')
    parser.add_argument("--lower-only",action="store_true")
    parser.add_argument("--saturate",action="store_true")
    parser.add_argument("--window",action="store_true")
    parser.add_argument("--endpoints",type=int,nargs="+",
        default=[110486372351,717162635263,717163315199])
    args = parser.parse_args()
    y, t = 10000, 100
    xmax = max(args.endpoints)
    if not (min(args.endpoints)>=10**11 and xmax <=10**12):
        raise ValueError("outside fixed decomposition")
    begin = perf_counter()
    if args.labels and not args.rational:
        raise ValueError('exact rational labels require --rational')
    if args.audit_bins and not (args.labels and args.window and args.lower_only):
        raise ValueError('macro comparison needs exact labels and the windowed signed word')
    grid = PackedGrid(args.density,xmax,args.rational,args.labels)
    cap = xmax//(y+1)
    lpf = sieve(cap)
    primes = [2]+[p for p in range(3,y+1,2) if lpf[p//2]==0]
    small = np.array([p for p in primes if p>t])
    # Worst possible coefficient and prefix totals in 64-bit lanes.
    assert 5*len(small)**5 < 2**64
    assert cap*len(small)**3 < 2**64 and cap**2 < 2**64
    least,mu,slope,lower,upper = affine_wheel(y,primes)
    low = [len(primes)-1+math.ceil(slope*x+lower) for x in args.endpoints]
    high = [len(primes)-1+math.floor(slope*x+upper) for x in args.endpoints]
    contributions = {}
    net = (0,mpz(0))
    kmin=grid.bucket(min(args.endpoints))
    low_constant=0
    saturated_mass=0
    if args.saturate and not args.lower_only:
        raise ValueError("saturate requires the shared signed prefix")
    if args.window and not args.lower_only:
        raise ValueError("window requires the shared signed prefix")
    def add_net(packed,shift=0,sign=1):
        nonlocal net,low_constant
        base,word=packed
        base+=shift
        if args.window and base<kmin and word:
            width=64*(kmin-base)
            early=grid.centered_word(word,width)
            low_constant+=sign*grid.signed_prefix((base,early),kmin-1)
            word=(word-early)>>width
            base=kmin
        net=grid.signed_add(net,(base,word),0,sign)
    def collect(name, word, pad, sign):
        if args.lower_only:
            add_net(word,pad if sign>0 else 0,sign)
            return
        observed = []
        for i,x in enumerate(args.endpoints):
            k = grid.bucket(x)
            a,b = grid.prefix(word,k-pad), grid.prefix(word,k)
            low[i] += a if sign>0 else -b
            high[i] += b if sign>0 else -a
            observed.append([a,b])
        contributions[name] = observed

    for p in (p for p in primes if 7<p<=t):
        through=grid.last_through(kmin-grid.bucket(y*p)-2,cap) if args.saturate else 0
        prior,rough = rough_histogram(grid,lpf,cap,p,through)
        signed_stage=(0,mpz(0))
        total_stage=0
        for weight in (1,-1):
            d = [grid.bucket(p*m) for m in range(y//p+1,y+1)
                 if least[m]>p and mu[m]==-weight]
            atom=grid.atoms(d)
            total_stage+=weight*len(d)
            if args.lower_only:
                signed_stage=grid.signed_add(signed_stage,atom,2 if weight>0 else 0,weight)
            else:
                collect(f"rough_{p}_{weight}", grid.mul(atom,rough),2,weight)
        if args.lower_only:
            add_net(grid.signed_mul(signed_stage,rough))
            saturated_mass+=total_stage*prior
            low=[v+total_stage*prior for v in low]

    _,large = rough_histogram(grid,lpf,cap,None)
    smallbins = grid.indices(small)
    first_power=grid.atoms(smallbins)
    homogeneous = [(0,mpz(1)),first_power]
    for j in range(2,6):
        marked = grid.mul(homogeneous[j-1],first_power)
        total = marked
        for d in range(2,j+1):
            total = grid.add(total,grid.mul(homogeneous[j-d],grid.atoms(d*smallbins)))
        hj = grid.divide(total,j)
        homogeneous.append(hj)
        distinct = grid.add(marked,hj,-1)
        collect(f"small_{j}",distinct,j,1)
        if j<=3:
            collect(f"mixed_{j}",grid.mul(distinct,large),j+1,1)

    # The diagonal of the two-prime convolution uses twice each prime's own bucket.
    cut = math.isqrt(xmax)+3
    ps = 2*np.flatnonzero(lpf[:(cut+1)//2]==0)+1
    diag = grid.atoms(2*grid.indices(ps[ps>y]))
    # A prime just above sqrt(xmax) can still fall into the final *upper* bin.
    # Include that fringe before dividing the even diagonal coefficients.
    hi = (grid.last_through(grid.top//2,cap) if args.labels else
          min(cap,math.ceil(math.exp((grid.top/2+2)*grid.step))))
    if hi>=cut:
        ps = 2*np.flatnonzero(lpf[:(hi+1)//2]==0)+1
        diag = grid.atoms(2*grid.indices(ps[ps>y]))
    pairs = grid.divide(grid.add(grid.mul(large,large),diag),2)
    collect("semiprimes",pairs,2,-1)
    if args.lower_only:
        # All expanded signed coefficients together have this total variation bound.
        total_variation=21*y*cap+sum(len(small)**j for j in range(2,6))
        total_variation+=cap*(len(small)**2+len(small)**3)+cap**2
        assert 2*total_variation < 2**64-1
        low=[b+low_constant+grid.signed_prefix(net,grid.bucket(x)) for b,x in zip(low,args.endpoints)]
        high=None
    audit=None
    if args.audit_bins:
        from grid_interval_audit import audit_band
        audit=audit_band(grid,net,low_constant+saturated_mass+len(primes)-1,
                         min(args.endpoints),xmax,args.audit_bins)
    peak = None
    if sys.platform=="win32":
        from ctypes import wintypes
        class Counters(ctypes.Structure):
            _fields_=[("size",wintypes.DWORD),("faults",wintypes.DWORD),
                      ("peak_rss",ctypes.c_size_t),("rest",ctypes.c_size_t*7)]
        stats=Counters()
        stats.size=ctypes.sizeof(stats)
        win=ctypes.WinDLL("psapi").GetProcessMemoryInfo
        win.argtypes=[wintypes.HANDLE,ctypes.POINTER(Counters),wintypes.DWORD]
        if win(wintypes.HANDLE(-1),ctypes.byref(stats),stats.size):
            peak=stats.peak_rss
    report = dict(density=args.density, grid="1+1/Q" if args.rational else "exp(1/Q)",
        endpoints=args.endpoints, lower=low, upper=high,peak_working_set_bytes=peak,
        signed_prefix=args.lower_only,saturated_low_bins=args.saturate,window=args.window,
        reduced_sieve_cap=cap,elapsed_seconds=round(perf_counter()-begin,3),
        totals=contributions, bin_audit=audit, interpretation=("all bucket labels and coefficients from integer arithmetic" if args.labels else "floating logs for bucket selection; integer coefficients"))
    print(json.dumps(report,indent=1))

if __name__=="__main__":
    main()
