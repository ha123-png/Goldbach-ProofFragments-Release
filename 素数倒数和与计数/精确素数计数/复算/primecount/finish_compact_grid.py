"""Resume high-range channels, check arithmetic receipts, then compare every bucket."""
from pathlib import Path
from time import perf_counter,sleep
import json
import math
import subprocess
import sys

import numpy as np
from grid_interval_audit import audit_array,SLOPE,COST
from shared_count_grid import PackedGrid
from hard_compact_stages import A,X,POINTS,filehash,native_peak
from resume_hard_stages import STAGES,available_commit

def run(root,labels,result):
    source=Path(__file__).resolve().parent/"large_compact_stages.py"
    for key in ["big","2","3","4","5","pairs"]:
        receipt=("deg"+key) if key.isdecimal() else key
        data=root/("big-hist.u8" if key=="big" else f"{receipt}.npy")
        meta=root/f"{receipt}.json"
        if data.exists() and meta.exists() and json.loads(meta.read_text())["sha256"]==filehash(data):
            continue
        for attempt in range(4):
            while available_commit()<6*2**30:sleep(5)
            r=subprocess.run([sys.executable,str(source),str(root),str(labels),key])
            if r.returncode==0:break
            print(f"channel {key} interrupted, status {r.returncode}",flush=True)
            sleep(5)
        else:raise SystemExit(f"unresolved {key}")
    grid=PackedGrid(4194304,X,True,labels)
    first,top=grid.bucket(A),grid.bucket(X)
    twice=np.zeros(top-first+1,dtype=np.int64)
    baseline=2456
    summaries=[]
    for key in [*(f"p{p}" for p in STAGES),*(f"deg{d}" for d in (2,3,4,5)),"pairs"]:
        meta=json.loads((root/f"{key}.json").read_text())
        path=root/f"{key}.npy"
        if meta["sha256"]!=filehash(path) or (meta["first"],meta["last"])!=(first,top):
            raise ArithmeticError(f"stage receipt {key}")
        s=2 if key.startswith("p") and key!="pairs" else 1
        vals=np.load(path,mmap_mode="r")
        twice+=s*vals.astype(np.int64)
        baseline+=s*meta["initial"]
        summaries.append(meta)
    if baseline%2 or np.any(twice%2):raise ArithmeticError("nonintegral combined residual")
    residual=baseline//2+np.cumsum(twice//2)
    counts=[int(residual[grid.bucket(n)-first])+math.ceil(SLOPE*n-COST) for n in POINTS]
    import csv
    reference=Path(__file__).resolve().parent/"exact-grid-points.csv"
    with reference.open(encoding="ascii",newline="") as stream:
        direct={int(row["x"]):int(row["pi_bound"]) for row in csv.DictReader(stream) if int(row["side"])==-1}
    if [direct[n] for n in POINTS]!=counts:raise ArithmeticError("independent point computation")
    start=perf_counter()
    check=audit_array(grid,residual,A,X,1024)
    report=dict(density=4194304,cap=X//10001,covered=[A,X],points=POINTS,pi_lower=counts,
                bin_audit=check,comparison_s=round(perf_counter()-start,3),
                channel_seconds=sum(m["total_s"] for m in summaries),
                channel_peak_working_set_bytes=max(m["peak_working_set_bytes"] for m in summaries),
                aggregation_peak_working_set_bytes=native_peak(),channels=summaries)
    result.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({k:v for k,v in report.items() if k!="channels"}),flush=True)

if __name__=="__main__":
    root,labels,result=map(Path,sys.argv[1:])
    while not all((root/f"p{p}.json").exists() for p in STAGES):sleep(3)
    run(root,labels,result)

