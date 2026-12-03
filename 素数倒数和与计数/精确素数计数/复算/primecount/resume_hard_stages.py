"""Resume durable 24-bit arithmetic stages. Reuse only completed, hash-matched outputs."""
from pathlib import Path
import json
import subprocess
import sys
from time import sleep
from hard_compact_stages import filehash

STAGES=(97,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)

def available_commit():
    import ctypes
    class Memory(ctypes.Structure):
        _fields_=[("size",ctypes.c_uint32),("load",ctypes.c_uint32),("phys",ctypes.c_uint64),
                  ("free_phys",ctypes.c_uint64),("page",ctypes.c_uint64),("free_page",ctypes.c_uint64),
                  ("virtual",ctypes.c_uint64),("free_virtual",ctypes.c_uint64),("extra",ctypes.c_uint64)]
    stats=Memory()
    stats.size=ctypes.sizeof(stats)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stats)):
        raise OSError("GlobalMemoryStatusEx")
    return stats.free_page

if __name__=="__main__":
    out,labels=map(Path,sys.argv[1:])
    source=Path(__file__).resolve().parent/"hard_compact_stages.py"
    out.mkdir(exist_ok=True,parents=True)
    for p in STAGES:
        result=out/f"p{p}.json"
        data=out/f"p{p}.npy"
        if result.exists() and data.exists() and filehash(data)==json.loads(result.read_text())["sha256"]:
            print(f"reused stage {p}",flush=True)
            continue
        for attempt in range(4):
            while available_commit()<5*2**30:sleep(5)
            proc=subprocess.run([sys.executable,str(source),str(out),str(labels),str(p)])
            if proc.returncode==0:break
            print(f"stage {p} interrupted with status {proc.returncode}, retry {attempt+1}",flush=True)
            sleep(5)
        else:
            raise SystemExit(f"stage {p} still unresolved")

