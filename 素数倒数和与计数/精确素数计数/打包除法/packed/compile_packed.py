"""Compile the packed arithmetic modules without loading Mathlib."""

import os
import subprocess
import sys
from time import perf_counter

from benchmark_packed import CHECKOUT, STUDY


def main(modules):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(STUDY), env.get("LEAN_PATH"))))
    for module in modules:
        source = STUDY / f"{module}.lean"
        artifact = STUDY / f"{module}.olean"
        start = perf_counter()
        result = subprocess.run(["lean", "-j1", "-R", str(STUDY), "-o", str(artifact), str(source)],
                                cwd=CHECKOUT, env=env, capture_output=True, text=True,
                                encoding="utf-8", errors="replace", timeout=60)
        report = f"module={module} seconds={perf_counter() - start:.3f} exit={result.returncode}\n"
        report += result.stdout + result.stderr
        (STUDY / f"{module}.verify.log").write_text(report, encoding="utf-8")
        print(report, end="", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)


if __name__ == "__main__":
    main(sys.argv[1:] or ["PackedReciprocal", "PackedGuard"])
