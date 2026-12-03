from __future__ import annotations

import argparse
import csv
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ARCHIVE = Path(__file__).resolve().parent
LEAN_VERSION = "leanprover/lean4:v4.36.0"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
BASE = "a4b7a9c970f9e74661f8690f8da99e9a6ac116bb"

def plan(target):
    with (ARCHIVE / "IMPORTS.tsv").open(encoding="utf-8", newline="") as source:
        graph = {row["module"]: row for row in csv.DictReader(source, delimiter="\t")}
    if target not in graph:
        raise SystemExit(f"Unknown archive module: {target}")
    order, visited, visiting, external = [], set(), set(), set()

    def visit(name):
        if name in visited:
            return
        if name in visiting:
            raise ValueError(f"Import cycle at {name}")
        visiting.add(name)
        row = graph[name]
        for dependency in row["archive_imports"].split():
            visit(dependency)
        external.update(d for d in row["upstream_imports"].split() if d.startswith("Conjectures."))
        visiting.remove(name)
        visited.add(name)
        order.append(name)

    visit(target)
    return order, sorted(external)

def support_files():
    with (ARCHIVE / "SUPPORT.tsv").open(encoding="utf-8", newline="") as source:
        return {row["module"]: row for row in csv.DictReader(source, delimiter="\t")}


def resolve_inputs(order, support_dir):
    support = support_files()
    inputs, unavailable = {}, []
    for name in order:
        if name in support:
            path = support_dir / f"{name}.lean" if support_dir is not None else None
            if path is None or not path.is_file():
                unavailable.append(f"  {name}: missing")
                continue
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            if digest != support[name]["expected_sha256"]:
                unavailable.append(f"  {name}: SHA-256 mismatch")
                continue
        else:
            path = ARCHIVE / "lean" / f"{name}.lean"
            if not path.is_file():
                raise SystemExit(f"Release index references an absent source: {name}")
        inputs[name] = path.resolve()
    if unavailable:
        detail = "\n".join(unavailable)
        raise SystemExit(f"Missing or mismatched sources (see SUPPORT.tsv):\n{detail}\n"
                         "Use --support-dir with matching originals for this target.")
    return inputs


def compile_modules(order, project, output, support_dir):
    inputs = resolve_inputs(order, support_dir)
    project = project.resolve()
    output = output.resolve()
    if (project / "lean-toolchain").read_text().strip() != LEAN_VERSION:
        raise SystemExit("Unexpected Lean toolchain")
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    if not any(p.get("name") == "mathlib" and p.get("rev") == MATHLIB_REV for p in manifest["packages"]):
        raise SystemExit("Unexpected Mathlib revision")
    revision = subprocess.check_output(
        ["git", "--no-optional-locks", "rev-parse", "HEAD"], cwd=project, text=True,
    ).strip()
    if revision != BASE:
        raise SystemExit("Unexpected goldbach-proofs revision")

    # Ask Lake for its environment so the same process can also find native libraries.
    output.mkdir(parents=True, exist_ok=True)
    child = (
        "import os,subprocess,sys;"
        "os.environ['LEAN_PATH']=sys.argv[1]+os.pathsep+os.environ.get('LEAN_PATH','');"
        "sys.exit(subprocess.call(sys.argv[2:]))"
    )
    for name in order:
        print(f"Building {name}", flush=True)
        subprocess.run([
            "lake", "env", sys.executable, "-c", child, str(output),
            "lean", "-j", "1", "-M", "4096", "-DmaxHeartbeats=4000000",
            "-DmaxRecDepth=4096", f"--root={inputs[name].parent}", "-o",
            str(output / f"{name}.olean"), str(inputs[name]),
        ], cwd=project, check=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="List local Lean dependencies in build order, or compile in a prepared upstream checkout.")
    parser.add_argument("module")
    parser.add_argument("--project", type=Path, help="Directory containing the prepared upstream lakefile and lean-toolchain")
    parser.add_argument("--output", type=Path, help="Independent directory for compiled fragments")
    parser.add_argument("--support-dir", type=Path, help="Directory of prerequisite .lean files, named by module and matched against SUPPORT.tsv")
    args = parser.parse_args()
    if (args.project is None) != (args.output is None):
        parser.error("--project and --output are used together")
    modules, upstream = plan(args.module)
    if args.project is None:
        print("Upstream project modules")
        print("\n".join(upstream))
        print("\nPrerequisites absent from this release (see SUPPORT.tsv)")
        prerequisites = support_files()
        print("\n".join(m for m in modules if m in prerequisites))
        print("\nAll fragment and prerequisite modules in dependency order")
        print("\n".join(modules))
    else:
        compile_modules(modules, args.project, args.output, args.support_dir)

