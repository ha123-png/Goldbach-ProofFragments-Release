"""Replay the archived Lean modules in an existing pinned Lake environment."""
import argparse
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parent.parent
KITS = (
    "GoldbachCircleToolkit/FareySobolevKit.lean",
    "GoldbachCircleToolkit/FejerSamplingKit.lean",
)
QUADRATIC_SUPPORT = "Conjectures/QuadraticPrimes/QuadraticMangoldtExactSupport.lean"
TRANSFER_MODULES = {
    "素数相关与窗口/二次素数": (
        "QuadraticPrimeFejer.lean",
        "QuadraticPrimeFejerMangoldt.lean",
    ),
    "素数相关与窗口/固定素数间距": ("WindowLagTransfer.lean", "SecondDifferenceCoordinates.lean"),
    "方格与正方形装填/三点不共线": ("NonwrapWindowCount.lean", "ThreeRowCounterexample.lean"),
    "互素集合与调和和/互素窗口": ("WindowEnvelopeTransfer.lean",),
    "互素集合与调和和/两段调和和": ("PrimeWindow.lean",),
}


def compile_module(root, name, out, environment):
    artifact = (out / name).with_suffix(".olean")
    artifact.parent.mkdir(parents=True, exist_ok=True)
    print(f"Checking {root.name}/{name}", flush=True)
    subprocess.run(
        ["lean", "-R", str(root), "-o", str(artifact), str(root / name)],
        env=environment,
        check=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--toolkit-lean", type=Path, required=True)
    parser.add_argument("--goldbach-lean", type=Path)
    parser.add_argument("--applications", action="store_true")
    args = parser.parse_args()
    if args.applications and args.goldbach_lean is None:
        parser.error("--applications requires --goldbach-lean")

    out = args.out.resolve()
    roots = [str(out)]
    if os.environ.get("LEAN_PATH"):
        roots.append(os.environ["LEAN_PATH"])
    environment = dict(os.environ, LEAN_PATH=os.pathsep.join(roots))
    for module in KITS:
        compile_module(args.toolkit_lean.resolve(), module, out, environment)
    compile_module(HERE / "lean", "TeamFiniteFejerWindows.lean", out, environment)
    for module in ("WindowBoundary.lean", "FourierAudit.lean"):
        compile_module(HERE / "verification", module, out, environment)
    if args.applications:
        compile_module(args.goldbach_lean.resolve(), QUADRATIC_SUPPORT, out, environment)
        for topic_name, modules in TRANSFER_MODULES.items():
            for module in modules:
                compile_module(REPOSITORY / topic_name, module, out, environment)


if __name__ == "__main__":
    main()
