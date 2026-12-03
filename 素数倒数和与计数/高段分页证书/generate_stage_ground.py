"""Emit independent numerical certificates for the Q21 staged residual."""
from __future__ import annotations

import argparse
from pathlib import Path
import re

GROUPS = (
    (11, 13, 17), (19, 23, 29), (31, 37, 41),
    (43, 47), (53, 59), (61, 67), (71, 73), (79, 83), (89, 97),
)
BLOCKS = 37
NS = "MertensQ21StageGround"


def identifier(name: str) -> str:
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", name):
        raise argparse.ArgumentTypeError("Expected a Lean identifier or qualified identifier")
    return name


def group_text(group: tuple[int, ...]) -> str:
    return "[" + ",".join(map(str, group)) + "]"


def input_source() -> str:
    return f"""import Q21CachedWhole
import Q21StagePacketMemo

namespace {NS}

noncomputable abbrev rows := MertensHalfCachedWhole.wholeRows

theorem rows_fit : MertensQ21StageFinish.RowsFit rows := by
  intro s hs
  simpa only [MertensQ21Physical.physicalLength, Nat.mul_zero, Nat.zero_add, Nat.reduceMul]
    using MertensHalfCachedWhole.wholeRows_sound.2 s hs

end {NS}
"""


def packet_module(i: int) -> str:
    return f"Q21StagePacket{i:02d}"


def packet_source(i: int) -> str:
    p = group_text(GROUPS[i])
    return f"""import Q21StagePacketInput

namespace {NS}

open MertensQ21StagePacketMemo MertensQ21StagedHard

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def p{i} : PacketMemo (groupPayload {p} rows) :=
  rememberPacket (groupPayload {p} rows)

#print axioms p{i}

end {NS}
"""


def packets_source() -> str:
    imports = "\n".join(f"import {packet_module(i)}" for i in range(len(GROUPS)))
    atoms = ",".join(f"p{i}.value" for i in range(len(GROUPS)))
    facts = ",".join(f"p{i}.sound" for i in range(len(GROUPS)))
    return f"""{imports}

namespace {NS}

open MertensQ21StageMass MertensQ21StageFinish

noncomputable def values : List Summary := [{atoms}]

theorem values_eq : values = packets rows := by
  unfold values
  rw [{facts}]
  rfl

end {NS}
"""


def bridge_source(module: str, word: str, proof: str) -> str:
    return f"""import Q21StagePackets
import {module}

namespace {NS}

open MertensQ21StageFinish MertensPackedReciprocal MertensHalfMesh

noncomputable abbrev baselineWord : Nat := {word}

theorem baseline_exact :
    baselineWord = pack 64 wordCount (fun i => (baseAt (first+i)).toNat) :=
  {proof}

end {NS}
"""


def gate_name(i: int) -> str:
    return f"gate{i:02d}"


def gate_module(i: int) -> str:
    return f"Q21StageGate{i:02d}"


def gate_source(i: int) -> str:
    return f"""import Q21StageGroundInput

namespace {NS}

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem {gate_name(i)} : MertensQ21StageFinish.localCheck {i} baselineWord values = true := by
  decide +kernel

end {NS}
"""


def decision_source() -> str:
    imports = "\n".join(f"import {gate_module(i)}" for i in range(BLOCKS))
    cases = "\n".join(f"  | {i}, _ => {gate_name(i)}" for i in range(BLOCKS))
    return f"""{imports}

namespace {NS}

open MertensQ21StageFinish

theorem checked : (b : Nat) → b < 37 → localCheck b baselineWord values = true
{cases}
  | k+37, hk => by omega

end {NS}

namespace MertensHalfMesh

open {NS}
open MertensQ21StageFinish (localCheck)

noncomputable def wholeCheck : Bool :=
  (List.range 37).all (fun b => localCheck b baselineWord values)

theorem wholeCheck_ok : wholeCheck = true :=
  List.all_eq_true.mpr (fun b hb => checked b (List.mem_range.mp hb))

theorem count_of_check (hc : wholeCheck = true) (n : Nat)
    (hl : 100000692368 < n) (hu : n ≤ 10^12) : Count1914 n :=
  MertensQ21StageFinish.count_of_staged rows_fit values_eq baseline_exact
    (fun b hb => List.all_eq_true.mp hc b (List.mem_range.mpr hb)) n hl hu

end MertensHalfMesh

#print axioms MertensHalfMesh.wholeCheck_ok
#print axioms MertensHalfMesh.count_of_check
"""


def sources(stage: str, module: str, word: str, proof: str) -> dict[str, str]:
    result = {"Q21StagePacketInput": input_source()}
    for i in range(1 if stage == "first" else len(GROUPS)):
        result[packet_module(i)] = packet_source(i)
    if stage == "first":
        return result
    result["Q21StagePackets"] = packets_source()
    if stage == "packets":
        return result
    result["Q21StageGroundInput"] = bridge_source(module, word, proof)
    result.update((gate_module(i), gate_source(i)) for i in range(BLOCKS))
    result["Q21StagedDecision"] = decision_source()
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--stage", choices=("first", "packets", "all"), required=True)
    parser.add_argument("--baseline-module", type=identifier, default="Q21StageBaselineGround")
    parser.add_argument("--baseline-word", type=identifier, default="MertensQ21StageBaselineGround.baseTop")
    parser.add_argument("--baseline-proof", type=identifier, default="MertensQ21StageBaselineGround.baseTop_sound")
    args = parser.parse_args()
    outputs = sources(args.stage, args.baseline_module, args.baseline_word, args.baseline_proof)
    args.out.mkdir(parents=True, exist_ok=True)
    for name, source in outputs.items():
        path = args.out / f"{name}.lean"
        data = source.encode("utf-8")
        if path.exists() and path.read_bytes() != data:
            raise FileExistsError(f"Different source already exists at {path}")
    for name, source in outputs.items():
        path = args.out / f"{name}.lean"
        if not path.exists():
            path.write_bytes(source.encode("utf-8"))
    print(f"{len(outputs)} modules; {sum(len(s.encode('utf-8')) for s in outputs.values())} source bytes")


if __name__ == "__main__":
    main()
