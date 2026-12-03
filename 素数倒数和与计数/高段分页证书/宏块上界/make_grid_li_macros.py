"""Reproduce and emit the high grid's exact Li coefficient certificates."""

from argparse import ArgumentParser
from pathlib import Path
import sys


WHEEL = Path(__file__).resolve().parent
replay = WHEEL.parents[1] / "精确素数计数" / "复算"
sys.path[:0] = [str(replay / "wheel"), str(replay / "primecount")]
from grid_li_probe import BUCKET_DENSITY, BUCKET_SPAN, START, macro_codes
from integer_grid_slabs import SCALE, bounds

HIGH_FIRST = 106235202
HIGH_PAST = 115892917
MACRO_COUNT = 9432
PAGE_SIZE = 128
INTERCEPT_BITS = 43
LANE_BITS = 64


def coefficient(index):
    left = HIGH_FIRST + BUCKET_SPAN * index
    right = min(left + BUCKET_SPAN, HIGH_PAST)
    lo_l, hi_l = bounds(BUCKET_DENSITY, left)
    _, hi_r = bounds(BUCKET_DENSITY, right)
    a = max(START, lo_l // SCALE)
    A = (hi_l + SCALE - 1) // SCALE
    B = (hi_r + SCALE - 1) // SCALE
    I, J = macro_codes(a, A, B, right - left)
    if not 0 <= I < 2**INTERCEPT_BITS or not 0 <= J < 2**(LANE_BITS - INTERCEPT_BITS):
        raise ArithmeticError((index, I, J))
    return I, J


def page_words(count):
    coefficients = [coefficient(index) for index in range(count)]
    for first in range(0, count, PAGE_SIZE):
        word = 0
        for I, J in reversed(coefficients[first:first + PAGE_SIZE]):
            word = (word << LANE_BITS) + I + (J << INTERCEPT_BITS)
        yield word


HEADER = """import GridLiMacro
import GlobalGridRealEdges

namespace MertensPiPsi

open MertensGridEdges

def highMacroLiCodes (t : ℕ) : ℤ × ℤ :=
  let k := 106235202 + 1024 * t
  let h := min 1024 (115892917 - k)
  let scale := density * precision
  let z := power scale ⟨scale + precision, scale + precision⟩ 27 k
  let stop := power scale ⟨scale + precision, scale + precision⟩ 27 (k + h)
  let a := max gridLiStart (z.lo / scale)
  let A := (z.hi + scale - 1) / scale
  let B := (stop.hi + scale - 1) / scale
  let s : ℚ := (48 * 337605982925523258) / (210 * (18446744073709551616 : ℚ))
  let E : ℚ := 117501 / 35
  gridLiAffineShiftedCodes a (min B gridLiEnd) A B h s E

"""
NAMESPACE = "\nnamespace MertensPiPsi\n\n"
END = "end MertensPiPsi\n"

STRICT_BODY = """open Finset

private def fastLiUpper (a lower : ℕ) : ℕ :=
  (∑ k ∈ range 16, (a * k.factorial * gridLogScale ^ (k + 1)) / lower ^ (k + 1)) + 71

private def fastCodesAt (a b A B h : ℕ) (s error : ℚ) : ℤ × ℤ :=
  staticWithNat (fun lower =>
    let invLog : ℚ := (gridLogScale : ℚ) / lower
    let intercept : ℚ := (fastLiUpper a lower : ℚ) - gridAllowanceLower a b +
      ((A : ℚ) - a) * invLog - s * A
    let slope : ℚ := (invLog - s) * ((B : ℚ) - A) / h
    ceilAffine256 (intercept + error) slope) (gridLogLower a)

private theorem fastCodesAt_eq (a b A B h : ℕ) (s error : ℚ) :
    fastCodesAt a b A B h s error = gridLiAffineShiftedCodes a b A B h s error := by
  rw [fastCodesAt, staticWithNat_eq]
  rfl

private def fastCodes (t : ℕ) : ℤ × ℤ :=
  let k := 106235202 + 1024 * t
  let h := min 1024 (115892917 - k)
  let scale := density * precision
  let base : Box := ⟨scale + precision, scale + precision⟩
  staticWithBox (fun z =>
    staticWithBox (fun stop =>
      staticWithNat (fun a =>
        staticWithNat (fun A =>
          staticWithNat (fun B =>
            let s : ℚ := (48 * 337605982925523258) / (210 * (18446744073709551616 : ℚ))
            let E : ℚ := 117501 / 35
            fastCodesAt a (min B gridLiEnd) A B h s E)
          ((stop.hi + scale - 1) / scale))
        ((z.hi + scale - 1) / scale))
      (max gridLiStart (z.lo / scale)))
    (staticPower scale base 27 (k + h)))
  (staticPower scale base 27 k)

private theorem fastCodes_eq (t : ℕ) : fastCodes t = highMacroLiCodes t := by
  simp only [fastCodes, highMacroLiCodes, staticWithBox_eq, staticWithNat_eq, staticPower_eq,
    fastCodesAt_eq]

"""


def make_data(count, pages, strict=False):
    header = HEADER
    if strict:
        header = header.replace("import GlobalGridRealEdges\n",
                                "import GlobalGridRealEdges\nimport GridStaticRange\n")
    lines = [header, STRICT_BODY if strict else "", "def highMacroLiWord : ℕ → ℕ\n",
             *(f"  | {p} => {word:#x}\n" for p, word in enumerate(pages)),
             "  | _ => 0\n\n"]
    lines.append(f"""def highMacroLiRecord (page slot : ℕ) : ℤ × ℤ :=
  let lane := (highMacroLiWord page >>> ({LANE_BITS} * slot)) % 2 ^ {LANE_BITS}
  ((lane % 2 ^ {INTERCEPT_BITS} : ℕ), (lane >>> {INTERCEPT_BITS} : ℕ))

def certifiedMacroLiCodes (t : ℕ) : ℤ × ℤ :=
  highMacroLiRecord (t / {PAGE_SIZE}) (t % {PAGE_SIZE})

def certifiedMacroLiUpper128 (t : ℕ) : ℤ × ℤ :=
  let codes := certifiedMacroLiCodes t
  ((codes.1 + 127) / 128, (codes.2 + 127) / 128)

def highMacroLiPageCheck (page : ℕ) : Bool :=
  (List.range (min {PAGE_SIZE} ({count} - {PAGE_SIZE} * page))).all fun slot =>
    decide (highMacroLiRecord page slot = {"fastCodes" if strict else "highMacroLiCodes"} ({PAGE_SIZE} * page + slot))

""")
    return "".join(lines)


def make_page(page):
    return f"""set_option maxRecDepth 12000 in
set_option profiler true in
theorem high_macro_li_page_{page} : highMacroLiPageCheck {page} = true := by
  decide +kernel

"""


def make_finish(count, pages, strict=False):
    lines = []
    lines.append(f"""private theorem checked_macro_li_page (page : ℕ) (hp : page < {len(pages)}) :
    highMacroLiPageCheck page = true := by
  interval_cases page
""")
    lines.extend(f"  · exact high_macro_li_page_{p}\n" for p in range(len(pages)))
    lines.append(f"""
theorem certified_macro_li_codes (t : ℕ) (ht : t < {count}) :
    certifiedMacroLiCodes t = highMacroLiCodes t := by
  have hb : t / {PAGE_SIZE} < {len(pages)} := by omega
  have hi : t % {PAGE_SIZE} < min {PAGE_SIZE} ({count} - {PAGE_SIZE} * (t / {PAGE_SIZE})) := by omega
  have hsum : {PAGE_SIZE} * (t / {PAGE_SIZE}) + t % {PAGE_SIZE} = t := by omega
  have hc := checked_macro_li_page (t / {PAGE_SIZE}) hb
  unfold highMacroLiPageCheck at hc
  have hh := of_decide_eq_true (List.all_eq_true.mp hc _ (List.mem_range.mpr hi))
  simpa only [certifiedMacroLiCodes, hsum{", fastCodes_eq" if strict else ""}] using hh

theorem certified_macro_li_upper128 (t : ℕ) (ht : t < {count}) :
    certifiedMacroLiUpper128 t =
      (((highMacroLiCodes t).1 + 127) / 128, ((highMacroLiCodes t).2 + 127) / 128) := by
  rw [certifiedMacroLiUpper128, certified_macro_li_codes t ht]

#print axioms certified_macro_li_codes
#print axioms certified_macro_li_upper128

""")
    return "".join(lines)


def write_source(target, source):
    if not target.exists() or target.read_text(encoding="utf-8") != source:
        target.write_text(source, encoding="utf-8", newline="\n")


def write_split(directory, count, pages, pages_per_module):
    directory.mkdir(parents=True, exist_ok=True)
    write_source(directory / "GridLiMacroData.lean", make_data(count, pages) + END)
    imports = []
    for first in range(0, len(pages), pages_per_module):
        past = min(first + pages_per_module, len(pages))
        module = f"GridLiMacroPages{first:02d}To{past - 1:02d}"
        imports.append(f"import {module}\n")
        write_source(directory / (module + ".lean"), "import GridLiMacroData\n" + NAMESPACE +
                     "".join(make_page(page) for page in range(first, past)) + END)
    write_source(directory / "GridLiMacroAll.lean",
                 "".join(imports) + NAMESPACE + make_finish(count, pages) + END)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", nargs="?", type=int, default=MACRO_COUNT)
    parser.add_argument("--split", type=Path)
    parser.add_argument("--pages-per-module", type=int, default=4)
    parser.add_argument("--strict", action="store_true", help="Use strict arithmetic in the monolithic source")
    args = parser.parse_args()
    count = args.count
    if not 0 < count <= MACRO_COUNT:
        raise SystemExit("The pilot count must be between 1 and 9432.")
    if not 1 <= args.pages_per_module <= 8:
        raise SystemExit("Each module should cover one to eight pages.")
    if args.strict and args.split is not None:
        parser.error("--strict is only needed for the monolithic source")
    pages = list(page_words(count))
    target = WHEEL / ("GridLiMacroAll.lean" if count == MACRO_COUNT else "GridLiMacroPilot.lean")
    if args.split is None:
        write_source(target, make_data(count, pages, args.strict) +
                     "".join(make_page(page) for page in range(len(pages))) +
                     make_finish(count, pages, args.strict) + END)
    else:
        write_split(args.split, count, pages, args.pages_per_module)
