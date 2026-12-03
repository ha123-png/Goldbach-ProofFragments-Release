module

public import NearRootNonunitVaughanTypeI
public import NearRootVaughanTypeI
public import VaughanNativeLongCoeff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

open Filter Finset OAI.Problem337
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Goldbach.PrivateResearch

theorem eventually_fullVaughan_typeII_difference :
    ∀ᶠ n : ℕ in atTop, ∀ (q a : ℕ) (t : ℝ), 0 < q → q ≤ n → a.Coprime q →
      |t - (a : ℝ)/q| ≤ 1/(q : ℝ)^2 →
      Real.sqrt n / (1 + Real.log n)^8 ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt n →
      let I := Ioc 0 n
      let U := ⌊(n : ℝ)^(1/40 : ℝ)⌋₊
      let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
      let w := fun k : ℕ => RealPhase.phase (t*k)
      ‖Vaughan.weightedSum I w ArithmeticFunction.vonMangoldt -
        Vaughan.weightedSum I w (Vaughan.typeIICoefficient U * Vaughan.longPart V ArithmeticFunction.vonMangoldt)‖ ≤
          (n : ℝ)^(14/25 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_asymmetricNearRootVaughanTypeI] with n hn hEst
  intro q a t hq hqn ha hreal hLo hHi I U V w
  let A := Vaughan.weightedSum I w (Vaughan.shortPart V ArithmeticFunction.vonMangoldt)
  let B := Vaughan.weightedSum I w (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)
  let D := Vaughan.weightedSum I w (Vaughan.typeICoefficient U V * ζ)
  have hA₀ : ‖A‖ ≤ (V : ℝ) * Real.log V := Vaughan.norm_short_vonMangoldt_sum_le n V w
      (fun k _ => (RealPhase.norm_phase (t*k)).le)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hvnr : (V : ℝ) ≤ n := calc
    _ ≤ (n : ℝ) ^ (21/40 : ℝ) := Nat.floor_le (by positivity)
    _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    _ = _ := Real.rpow_one _
  have hv : 0 < (V : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow hn₁ (show (0 : ℝ) ≤ 21/40 by norm_num)
  have hA := hA₀.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hv hvnr) (Nat.cast_nonneg V))
  have hArc : |t - ((a : ℤ) : ℝ)/q| ≤ 1/(q : ℝ)^2 := by simpa using hreal
  have hB := VaughanHyperbolic.first_typeI_normalized_bound t a q hq ha.isCoprime hArc n U hn hqn
  have hD := VaughanHyperbolic.second_typeI_normalized_bound t a q hq ha.isCoprime hArc n U V hn hqn
  have hTotal := hEst q hLo hHi ‖B‖ ‖D‖ hB (by simpa only [Nat.cast_mul] using hD)
  have hId := Vaughan.weighted_identity I w U V
  rw [hId, add_sub_cancel_right]
  calc
    ‖A + B - D‖ ≤ ‖A + B‖ + ‖D‖ := norm_sub_le _ _
    _ ≤ ‖A‖ + ‖B‖ + ‖D‖ := add_le_add (norm_add_le A B) le_rfl
    _ ≤ _ := by linarith only [hA,hTotal]

end Goldbach.PrivateResearch
