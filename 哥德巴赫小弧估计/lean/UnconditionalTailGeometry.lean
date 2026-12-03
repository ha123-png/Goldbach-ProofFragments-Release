import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

/-- Rounding the outer height upward preserves the full standard arc width. -/
theorem standard_radius_le_rounded_height {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    1 / ((q : ℝ) * Real.sqrt n) ≤ ((n.sqrt + 1 : ℕ) : ℝ) / ((q : ℝ) * n) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hs := Real.sqrt_pos.mpr hnR
  have hnH : (n : ℝ) < ((n.sqrt : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' n
  have hH : Real.sqrt (n : ℝ) ≤ (n.sqrt : ℝ) + 1 := by
    apply (sq_le_sq₀ hs.le (show 0 ≤ (n.sqrt : ℝ) + 1 by positivity)).mp
    rw [Real.sq_sqrt hnR.le]
    exact hnH.le
  apply (div_le_div_iff₀ (mul_pos hqR hs) (mul_pos hqR hnR)).2
  have hm := mul_le_mul_of_nonneg_right hH (mul_nonneg hqR.le hs.le)
  rw [Nat.cast_add, Nat.cast_one, one_mul]
  calc
    _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (q : ℝ) := by
      rw [Real.mul_self_sqrt hnR.le, mul_comm]
    _ = Real.sqrt (n : ℝ) * ((q : ℝ) * Real.sqrt (n : ℝ)) := by ring
    _ ≤ _ := hm

/-- A common analytic radius twice the inverse floor square root suffices
for every outer arc of the rounded height. -/
theorem rounded_height_div_le_two_div_sqrtFloor {n : ℕ} (hn : 0 < n) :
    ((n.sqrt + 1 : ℕ) : ℝ) / n ≤ 2 / (n.sqrt : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : (1 : ℝ) ≤ n.sqrt := by
    exact_mod_cast (show 1 ≤ Nat.sqrt n from Nat.le_sqrt'.mpr (by omega))
  have hs0 := zero_lt_one.trans_le hs
  have hsq : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  apply (div_le_div_iff₀ hnR hs0).2
  rw [Nat.cast_add, Nat.cast_one]
  nlinarith only [hsq, mul_le_mul_of_nonneg_left hs hs0.le]

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.standard_radius_le_rounded_height
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.rounded_height_div_le_two_div_sqrtFloor
