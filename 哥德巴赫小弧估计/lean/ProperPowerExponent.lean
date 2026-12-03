module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Filter Real
open scoped Topology

namespace Goldbach.PrivateResearch

/-- The asymmetric Vaughan cutoffs satisfy the integer power comparison. -/
theorem properPower_cutoffs {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ⌊(n : ℝ) ^ (1 / 40 : ℝ)⌋₊ ∧
      ⌊(n : ℝ) ^ (1 / 40 : ℝ)⌋₊ ^ 21 ≤ ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hn₁ (by norm_num)
  · apply Nat.le_floor
    rw [Nat.cast_pow]
    calc
      _ ≤ ((n : ℝ) ^ (1 / 40 : ℝ)) ^ (21 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hn₀ _)) _
      _ = _ := by
        rw [← Real.rpow_mul_natCast hn₀]
        norm_num

/-- The long-factor proper-power energy is eventually smaller than any
fixed fraction of the logarithmic energy budget. -/
theorem eventually_properPower_log_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 /
          (⌊(n : ℝ) ^ (1 / 40 : ℝ)⌋₊ : ℝ) ^ 5 ≤
        ε * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  let a : ℝ := min 1 ε
  have ha : 0 < a := lt_min zero_lt_one hε
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haε : a ≤ ε := min_le_right _ _
  have hExp : (0 : ℝ) < 1 / 40 := by norm_num
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hNat.eventually
    ((isLittleO_log_rpow_atTop hExp).bound (div_pos ha (by norm_num : (0 : ℝ) < 4)))
  have hGrowth := ((tendsto_rpow_atTop hExp).comp hNat).eventually_ge_atTop (4 / a)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog, hGrowth] with n hn hLog hGrowth
  let P : ℝ := (n : ℝ) ^ (1 / 40 : ℝ)
  let U : ℕ := ⌊P⌋₊
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hU : 1 ≤ U := (properPower_cutoffs hn).1
  have hUr : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hP₀ : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hLog₀ := Real.log_natCast_nonneg n
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one hLog₀
  have hFloor : P ≤ 2 * (U : ℝ) := by
    have h : P < (U : ℝ) + 1 := Nat.lt_floor_add_one P
    linarith only [h, hUr]
  have hLog' : ‖Real.log (n : ℝ)‖ ≤ (a / 4) * ‖P‖ := hLog
  rw [Real.norm_of_nonneg hLog₀, Real.norm_of_nonneg hP₀] at hLog'
  have hOne : 1 ≤ (a / 4) * P := by
    have h := (div_le_iff₀ ha).mp (show 4 / a ≤ P from hGrowth)
    linarith only [h]
  have hLU : L ≤ a * (U : ℝ) := calc
    _ ≤ (a / 2) * P := by dsimp only [L]; linarith only [hLog', hOne]
    _ ≤ (a / 2) * (2 * (U : ℝ)) := mul_le_mul_of_nonneg_left hFloor (div_nonneg ha.le (by norm_num))
    _ = _ := by ring
  have hPow : L ^ 5 ≤ ε * (U : ℝ) ^ 5 := by
    have haPow : a ^ 5 ≤ ε := (pow_le_of_le_one ha.le ha₁ (by decide : (5 : ℕ) ≠ 0)).trans haε
    calc
      _ ≤ (a * (U : ℝ)) ^ 5 := pow_le_pow_left₀ hL.le hLU 5
      _ = a ^ 5 * (U : ℝ) ^ 5 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right haPow (pow_nonneg (Nat.cast_nonneg _) _)
  change (n : ℝ) * L ^ 3 / (U : ℝ) ^ 5 ≤ ε * (n : ℝ) / L ^ 2
  apply (div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le hUr) 5) (pow_pos hL 2)).mpr
  calc
    _ = L ^ 5 * (n : ℝ) := by ring
    _ ≤ (ε * (U : ℝ) ^ 5) * (n : ℝ) := mul_le_mul_of_nonneg_right hPow (Nat.cast_nonneg _)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.properPower_cutoffs
#print axioms Goldbach.PrivateResearch.eventually_properPower_log_budget
