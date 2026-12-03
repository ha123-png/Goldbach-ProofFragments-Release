module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Goldbach.PrivateResearch

/-- Keep the exact exponent coming from the first untreated dyadic level.
The two extra levels in the premise pay for both integer roundings. -/
theorem middle_level_floor {n j : ℕ}
    (hj : 2601 * max 1 (Nat.log 2 n / 2) + 20000 < 10000 * j) :
    (n : ℝ) ^ (2601 / 20000 : ℝ) ≤ (2 : ℝ) ^ j := by
  let L := max 1 (Nat.log 2 n / 2)
  have hL : Nat.log 2 n / 2 ≤ L := le_max_right _ _
  have hExp : Nat.log 2 n + 1 ≤ 2 * L + 2 := by omega
  have hn : n ≤ 2 ^ (2 * L + 2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans (Nat.pow_le_pow_right (by decide) hExp)
  have hNat : (2 * L + 2) * 2601 ≤ j * 20000 := by
    change 2601 * L + 20000 < 10000 * j at hj
    omega
  have hReal : ((2 * L + 2 : ℕ) : ℝ) * 2601 ≤ (j : ℝ) * 20000 := by exact_mod_cast hNat
  have hR : ((2 * L + 2 : ℕ) : ℝ) * (2601 / 20000 : ℝ) ≤ (j : ℝ) := by
    linarith only [hReal]
  calc
    _ ≤ ((2 : ℝ) ^ (2 * L + 2)) ^ (2601 / 20000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
    _ = (2 : ℝ) ^ (((2 * L + 2 : ℕ) : ℝ) * (2601 / 20000 : ℝ)) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
    _ = _ := Real.rpow_natCast _ _

/-- At these levels a fourth-moment bound has an extra factor of the height
available in Chebyshev's inequality. -/
theorem middle_fourth_moment_transfer {n j : ℕ} (hn : 1 ≤ n)
    (hj : 2601 * max 1 (Nat.log 2 n / 2) + 20000 < 10000 * j)
    (y m B : ℝ) (hm : 0 ≤ m)
    (hy : y = (2 : ℝ)^j * ((n : ℝ) * (1 + Real.log n)^4))
    (hBand : y^2 * m ≤ 4096 * B) :
    y * m ≤ 4096 * B /
      ((n : ℝ) ^ (1 + 2601 / 20000 : ℝ) * (1 + Real.log n)^4) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
  have hd : 0 < (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) * (1 + Real.log n)^4 := by positivity
  have hfloor : (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) * (1 + Real.log n)^4 ≤ y := by
    rw [hy, Real.rpow_add hn0, Real.rpow_one]
    have h := mul_le_mul_of_nonneg_right (middle_level_floor hj)
      (show 0 ≤ (n : ℝ) * (1 + Real.log n)^4 by positivity)
    linarith only [h]
  apply (le_div_iff₀ hd).mpr
  exact (mul_le_mul_of_nonneg_left hfloor (mul_nonneg (hd.le.trans hfloor) hm)).trans
    (by nlinarith only [hBand])

/-- A sufficient fourth-moment input with the exact denominator of the
remaining quarter-budget. In particular, exponent 2.13 leaves 1/20000
of power saving for fixed logarithmic factors. -/
theorem middle_fourth_moment_budget {n j : ℕ} (hn : 1 ≤ n)
    (hj : 2601 * max 1 (Nat.log 2 n / 2) + 20000 < 10000 * j)
    (y m B : ℝ) (hm : 0 ≤ m)
    (hy : y = (2 : ℝ)^j * ((n : ℝ) * (1 + Real.log n)^4))
    (hBand : y^2 * m ≤ 4096 * B)
    (hFourth : B ≤ (n : ℝ) ^ (2 + 2601 / 20000 : ℝ) * (1 + Real.log n)^2 / 26214400000) :
    y * m ≤ (n : ℝ) / (6400000 * (1 + Real.log n)^2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
  have hPow : (n : ℝ) ^ (2 + 2601 / 20000 : ℝ) =
      (n : ℝ) * (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) := by
    conv_lhs => rw [show (2 + 2601 / 20000 : ℝ) = 1 + (1 + 2601 / 20000) by norm_num,
      Real.rpow_add hn0, Real.rpow_one]
  refine (middle_fourth_moment_transfer hn hj y m B hm hy hBand).trans ?_
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    4096 * B ≤ 4096 * ((n : ℝ)^(2 + 2601 / 20000 : ℝ) *
        (1 + Real.log n)^2 / 26214400000) := mul_le_mul_of_nonneg_left hFourth (by norm_num)
    _ = _ := by
      rw [hPow]
      field_simp [hLog.ne']
      ring

end Goldbach.PrivateResearch
