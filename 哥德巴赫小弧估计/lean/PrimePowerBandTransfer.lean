module

public import PrimeToMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Goldbach.PrivateResearch

/-- The proper prime powers use at most one quarter of the amplitude at the
bottom of the Mangoldt residual band. -/
theorem scaled_primePowerGap_le_layer {n : ℕ} {y : ℝ}
    (hlog : 32 ≤ Real.log (n : ℝ))
    (hy : (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 ≤ y) (t : ℝ) :
    256 * ‖fullMangoldtSeries n t - fullPrimeLogSeries n t‖ ^ 2 ≤ y := by
  let l := Real.log (n : ℝ)
  have hl : 0 ≤ l := (by norm_num : (0 : ℝ) ≤ 32).trans hlog
  have hl2 : (1024 : ℝ) ≤ l ^ 2 := by
    simpa only [show (32 : ℝ) ^ 2 = 1024 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hlog 2
  have hl4 : 1024 * l ^ 2 ≤ (1 + l) ^ 4 := by
    calc
      _ ≤ l ^ 2 * l ^ 2 := mul_le_mul_of_nonneg_right hl2 (sq_nonneg l)
      _ = l ^ 4 := by ring
      _ ≤ _ := pow_le_pow_left₀ hl (by linarith only : l ≤ 1 + l) 4
  calc
    _ ≤ 256 * (2 * Real.sqrt (n : ℝ) * l) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fullMangoldtSeries_sub_primeLogSeries_le n t) 2)
        (by norm_num)
    _ = (n : ℝ) * (1024 * l ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    _ ≤ (n : ℝ) * (1 + l) ^ 4 := mul_le_mul_of_nonneg_left hl4 (Nat.cast_nonneg n)
    _ ≤ y := hy

/-- A point in the Mangoldt residual band belongs to a prime-log peak at
one quarter of the squared lower threshold, for the same model. -/
theorem primeLog_residual_peak_of_mangoldt {n : ℕ} {y : ℝ}
    (hlog : 32 ≤ Real.log (n : ℝ))
    (hy : (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 ≤ y) (t : ℝ) (Z : ℂ)
    (hpeak : y / 64 < ‖fullMangoldtSeries n t - Z‖ ^ 2) :
    y / 256 < ‖fullPrimeLogSeries n t - Z‖ ^ 2 := by
  have hGap := scaled_primePowerGap_le_layer hlog hy t
  have hTriangle : ‖fullMangoldtSeries n t - Z‖ ≤
      ‖fullMangoldtSeries n t - fullPrimeLogSeries n t‖ + ‖fullPrimeLogSeries n t - Z‖ := by
    rw [show fullMangoldtSeries n t - Z =
      (fullMangoldtSeries n t - fullPrimeLogSeries n t) + (fullPrimeLogSeries n t - Z) by ring]
    exact norm_add_le _ _
  have hSquare := pow_le_pow_left₀ (norm_nonneg _) hTriangle 2
  by_contra! hsmall
  nlinarith only [hpeak, hGap, hSquare, hsmall,
    sq_nonneg (‖fullMangoldtSeries n t - fullPrimeLogSeries n t‖ - ‖fullPrimeLogSeries n t - Z‖)]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.scaled_primePowerGap_le_layer
#print axioms Goldbach.PrivateResearch.primeLog_residual_peak_of_mangoldt
