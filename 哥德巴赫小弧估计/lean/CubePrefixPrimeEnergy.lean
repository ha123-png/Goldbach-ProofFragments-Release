import PrimeToMangoldt
import SharpPolynomialParseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

/-- The prefix removed by the frozen condition p³ ≤ n. -/
noncomputable def cubePrefixPrimeLogSeries (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1),
    ((if k ^ 3 ≤ n then fullPrimeLog k else 0 : ℝ) : ℂ) * primeSeriesPhase ((k : ℝ) * t)

noncomputable def frozenCubePrimeLogSeries (n : ℕ) (t : ℝ) : ℂ :=
  fullPrimeLogSeries n t - cubePrefixPrimeLogSeries n t

theorem frozenCubePrimeLogSeries_eq_sum (n : ℕ) (t : ℝ) :
    frozenCubePrimeLogSeries n t = ∑ k ∈ range (n + 1),
      ((fullPrimeLog k - (if k ^ 3 ≤ n then fullPrimeLog k else 0) : ℝ) : ℂ) *
        primeSeriesPhase ((k : ℝ) * t) := by
  unfold frozenCubePrimeLogSeries fullPrimeLogSeries cubePrefixPrimeLogSeries
  simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem cubePrefixPrimeLogSeries_energy_le (n : ℕ) :
    (∫ t in Set.Icc (0 : ℝ) 1, ‖cubePrefixPrimeLogSeries n t‖ ^ 2) ≤
      ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 := by
  let u := (n : ℝ) ^ (1 / 3 : ℝ)
  let L := 1 + Real.log (n : ℝ)
  let c (k : ℕ) : ℂ := ((if k ^ 3 ≤ n then fullPrimeLog k else 0 : ℝ) : ℂ)
  have hL : 0 ≤ L := by
    unfold L
    linarith only [Real.log_natCast_nonneg n]
  have hu : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hPoly : (∫ t in Set.Icc (0 : ℝ) 1, ‖cubePrefixPrimeLogSeries n t‖ ^ 2) =
      ∑ k ∈ range (n + 1), ‖c k‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact sharp_polynomial_parseval n c
  have hTerm (k : ℕ) (hk : k ∈ range (n + 1)) :
      ‖c k‖ ^ 2 ≤ if k ∈ range (⌊u⌋₊ + 1) then L ^ 2 else 0 := by
    by_cases hp : k ^ 3 ≤ n
    · have hk3 : (k : ℝ) ^ (3 : ℝ) ≤ n := by
        rw [show (k : ℝ) ^ (3 : ℝ) = (k : ℝ) ^ (3 : ℕ) by norm_cast]
        exact_mod_cast hp
      have hku : (k : ℝ) ≤ u := by
        simpa only [u, one_div] using (Real.le_rpow_inv_iff_of_pos
          (Nat.cast_nonneg k) (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 3)).mpr hk3
      have hMem := mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hku))
      rw [if_pos hMem]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simp only [c, if_pos hp, Complex.norm_real, Real.norm_eq_abs]
      by_cases hkP : k.Prime
      · have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
        have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkP.pos
        simp only [fullPrimeLog, if_pos hkP, abs_of_nonneg (Real.log_natCast_nonneg k)]
        have h := Real.log_le_log hkR (Nat.cast_le.mpr hkn)
        dsimp only [L]
        linarith
      · simp only [fullPrimeLog, if_neg hkP, abs_zero]
        exact hL
    · simp only [c, if_neg hp, Complex.ofReal_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      split <;> positivity
  rw [hPoly]
  calc
    _ ≤ ∑ k ∈ range (n + 1), if k ∈ range (⌊u⌋₊ + 1) then L ^ 2 else 0 :=
      sum_le_sum hTerm
    _ = (((range (n + 1)).filter fun k => k ∈ range (⌊u⌋₊ + 1)).card : ℝ) * L ^ 2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (((⌊u⌋₊ : ℕ) : ℝ) + 1) * L ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast ((card_le_card (show (range (n + 1)).filter
        (fun k => k ∈ range (⌊u⌋₊ + 1)) ⊆ range (⌊u⌋₊ + 1) from
          fun k hk => (mem_filter.mp hk).2)).trans_eq (card_range _))
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (add_le_add (Nat.floor_le hu) le_rfl) (sq_nonneg _)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.cubePrefixPrimeLogSeries_energy_le
