import OddPrimeFejerShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

theorem oddPrimeLogShift_zero (n : ℕ) :
    oddPrimeLogShift n 0 = ∑ p ∈ oddPrimeIndices n, Real.log (p : ℝ) ^ 2 := by
  have hFilter : (oddPrimeIndices n).filter (fun p => p ∈ oddPrimeIndices n) = oddPrimeIndices n :=
    Finset.filter_true_of_mem (fun _ hp => hp)
  simpa only [Nat.cast_zero, Nat.add_zero, hFilter, pow_two] using oddPrimeLogShift_nat n 0

theorem oddPrimeLogShift_zero_nonneg (n : ℕ) : 0 ≤ oddPrimeLogShift n 0 := by
  rw [oddPrimeLogShift_zero]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

theorem oddPrimeLogShift_zero_le (n : ℕ) :
    oddPrimeLogShift n 0 ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  rw [oddPrimeLogShift_zero]
  calc
    _ ≤ ∑ _p ∈ oddPrimeIndices n, Real.log (n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpn, hpPrime, _⟩ := mem_oddPrimeIndices.mp hp
      exact pow_le_pow_left₀ (Real.log_natCast_nonneg p)
        (Real.log_le_log (Nat.cast_pos.mpr hpPrime.pos) (Nat.cast_le.mpr hpn)) 2
    _ = ((oddPrimeIndices n).card : ℝ) * Real.log (n : ℝ) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hCard : (oddPrimeIndices n).card ≤ n + 1 := by
        simpa only [oddPrimeIndices, card_range] using
          card_filter_le (range (n + 1)) (fun p => p.Prime ∧ p ≠ 2)
      exact_mod_cast hCard

/-- A weight with the packet mean bound charges an arbitrarily small
multiple of the middle-band energy budget at shift zero. -/
theorem eventually_oddPrime_fejer_diagonal_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ → ℝ,
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      (intervalWeightFourierMoment w 0 * (oddPrimeLogShift n 0 : ℂ)).re ≤
        ε * n / (1 + Real.log n) ^ 2 := by
  let a : ℝ := min 1 (ε / 4)
  have ha : 0 < a := lt_min zero_lt_one (div_pos hε (by norm_num))
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha4 : a ^ 4 ≤ ε / 4 := calc
    _ = a ^ 3 * a := by rw [pow_succ]
    _ ≤ (1 : ℝ) ^ 3 * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha1 3) ha.le
    _ ≤ _ := by simpa only [one_pow, one_mul, a] using min_le_right (1 : ℝ) (ε / 4)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := 3 / 100) (a := a) (by norm_num) ha]
    with n hn hlog w hMean
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn_one
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hL4 : L ^ 4 ≤ (ε / 4) * (n : ℝ) ^ (3 / 25 : ℝ) := calc
    _ ≤ (a * (n : ℝ) ^ (3 / 100 : ℝ)) ^ 4 := pow_le_pow_left₀ hL.le hlog 4
    _ = a ^ 4 * (n : ℝ) ^ (3 / 25 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn_pos.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ha4 (by positivity)
  have hDiag : oddPrimeLogShift n 0 ≤ 2 * (n : ℝ) * L ^ 2 :=
    (oddPrimeLogShift_zero_le n).trans <|
      mul_le_mul (by linarith only [hn_one])
        (pow_le_pow_left₀ (Real.log_natCast_nonneg n) (le_add_of_nonneg_left zero_le_one) 2)
        (sq_nonneg _) (by positivity)
  rw [intervalWeightFourierMoment_zero, intervalIntegral.integral_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  change _ ≤ ε * n / L ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ (2 * (n : ℝ) ^ (-(3 / 25) : ℝ) * oddPrimeLogShift n 0) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMean (oddPrimeLogShift_zero_nonneg n))
        (sq_nonneg _)
    _ ≤ (2 * (n : ℝ) ^ (-(3 / 25) : ℝ) * (2 * n * L ^ 2)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiag (by positivity)) (sq_nonneg _)
    _ = (4 * n * (n : ℝ) ^ (-(3 / 25) : ℝ)) * L ^ 4 := by ring
    _ ≤ (4 * n * (n : ℝ) ^ (-(3 / 25) : ℝ)) * ((ε / 4) * (n : ℝ) ^ (3 / 25 : ℝ)) :=
      mul_le_mul_of_nonneg_left hL4 (by positivity)
    _ = (ε * n) * ((n : ℝ) ^ (-(3 / 25) : ℝ) * (n : ℝ) ^ (3 / 25 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.oddPrimeLogShift_zero
#print axioms Goldbach.PrivateResearch.oddPrimeLogShift_zero_nonneg
#print axioms Goldbach.PrivateResearch.oddPrimeLogShift_zero_le
#print axioms Goldbach.PrivateResearch.eventually_oddPrime_fejer_diagonal_le
