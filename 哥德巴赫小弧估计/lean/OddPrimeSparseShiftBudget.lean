import OddPrimeFejerShifts
import FejerMangoldtCenterMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem oddPrimeLogShift_natAbs (n : ℕ) (h : ℤ) :
    oddPrimeLogShift n h = oddPrimeLogShift n (h.natAbs : ℤ) := by
  by_cases hh : 0 ≤ h
  · exact congrArg (oddPrimeLogShift n) (Int.eq_natAbs_of_nonneg hh)
  · calc
      _ = oddPrimeLogShift n (-(h.natAbs : ℤ)) :=
        congrArg (oddPrimeLogShift n) (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hh))
      _ = _ := oddPrimeLogShift_neg n _

theorem oddPrimeLogShift_nonneg (n : ℕ) (h : ℤ) : 0 ≤ oddPrimeLogShift n h := by
  rw [oddPrimeLogShift_natAbs, oddPrimeLogShift_nat]
  exact sum_nonneg (fun p _ => mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg _))

theorem oddPrimeLogShift_le (n : ℕ) (h : ℤ) :
    oddPrimeLogShift n h ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  rw [oddPrimeLogShift_natAbs, oddPrimeLogShift_nat]
  let T := (oddPrimeIndices n).filter (fun p => p + h.natAbs ∈ oddPrimeIndices n)
  calc
    _ ≤ ∑ _p ∈ T, Real.log (n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp, hph⟩ := mem_filter.mp hp
      obtain ⟨hpn, hpPrime, _⟩ := mem_oddPrimeIndices.mp hp
      obtain ⟨hphn, hphPrime, _⟩ := mem_oddPrimeIndices.mp hph
      rw [pow_two]
      exact mul_le_mul
        (Real.log_le_log (Nat.cast_pos.mpr hpPrime.pos) (Nat.cast_le.mpr hpn))
        (Real.log_le_log (Nat.cast_pos.mpr hphPrime.pos) (Nat.cast_le.mpr hphn))
        (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ = (T.card : ℝ) * Real.log (n : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hSub : T ⊆ range (n + 1) := (filter_subset _ _).trans (filter_subset _ _)
      simpa only [card_range, Nat.cast_add, Nat.cast_one, Nat.cast_le]
        using (Nat.cast_le (α := ℝ)).mpr (card_le_card hSub)

/-- Any set of at most `3 n^(11/100)` shifts contributes an arbitrarily small
part of the weighted middle-band error, uniformly in its choice of shifts. -/
theorem eventually_oddPrime_fejer_sparse_shift_error_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : ℝ → ℝ) (Q : ℕ) (S : Finset ℤ),
      (∀ t, 0 ≤ w t) → (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      Q ≤ n → (S.card : ℝ) ≤ 3 * (n : ℝ) ^ (11 / 100 : ℝ) → (∀ h ∈ S, |h| ≤ (n : ℤ)) →
      (∑ h ∈ S, ‖intervalWeightFourierMoment w h * ((oddPrimeLogShift n h : ℂ) -
        ((n : ℂ) - (↑|h| : ℂ)) * smallDenominatorMangoldtCorrelation Q h)‖) ≤
        ε * n / (1 + Real.log n) ^ 2 := by
  let a : ℝ := min 1 (ε / 18)
  have ha : 0 < a := lt_min zero_lt_one (div_pos hε (by norm_num))
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha4 : a ^ 4 ≤ ε / 18 := calc
    _ = a ^ 3 * a := by rw [pow_succ]
    _ ≤ (1 : ℝ) ^ 3 * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha1 3) ha.le
    _ ≤ _ := by simpa only [one_pow, one_mul, a] using min_le_right (1 : ℝ) (ε / 18)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := 1 / 400) (a := a) (by norm_num) ha]
    with n hn hLog w Q S hw hMean hQ hCard hSupport
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn_one
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hL4 : L ^ 4 ≤ (ε / 18) * (n : ℝ) ^ (1 / 100 : ℝ) := calc
    _ ≤ (a * (n : ℝ) ^ (1 / 400 : ℝ)) ^ 4 := pow_le_pow_left₀ hL.le hLog 4
    _ = a ^ 4 * (n : ℝ) ^ (1 / 100 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn_pos.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ha4 (by positivity)
  have hQLog : Real.log (Q : ℝ) ≤ Real.log (n : ℝ) := by
    by_cases hQzero : Q = 0
    · simpa only [hQzero, Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg n
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQzero)) (Nat.cast_le.mpr hQ)
  have hModel (h : ℤ) : ‖smallDenominatorMangoldtCorrelation Q h‖ ≤ L ^ 2 := calc
    _ ≤ smallDenominatorMangoldtCenterMass Q := norm_smallDenominatorMangoldtCorrelation_le_centerMass Q h
    _ ≤ (1 + Real.log (Q : ℝ)) ^ 2 := smallDenominatorMangoldtCenterMass_le_log_sq Q
    _ ≤ _ := pow_le_pow_left₀ (by linarith only [Real.log_natCast_nonneg Q])
      (add_le_add le_rfl hQLog) 2
  have hClose (h : ℤ) (hh : h ∈ S) :
      ‖(oddPrimeLogShift n h : ℂ) - ((n : ℂ) - (↑|h| : ℂ)) * smallDenominatorMangoldtCorrelation Q h‖ ≤
        3 * (n : ℝ) * L ^ 2 := by
    have hOverlap : ‖(n : ℂ) - (↑|h| : ℂ)‖ ≤ (n : ℝ) := by
      have hAbs : (↑|h| : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSupport h hh
      have hAbs₀ : 0 ≤ (↑|h| : ℝ) := by exact_mod_cast abs_nonneg h
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hAbs)]
      linarith only [hAbs₀]
    have hPrime : ‖(oddPrimeLogShift n h : ℂ)‖ ≤ 2 * (n : ℝ) * L ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (oddPrimeLogShift_nonneg n h)]
      exact (oddPrimeLogShift_le n h).trans
        (mul_le_mul (by linarith only [hn_one])
          (pow_le_pow_left₀ (Real.log_natCast_nonneg n) (le_add_of_nonneg_left zero_le_one) 2)
          (sq_nonneg _) (by positivity))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    calc
      _ ≤ 2 * (n : ℝ) * L ^ 2 + (n : ℝ) * L ^ 2 :=
        add_le_add hPrime (mul_le_mul hOverlap (hModel h) (norm_nonneg _) (Nat.cast_nonneg n))
      _ = _ := by ring
  have hEach (h : ℤ) (hh : h ∈ S) :
      ‖intervalWeightFourierMoment w h * ((oddPrimeLogShift n h : ℂ) -
        ((n : ℂ) - (↑|h| : ℂ)) * smallDenominatorMangoldtCorrelation Q h)‖ ≤
        (2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * (3 * (n : ℝ) * L ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul ((norm_intervalWeightFourierMoment_le_mean hw h).trans hMean)
      (hClose h hh) (norm_nonneg _) (by positivity)
  have hCombined : (n : ℝ) ^ (11 / 100 : ℝ) * (n : ℝ) ^ (-(3 / 25) : ℝ) =
      (n : ℝ) ^ (-(1 / 100) : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hCancel : (n : ℝ) ^ (-(1 / 100) : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) = 1 := by
    rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
  change _ ≤ ε * n / L ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ (∑ _h ∈ S, (2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * (3 * (n : ℝ) * L ^ 2)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (sum_le_sum hEach) (sq_nonneg _)
    _ = (S.card : ℝ) * ((2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * (3 * (n : ℝ) * L ^ 2)) * L ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (3 * (n : ℝ) ^ (11 / 100 : ℝ)) *
        ((2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * (3 * (n : ℝ) * L ^ 2)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (by positivity)) (sq_nonneg _)
    _ = (18 * (n : ℝ) * ((n : ℝ) ^ (11 / 100 : ℝ) * (n : ℝ) ^ (-(3 / 25) : ℝ))) * L ^ 4 := by ring
    _ = (18 * (n : ℝ) * (n : ℝ) ^ (-(1 / 100) : ℝ)) * L ^ 4 := by rw [hCombined]
    _ ≤ (18 * (n : ℝ) * (n : ℝ) ^ (-(1 / 100) : ℝ)) * ((ε / 18) * (n : ℝ) ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hL4 (by positivity)
    _ = (ε * n) * ((n : ℝ) ^ (-(1 / 100) : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by ring
    _ = _ := by rw [hCancel, mul_one]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.oddPrimeLogShift_nonneg
#print axioms Goldbach.PrivateResearch.oddPrimeLogShift_le
#print axioms Goldbach.PrivateResearch.eventually_oddPrime_fejer_sparse_shift_error_le
