import FejerMangoldtModelCriterion
import FejerParityCenterModel
import OddPrimeFejerShifts

open Finset MeasureTheory Filter

namespace Goldbach.PrivateResearch

noncomputable def evenFejerShifts (M : ℕ) : Finset ℤ :=
  let B : ℤ := 64*((M:ℤ)-1)
  (Icc (-B) B).filter Even

noncomputable def weightedSmallCenterModel (n M Q : ℕ) (J : Finset ℕ) (h : ℤ) : ℂ :=
  ((n:ℂ)-(↑|h|:ℂ)) * (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h *
    smallDenominatorMangoldtCorrelation Q h)

noncomputable def oddPrimeFejerEvenError (n M Q : ℕ) (J : Finset ℕ) : ℝ :=
  (∑ h ∈ (evenFejerShifts M).erase 0,
    (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * (oddPrimeLogShift n h:ℂ) -
      weightedSmallCenterModel n M Q J h)).re

theorem smallCenterCorrelation_zero_eq (Q : ℕ) :
    smallDenominatorMangoldtCorrelation Q 0 =
      ((∑ i ∈ smallDenominatorModelCenters Q, ((ArithmeticFunction.moebius i.1 : ℝ) /
        (i.1.totient:ℝ))^2 : ℝ):ℂ) := by
  simp only [smallDenominatorMangoldtCorrelation,finiteRationalPhaseModel,integerFourierPhase,
    neg_zero,Int.cast_zero,mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    smallDenominatorMangoldtCenterCoeff,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_intCast,Complex.ofReal_natCast]

theorem weightedSmallCenterModel_zero_nonneg (n M Q : ℕ) (J : Finset ℕ) :
    0 ≤ (weightedSmallCenterModel n M Q J 0).re := by
  have hμ : 0 ≤ ∫ t in (0:ℝ)..1, shiftedFejerPowerSum M J 64 t :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => sum_nonneg
      (fun j _ => pow_nonneg (normalizedFejer_nonneg M _) 64))
  simp only [weightedSmallCenterModel,abs_zero,Int.cast_zero,sub_zero,intervalWeightFourierMoment_zero,
    smallCenterCorrelation_zero_eq,intervalIntegral.integral_ofReal,← Complex.ofReal_mul,← Complex.ofReal_natCast,Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hμ (sum_nonneg fun _ _ => sq_nonneg _))

private theorem sum_re_le_zero_model_error (T : Finset ℤ) (hz : 0 ∈ T)
    (A F : ℤ → ℂ) (hF : 0 ≤ (F 0).re) :
    (∑ h ∈ T, A h).re ≤ (A 0).re + (∑ h ∈ T, F h).re + (∑ h ∈ T.erase 0, (A h-F h)).re := by
  rw [← sum_erase_add T A hz,← sum_erase_add T F hz,sum_sub_distrib]
  simp only [Complex.add_re,Complex.sub_re]
  linarith only [hF]

theorem oddPrime_fejer_energy_le_even_error (n M Q : ℕ) (hM : 0 < M) (J : Finset ℕ) :
    let w := shiftedFejerPowerSum M J 64
    (∫ t in (0:ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2) ≤
      (∫ t in (0:ℝ)..1, w t) * oddPrimeLogShift n 0 +
      (∑ h ∈ evenFejerShifts M, weightedSmallCenterModel n M Q J h).re +
      oddPrimeFejerEvenError n M Q J := by
  let B : ℤ := 64*((M:ℤ)-1)
  let w := shiftedFejerPowerSum M J 64
  let A (h : ℤ) := intervalWeightFourierMoment w h * (oddPrimeLogShift n h:ℂ)
  have hz : (0:ℤ) ∈ evenFejerShifts M := by
    have hB : 0 ≤ B := by dsimp [B]; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hB⟩,⟨0,by norm_num⟩⟩
  have he : (∑ h ∈ Icc (-B) B, A h) = ∑ h ∈ evenFejerShifts M, A h := by
    symm
    apply sum_subset (filter_subset _ _)
    intro h hh hout
    have hc : ¬Even h := fun he => hout (mem_filter.mpr ⟨hh,he⟩)
    simp only [A,oddPrimeLogShift_eq_zero_of_odd n (Int.not_even_iff_odd.mp hc),Complex.ofReal_zero,mul_zero]
  dsimp only
  rw [integral_fejerPow64_oddPrime_eq_shift_pair]
  change (∑ h ∈ Icc (-B) B, A h).re ≤ _
  rw [he]
  have h := sum_re_le_zero_model_error _ hz A _ (weightedSmallCenterModel_zero_nonneg n M Q J)
  simpa only [A,intervalWeightFourierMoment_zero,intervalIntegral.integral_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,
    oddPrimeFejerEvenError] using h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.oddPrime_fejer_energy_le_even_error
