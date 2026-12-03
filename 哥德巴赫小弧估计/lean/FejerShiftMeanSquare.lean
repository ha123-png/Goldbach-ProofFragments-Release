import FejerMangoldtModelCriterion

open MeasureTheory Filter Finset

namespace Goldbach.PrivateResearch

/-- Parseval on the finite support of the selected weight, using the
positive-phase moment convention. -/
theorem fejer_moment_sq_sum_le_mean {M : ℕ} (hM : 0 < M) (J : Finset ℕ) (hJ : J ⊆ range M) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64*((M:ℤ)-1)
    (∑ h ∈ Icc (-B) B, ‖intervalWeightFourierMoment w h‖^2) ≤
      ∫ t in (0:ℝ)..1, w t := by
  let w := shiftedFejerPowerSum M J 64
  let B : ℤ := 64*((M:ℤ)-1)
  have hZero (h : ℤ) (hh : 0 < |h|) : intervalWeightFourierMoment (fun _ => 1) h = 0 := by
    simp only [intervalWeightFourierMoment,Complex.ofReal_one,one_mul,intervalIntegral_integerFourierPhase]
    exact ite_eq_right (abs_pos.mp hh)
  have hSep : ∀ i ∈ Icc (-B) B, ∀ j ∈ Icc (-B) B, i ≠ j → 0 < |(-i)-(-j)| := by
    intro i _ j _ hij
    exact abs_pos.mpr (by omega)
  have hP := interval_weighted_fourier_energy_eq_mean_mul_of_separated (fun _ => 1)
    continuous_const (Icc (-B) B) (fun h : ℤ => -h) (intervalWeightFourierMoment w) 0 hZero hSep
  have hInv := fejerPow64_weight_fourier_inversion M J
  change ∀ t, (∑ h ∈ Icc (-B) B, intervalWeightFourierMoment w h * integerFourierPhase (-h) t) = (w t:ℂ) at hInv
  simp_rw [hInv] at hP
  simp only [one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,intervalIntegral.integral_const,
    sub_zero,one_smul] at hP
  apply le_trans (le_of_eq hP.symm)
  apply intervalIntegral.integral_mono_on zero_le_one
    (((fejer_weight_continuous M J).pow 2).intervalIntegrable ..)
    ((fejer_weight_continuous M J).intervalIntegrable ..)
  intro t _
  change w t ^ 2 ≤ w t
  have h0 := (fejer_weight_between_zero_and_grid hM J t).1
  have h1 := (fejer_weight_between_zero_and_grid hM J t).2.trans
    (normalizedFejer_grid_partial_nonneg_le_one hM J hJ t).2
  calc
    _ = w t * w t := sq (w t)
    _ ≤ w t * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

/-- A mean-square bound in the shift variable sufficient for cancellation
in the selected, signed error pairing. -/
theorem fejer_moment_pair_sq_le {M : ℕ} (hM : 0 < M) (J : Finset ℕ) (hJ : J ⊆ range M)
    (E : ℤ → ℂ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64*((M:ℤ)-1)
    ‖∑ h ∈ Icc (-B) B, intervalWeightFourierMoment w h * E h‖^2 ≤
      (∫ t in (0:ℝ)..1, w t) * ∑ h ∈ Icc (-B) B, ‖E h‖^2 := by
  let w := shiftedFejerPowerSum M J 64
  let B : ℤ := 64*((M:ℤ)-1)
  let T := Icc (-B) B
  have hNorm := norm_sum_le T (fun h => intervalWeightFourierMoment w h * E h)
  simp only [norm_mul] at hNorm
  calc
    _ ≤ (∑ h ∈ T, ‖intervalWeightFourierMoment w h‖ * ‖E h‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq T (fun h => ‖intervalWeightFourierMoment w h‖) (fun h => ‖E h‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (fejer_moment_sq_sum_le_mean hM J hJ)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem fejerMangoldtShiftError_sq_le (n M Q : ℕ) (hM : 0 < M) (J : Finset ℕ) (hJ : J ⊆ range M) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64*((M:ℤ)-1)
    (fejerMangoldtShiftError n M Q J)^2 ≤ (∫ t in (0:ℝ)..1, w t) *
      ∑ h ∈ Icc (-B) B,
        ‖(mangoldtShift n h:ℂ)-((n:ℂ)-(↑|h|:ℂ))*smallDenominatorMangoldtCorrelation Q h‖^2 := by
  let E (h : ℤ) := (mangoldtShift n h:ℂ)-((n:ℂ)-(↑|h|:ℂ))*smallDenominatorMangoldtCorrelation Q h
  have h := fejer_moment_pair_sq_le hM J hJ E
  refine le_trans ?_ h
  unfold fejerMangoldtShiftError
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.fejer_moment_sq_sum_le_mean
#print axioms Goldbach.PrivateResearch.fejerMangoldtShiftError_sq_le
