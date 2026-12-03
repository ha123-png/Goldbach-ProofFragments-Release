import NearRootCrossDenominatorModel
import FejerMangoldtModelCriterion
import MiddleUnitPrimeSpike

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The full prime-log polynomial after subtraction of any reduced model
still has a definite fraction of the original near-root residual height. -/
theorem eventually_cross_denominator_prime_peak :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ), (n:ℝ)^(1+2601/20000:ℝ) ≤ y →
      HasNearRootResidualPeaks n y D → ∀ t ∈ D, ∀ (r : ℕ) (b : ℤ),
      0 < r → (r:ℝ) ≤ Real.sqrt n →
      y/1024 < ‖fullPrimeLogSeries n t - nearRootRationalModel n r (t-(b:ℝ)/r)‖^2 := by
  filter_upwards [eventually_nearRoot_all_reduced_models_small,eventually_nearRoot_oddPrime_peak,
    eventually_nearRoot_error_slack,eventually_ge_atTop (2:ℕ)] with
    n hModels hOdd hSlack hn y D hy hPeaks t ht r b hr hHi
  obtain ⟨a,s,hs,hslo,hshi,ha,hArc,hPeak⟩ := hPeaks t ht
  have hop := hOdd y hy s hslo hshi t (t-(a:ℝ)/s) hPeak
  let Z := nearRootRationalModel n r (t-(b:ℝ)/r)
  have hz : ‖Z‖ ≤ (n:ℝ)^(53/100:ℝ) := hModels a s t hs hslo hshi ha hArc r b hr hHi
  have hlog := norm_fullPrimeLogSeries_sub_oddPrimeLogSeries hn t
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have ht0 := Real.rpow_nonneg (Nat.cast_nonneg n) (281/500:ℝ)
  have ht1 := Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 14/25)
  have hTwo : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans_eq (by norm_num)
  have hTri : ‖oddPrimeLogSeries n t‖ ≤ Real.log 2 + ‖Z‖ + ‖fullPrimeLogSeries n t - Z‖ := calc
    _ = ‖(oddPrimeLogSeries n t - fullPrimeLogSeries n t) + Z + (fullPrimeLogSeries n t-Z)‖ := by congr 1; ring
    _ ≤ (‖oddPrimeLogSeries n t - fullPrimeLogSeries n t‖+‖Z‖) + ‖fullPrimeLogSeries n t - Z‖ :=
      (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ = _ := by rw [norm_sub_rev,hlog]
  have hy0 := (Real.rpow_nonneg (Nat.cast_nonneg n) (1+2601/20000:ℝ)).trans hy
  by_contra! h
  have hp := Real.le_sqrt_of_sq_le h
  rw [Real.sqrt_div hy0,show Real.sqrt 1024=32 from
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at hp
  change ‖fullPrimeLogSeries n t - Z‖ ≤ Real.sqrt y/32 at hp
  have ho : ‖oddPrimeLogSeries n t‖ ≤ Real.sqrt y/16 := by
    linarith only [hTri,hz,hTwo,hp,hSlack y hy,ht0,ht1]
  have ho2 := pow_le_pow_left₀ (norm_nonneg _) ho 2
  rw [div_pow,Real.sq_sqrt hy0] at ho2
  norm_num at ho2
  exact (not_lt_of_ge ho2) hop

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_cross_denominator_prime_peak
