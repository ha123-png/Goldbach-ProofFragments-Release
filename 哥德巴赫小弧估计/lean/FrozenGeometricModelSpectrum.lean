import FrozenGeometricPrimePairs
import TruncatedPairModelSpectrum

/- The positive-lag spectrum is from TruncatedPairModelSpectrum.lean.
   Source SHA-256 0ff375649c8094fe10886e57241f2ace7e0033663f8801cb2920f8b718a46eb1.
   Historical compiled snapshot SHA-256 4a19ab2ae62cbabc4707a1e8eab9efd2ea3400c64f0f7f2dea0aae5282eeb7e1. -/

open Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The positive model pairs against the same real set Fourier coefficients
as the actual retained-prime spectrum. -/
theorem truncatedPairModelEnergy_setIntegral_eq_positive_differences {B n : ℕ}
    (hB : B ≤ n + 1) (J : ℕ) (E : Set ℝ) (hE : E ⊆ Set.Icc 0 1) :
    (∫ t in E, truncatedPairModelEnergy B J t) =
      volume.real E * truncatedPairModelDiagonal B J +
      2 * ∑ h ∈ Icc 1 n, ((B - h : ℕ) : ℝ) * primeDifferenceSingularSeriesCut h J *
        (maskFourierCoeff E (h : ℤ)).re := by
  let c (h : ℕ) : ℝ := ((B - h : ℕ) : ℝ) * primeDifferenceSingularSeriesCut h J
  let f (h : ℕ) (t : ℝ) : ℝ := (integerFourierPhase (h : ℤ) t).re
  have hFinite : volume E ≠ ⊤ := measure_ne_top_of_subset hE measure_Icc_lt_top.ne
  have hDiag : IntegrableOn (fun _ : ℝ => truncatedPairModelDiagonal B J) E volume :=
    integrableOn_const hFinite
  have hTerm (h : ℕ) : IntegrableOn (fun t => c h * f h t) E volume := by
    have hCont : Continuous (fun t => c h * f h t) := by
      unfold f integerFourierPhase
      fun_prop
    exact hCont.integrableOn_Icc.mono_set hE
  have hSum : IntegrableOn (fun t => 2 * ∑ h ∈ Icc 1 n, c h * f h t) E volume :=
    (integrable_finsetSum (Icc 1 n) (fun h _ => hTerm h)).const_mul 2
  have hFourier (h : ℕ) : (∫ t in E, f h t) = (maskFourierCoeff E (h : ℤ)).re := by
    rw [maskFourierCoeff_re_eq_cos_integral E hE]
    simp only [f, integerFourierPhase, Complex.exp_ofReal_mul_I_re]
  calc
    _ = ∫ t in E, truncatedPairModelDiagonal B J + 2 * ∑ h ∈ Icc 1 n, c h * f h t :=
      integral_congr_ae (ae_of_all _ (truncatedPairModelEnergy_eq_positive_spectrum hB J))
    _ = (∫ _t in E, truncatedPairModelDiagonal B J) +
        2 * (∑ h ∈ Icc 1 n, ∫ t in E, c h * f h t) := by
      rw [integral_add hDiag hSum, integral_const_mul, integral_finsetSum _ (fun h _ => hTerm h)]
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul]
      simp_rw [integral_const_mul, hFourier, c]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.truncatedPairModelEnergy_setIntegral_eq_positive_differences
