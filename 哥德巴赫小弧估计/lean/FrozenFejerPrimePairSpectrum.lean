import FrozenGeometricPrimePairs
import TruncatedPairModelSpectrum
import FejerCompositeGram

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace Goldbach.PrivateResearch.FrozenFarey

private theorem realWeightMoment_integral (w : ℝ → ℝ) (hw : Continuous w) (h : ℤ) :
    (intervalWeightFourierMoment w h).re =
      ∫ t in (0:ℝ)..1, w t*(integerFourierPhase h t).re := by
  let f (t : ℝ) := (w t:ℂ)*integerFourierPhase h t
  have hf : Continuous f := by dsimp [f,integerFourierPhase]; fun_prop
  rw [intervalWeightFourierMoment,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,← RCLike.re_eq_complex_re,
    ← integral_re (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self : IntegrableOn f (Set.Ioc 0 1) volume)]
  simp only [f,RCLike.re_eq_complex_re,Complex.re_ofReal_mul]

private theorem realWeightMoment_neg (w : ℝ → ℝ) (hw : Continuous w) (h : ℤ) :
    (intervalWeightFourierMoment w (-h)).re = (intervalWeightFourierMoment w h).re := by
  rw [realWeightMoment_integral w hw,realWeightMoment_integral w hw]
  simp only [integerFourierPhase,Int.cast_neg,neg_mul,mul_neg,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

/-- With a general real even weight on the lags, the diagonal splits off exactly. -/
private theorem sum_retained_symmetric (n : ℕ) (K : ℤ → ℝ) (hK : ∀ h, K (-h) = K h) :
    (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ cubeRetainedPrimes n,
        Real.log (p:ℝ)*Real.log (l:ℝ)*K ((p:ℤ)-l)) =
      K 0*(∑ p ∈ cubeRetainedPrimes n, (Real.log (p:ℝ))^2) +
        2*∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h*K h := by
  classical
  let L (h : ℤ) := if h=0 then 0 else K h
  have hEven (h : ℤ) : L (-h) = L h := by by_cases hh : h=0 <;> simp [L,hh,hK]
  have hZero : L 0 = 0 := by simp [L]
  have hSplit (p l : ℕ) : Real.log (p:ℝ)*Real.log (l:ℝ)*K ((p:ℤ)-l) =
      (if l=p then K 0*(Real.log (p:ℝ))^2 else 0) +
      Real.log (p:ℝ)*Real.log (l:ℝ)*L ((p:ℤ)-l) := by
    by_cases he : l=p
    · subst l
      simp only [sub_self,ite_true,hZero,mul_zero,add_zero]
      ring
    · have hne : (p:ℤ)-l ≠ 0 := by omega
      simp [L,he,hne]
  simp_rw [hSplit,sum_add_distrib]
  rw [sum_retained_pairs_eq_twice_positive n L hEven hZero,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro p hp
    simp [hp]
  · congr 1
    apply sum_congr rfl
    intro h hh
    have hn : (h:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (mem_Icc.mp hh).1
    simp [L,hn]

theorem frozen_weighted_prime_energy (n : ℕ) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ t in (0:ℝ)..1, w t*‖frozenCubePrimeLogSeries n t‖^2) =
      (∫ t in (0:ℝ)..1, w t)*(∑ p ∈ cubeRetainedPrimes n, (Real.log (p:ℝ))^2) +
      2*∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h*(intervalWeightFourierMoment w h).re := by
  let a (p : ℕ) := (Real.log (p:ℝ):ℂ)
  have hGram := interval_weighted_fourier_energy_eq w hw (cubeRetainedPrimes n) (fun p => (p:ℤ)) a
  have hF (t : ℝ) : frozenCubePrimeLogSeries n t =
      ∑ p ∈ cubeRetainedPrimes n, a p*integerFourierPhase (p:ℤ) t := by
    rw [frozenCubePrimeLogSeries_eq_retained,residualPolynomial_eq_sum]
    simp only [a,integerFourierPhase,Int.cast_natCast]
  simp_rw [← hF] at hGram
  rw [hGram]
  simp only [a,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  have hSum := sum_retained_symmetric n (fun h => (intervalWeightFourierMoment w h).re)
    (realWeightMoment_neg w hw)
  simpa only [intervalWeightFourierMoment_zero,Complex.ofReal_re] using hSum

theorem frozen_weighted_model_energy {B n : ℕ} (hB : B≤n+1) (J : ℕ) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ t in (0:ℝ)..1, w t*truncatedPairModelEnergy B J t) =
      (∫ t in (0:ℝ)..1, w t)*truncatedPairModelDiagonal B J +
      2*∑ h ∈ Icc 1 n, ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h J*
        (intervalWeightFourierMoment w h).re := by
  let c (h : ℕ) := ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h J
  let F (h : ℕ) (t : ℝ) := w t*(integerFourierPhase (h:ℤ) t).re
  have hCF (h : ℕ) : Continuous (fun t => c h*F h t) := by
    dsimp [F,integerFourierPhase]
    fun_prop
  have hSum : Continuous (fun t : ℝ => 2*∑ h ∈ Icc 1 n, c h*F h t) :=
    continuous_const.mul (continuous_finsetSum _ fun h _ => hCF h)
  have hE (t : ℝ) : w t*truncatedPairModelEnergy B J t =
      w t*truncatedPairModelDiagonal B J + 2*∑ h ∈ Icc 1 n, c h*F h t := by
    rw [truncatedPairModelEnergy_eq_positive_spectrum hB J t,mul_add,mul_left_comm (w t) 2,mul_sum]
    congr 2
    apply sum_congr rfl
    intro h _
    dsimp only [c,F]
    ring
  simp_rw [hE]
  rw [intervalIntegral.integral_add (hw.mul continuous_const |>.intervalIntegrable ..) (hSum.intervalIntegrable ..),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun h _ => (hCF h).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul,realWeightMoment_integral w hw,c,F]

/-- Only lags in the finite Fejér band enter the actual or modeled energy. -/
theorem fejerSum_on_finite_lags (M : ℕ) (hM : 0<M) (J : Finset ℕ) (n : ℕ) (c : ℕ → ℝ) :
    (∑ h ∈ Icc 1 n, c h*(intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h).re) =
      ∑ h ∈ Icc 1 (min n (64*(M-1))), c h*(intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h).re := by
  classical
  symm
  apply sum_subset (fun h hh => mem_Icc.mpr ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2.trans (min_le_left _ _)⟩)
  intro h hh hnot
  have hh₁ := (mem_Icc.mp hh).1
  have hh₂ := (mem_Icc.mp hh).2
  have hfar : 64*(M-1)<h := by
    by_contra! he
    exact hnot (mem_Icc.mpr ⟨hh₁,le_min hh₂ he⟩)
  have hz : 64*((M:ℤ)-1) < |(h:ℤ)| := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  have h0 := integral_shiftedFejerPow64_mul_phase_eq_zero M J (h:ℤ) hz
  change (_ * (∫ t in (0:ℝ)..1, (shiftedFejerPowerSum M J 64 t:ℂ)*integerFourierPhase h t).re) = 0
  rw [h0,Complex.zero_re,mul_zero]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.frozen_weighted_prime_energy
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozen_weighted_model_energy
#print axioms Goldbach.PrivateResearch.FrozenFarey.fejerSum_on_finite_lags
