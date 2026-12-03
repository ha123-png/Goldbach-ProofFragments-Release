import FrozenGeometricTest
import GuardedCofactorDifferences

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The real part of the indicator coefficient is the cosine integral. -/
theorem maskFourierCoeff_re_eq_cos_integral (E : Set ℝ) (hE : E ⊆ Set.Icc 0 1) (h : ℤ) :
    (maskFourierCoeff E h).re = ∫ t in E, Real.cos (2 * Real.pi * ((h : ℝ) * t)) := by
  have hC : Continuous (integerFourierPhase (-h)) := by
    unfold integerFourierPhase
    fun_prop
  have hInt : Integrable (integerFourierPhase (-h)) (volume.restrict E) :=
    hC.integrableOn_Icc.mono_set hE
  rw [maskFourierCoeff, ← RCLike.re_eq_complex_re, ← integral_re hInt]
  simp only [RCLike.re_eq_complex_re, integerFourierPhase, Complex.exp_ofReal_mul_I_re,
    Int.cast_neg, neg_mul, mul_neg, Real.cos_neg]

/-- Each nonzero positive difference contributes its true retained prime-pair
mass to the cosine coefficient of the set. -/
theorem frozenCubePrimeLogSeries_setIntegral_eq_positive_differences (n : ℕ)
    (E : Set ℝ) (hE : E ⊆ Set.Icc 0 1) :
    (∫ t in E, ‖frozenCubePrimeLogSeries n t‖ ^ 2) =
      volume.real E * (∑ p ∈ cubeRetainedPrimes n, (Real.log (p : ℝ)) ^ 2) +
      2 * ∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h * (maskFourierCoeff E (h : ℤ)).re := by
  classical
  let I := cubeRetainedPrimes n
  let K (h : ℤ) : ℝ := if h = 0 then 0 else (maskFourierCoeff E h).re
  have hReEven (h : ℤ) : (maskFourierCoeff E (-h)).re = (maskFourierCoeff E h).re := by
    rw [maskFourierCoeff_re_eq_cos_integral E hE, maskFourierCoeff_re_eq_cos_integral E hE]
    simp only [Int.cast_neg, neg_mul, mul_neg, Real.cos_neg]
  have hKEven (h : ℤ) : K (-h) = K h := by
    simp only [K, neg_eq_zero, hReEven]
  have hZero : K 0 = 0 := by simp [K]
  have hPoly (t : ℝ) : frozenCubePrimeLogSeries n t =
      ∑ p ∈ I, (Real.log (p : ℝ) : ℂ) * integerFourierPhase (p : ℤ) t := by
    rw [frozenCubePrimeLogSeries_eq_retained, residualPolynomial_eq_sum]
    simp only [I, integerFourierPhase, Int.cast_natCast]
  have hEnergy := masked_fourier_energy_eq E hE I (fun p : ℕ => (p : ℤ))
    (fun p : ℕ => (Real.log (p : ℝ) : ℂ))
  simp only [← hPoly, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hEnergy
  rw [hEnergy]
  congr 1
  calc
    _ = ∑ p ∈ I, ∑ l ∈ I, Real.log (p : ℝ) * Real.log (l : ℝ) * K ((p : ℤ) - l) := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_erase_add I (fun l : ℕ => Real.log (p : ℝ) * Real.log (l : ℝ) * K ((p : ℤ) - l)) hp]
      simp only [sub_self, hZero, mul_zero, add_zero]
      apply sum_congr rfl
      intro l hl
      have hne : (p : ℤ) - l ≠ 0 := by
        have := (mem_erase.mp hl).1
        omega
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [show (l : ℤ) - p = -((p : ℤ) - l) by ring, hReEven]
      simp only [K, if_neg hne]
    _ = 2 * ∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h * K h :=
      sum_retained_pairs_eq_twice_positive n K hKEven hZero
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro h hh
      have hh0 : (h : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hh).1)
      simp only [K, if_neg hh0]

theorem frozen_trimmedGeometricEnergy_eq_positive_differences (n : ℕ) :
    (∫ t in frozenTrimmedGeometricTest n, ‖frozenCubePrimeLogSeries n t‖ ^ 2) =
      volume.real (frozenTrimmedGeometricTest n) *
        (∑ p ∈ cubeRetainedPrimes n, (Real.log (p : ℝ)) ^ 2) +
      2 * ∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h *
        (maskFourierCoeff (frozenTrimmedGeometricTest n) (h : ℤ)).re :=
  frozenCubePrimeLogSeries_setIntegral_eq_positive_differences n (frozenTrimmedGeometricTest n)
    (frozenTrimmedGeometricTest_subset_Icc n)

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.maskFourierCoeff_re_eq_cos_integral
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenCubePrimeLogSeries_setIntegral_eq_positive_differences
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozen_trimmedGeometricEnergy_eq_positive_differences
