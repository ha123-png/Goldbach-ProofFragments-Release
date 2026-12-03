import FejerCompositeGram
import FejerRationalModelCancellation
import OddPrimeFejerPeakTransfer

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

private noncomputable def realCoefficientShift (S : Finset ℕ) (c : ℕ → ℝ) (h : ℤ) : ℝ :=
  ∑ l ∈ S, ∑ k ∈ S, if (k : ℤ) - (l : ℤ) = h then c k * c l else 0

private theorem integral_fejerPow64_realPolynomial_eq_shift_pair
    (M : ℕ) (J S : Finset ℕ) (c : ℕ → ℝ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64 * ((M : ℤ) - 1)
    (∫ t in (0 : ℝ)..1, w t * ‖residualPolynomial S (fun k => (c k : ℂ)) t‖ ^ 2) =
      (∑ h ∈ Finset.Icc (-B) B, intervalWeightFourierMoment w h *
        (realCoefficientShift S c h : ℂ)).re := by
  let w := shiftedFejerPowerSum M J 64
  let B : ℤ := 64 * ((M : ℤ) - 1)
  let a := fun k => (c k : ℂ)
  have hGram := interval_weighted_fourier_energy_eq w (continuous_shiftedFejerPowerSum M J 64)
    S (fun k : ℕ => (k : ℤ)) a
  have hForm : (∫ t in (0 : ℝ)..1, w t * ‖residualPolynomial S a t‖ ^ 2) =
      ∑ l ∈ S, ∑ k ∈ S, (a k * conj (a l) * intervalWeightFourierMoment w ((k : ℤ) - l)).re := by
    rw [Finset.sum_comm]
    simpa only [residualPolynomial_eq_sum, integerFourierPhase, Int.cast_natCast] using hGram
  apply hForm.trans
  have hExpand (h : ℤ) : (realCoefficientShift S c h : ℂ) =
      ∑ l ∈ S, ∑ k ∈ S, if (k : ℤ) - (l : ℤ) = h then a k * conj (a l) else 0 := by
    simp only [a, realCoefficientShift, Complex.ofReal_sum, apply_ite Complex.ofReal,
      Complex.ofReal_mul, Complex.ofReal_zero, Complex.conj_ofReal]
  simp_rw [hExpand, Finset.mul_sum]
  simp only [Complex.re_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Complex.re_sum]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
  change (a k * conj (a l) * intervalWeightFourierMoment w ((k : ℤ) - l)).re =
    (if (k : ℤ) - l ∈ Finset.Icc (-B) B then
      intervalWeightFourierMoment w ((k : ℤ) - l) * (a k * conj (a l)) else 0).re
  by_cases hh : ((k : ℤ) - l) ∈ Finset.Icc (-B) B
  · rw [ite_eq_left hh, mul_comm (a k * conj (a l))]
  · have hOutside : B < |(k : ℤ) - l| := lt_of_not_ge (fun hl => hh (Finset.mem_Icc.mpr (abs_le.mp hl)))
    have hZero : intervalWeightFourierMoment w ((k : ℤ) - l) = 0 :=
      integral_shiftedFejerPow64_mul_phase_eq_zero M J _ hOutside
    rw [ite_eq_right hh, hZero, mul_zero]

/-- The odd primes up to and including the sharp endpoint. -/
def oddPrimeIndices (n : ℕ) : Finset ℕ := (range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

theorem mem_oddPrimeIndices {n p : ℕ} : p ∈ oddPrimeIndices n ↔ p ≤ n ∧ p.Prime ∧ p ≠ 2 := by
  simp only [oddPrimeIndices, mem_filter, mem_range, Nat.lt_succ_iff]

/-- The log-weighted correlation of the sharp odd-prime spectrum at integer shift `h`. -/
noncomputable def oddPrimeLogShift (n : ℕ) (h : ℤ) : ℝ :=
  realCoefficientShift (oddPrimeIndices n) (fun p => Real.log (p : ℝ)) h

theorem oddPrimeLogShift_nat (n h : ℕ) :
    oddPrimeLogShift n (h : ℤ) =
      ∑ p ∈ (oddPrimeIndices n).filter (fun p => p + h ∈ oddPrimeIndices n),
        Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) := by
  simp only [oddPrimeLogShift, realCoefficientShift, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  have hIndex (q : ℕ) : ((q : ℤ) - (p : ℤ) = (h : ℤ)) ↔ q = p + h := by omega
  simp only [hIndex, Finset.sum_ite_eq', mul_comm]

theorem oddPrimeLogShift_neg (n : ℕ) (h : ℤ) : oddPrimeLogShift n (-h) = oddPrimeLogShift n h := by
  unfold oddPrimeLogShift realCoefficientShift
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have hIndex : ((k : ℤ) - (l : ℤ) = -h) ↔ (l : ℤ) - (k : ℤ) = h := by omega
  simp only [hIndex, mul_comm]

theorem oddPrimeLogShift_eq_zero_of_odd (n : ℕ) {h : ℤ} (hh : Odd h) : oddPrimeLogShift n h = 0 := by
  unfold oddPrimeLogShift realCoefficientShift
  apply Finset.sum_eq_zero
  intro l hl
  apply Finset.sum_eq_zero
  intro k hk
  apply ite_eq_right
  intro hShift
  obtain ⟨u, hu⟩ := (mem_oddPrimeIndices.mp hk).2.1.odd_of_ne_two (mem_oddPrimeIndices.mp hk).2.2
  obtain ⟨v, hv⟩ := (mem_oddPrimeIndices.mp hl).2.1.odd_of_ne_two (mem_oddPrimeIndices.mp hl).2.2
  obtain ⟨r, hr⟩ := hh
  omega

/-- The Fejér energy is the pairing of the weight's Fourier moments with
the sharp log-weighted odd-prime correlations on its finite bandwidth. -/
theorem integral_fejerPow64_oddPrime_eq_shift_pair (n M : ℕ) (J : Finset ℕ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64 * ((M : ℤ) - 1)
    (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖ ^ 2) =
      (∑ h ∈ Finset.Icc (-B) B, intervalWeightFourierMoment w h * (oddPrimeLogShift n h : ℂ)).re :=
  integral_fejerPow64_realPolynomial_eq_shift_pair M J (oddPrimeIndices n) (fun p => Real.log (p : ℝ))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.oddPrimeLogShift_nat
#print axioms Goldbach.PrivateResearch.oddPrimeLogShift_neg
#print axioms Goldbach.PrivateResearch.oddPrimeLogShift_eq_zero_of_odd
#print axioms Goldbach.PrivateResearch.integral_fejerPow64_oddPrime_eq_shift_pair
