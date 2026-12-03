import GuardedCofactorDifferences
import LagResiduePolynomial

open Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch.FrozenFarey

private theorem retained_phase_re_neg (h : ℤ) (t : ℝ) :
    (integerFourierPhase (-h) t).re = (integerFourierPhase h t).re := by
  have hc : conj (integerFourierPhase h t) = integerFourierPhase (-h) t := by
    rw [integerFourierPhase, integerFourierPhase, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  rw [← hc, Complex.conj_re]

private theorem frozenCubePrimeLogSeries_norm_sq_eq_pair_sum (n : ℕ) (t : ℝ) :
    ‖frozenCubePrimeLogSeries n t‖ ^ 2 =
      (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ cubeRetainedPrimes n,
        ((Real.log (p : ℝ) : ℂ) * (Real.log (l : ℝ) : ℂ)) *
          integerFourierPhase ((p : ℤ) - l) t).re := by
  rw [frozenCubePrimeLogSeries_eq_retained]
  let w (p : ℕ) : ℂ := (Real.log (p : ℝ) : ℂ)
  calc
    _ = (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ cubeRetainedPrimes n,
          w p * conj (w l) * integerFourierPhase ((p : ℤ) - l) t).re := by
      simpa only [sum_empty, sub_zero, notMem_empty, false_and, exists_false,
        not_false_eq_true, filter_true] using
        residualPolynomial_energy_sub_lag_characters_eq_pair_sum
          (q := 1) (by decide) ∅ (empty_subset _) (cubeRetainedPrimes n) w t
    _ = _ := by
      apply congrArg Complex.re
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro l _
      change w p * conj (Real.log (l : ℝ) : ℂ) * integerFourierPhase ((p : ℤ) - l) t = _
      rw [Complex.conj_ofReal]

/-- The frozen prime square has the exact prime diagonal and positive-lag
coefficients of the retained primes, with both orders counted. -/
theorem frozenCubePrimeLogSeries_norm_sq_eq_positive_spectrum (n : ℕ) (t : ℝ) :
    ‖frozenCubePrimeLogSeries n t‖ ^ 2 =
      (∑ p ∈ cubeRetainedPrimes n, (Real.log (p : ℝ)) ^ 2) +
        2 * ∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h * (integerFourierPhase (h : ℤ) t).re := by
  let K (h : ℤ) : ℝ := if h = 0 then 0 else (integerFourierPhase h t).re
  have hK (h : ℤ) : K (-h) = K h := by
    simp only [K, neg_eq_zero, retained_phase_re_neg]
  have h0 : K 0 = 0 := by simp [K]
  have hPair (p l : ℕ) :
      Real.log (p : ℝ) * Real.log (l : ℝ) * (integerFourierPhase ((p : ℤ) - l) t).re =
      (if p = l then (Real.log (p : ℝ)) ^ 2 else 0) +
        Real.log (p : ℝ) * Real.log (l : ℝ) * K ((p : ℤ) - l) := by
    by_cases hp : p = l
    · subst l
      simp [K, integerFourierPhase, pow_two]
    · have hd : (p : ℤ) - l ≠ 0 := by omega
      simp [K, hp, hd]
  rw [frozenCubePrimeLogSeries_norm_sq_eq_pair_sum]
  simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  calc
    _ = (∑ p ∈ cubeRetainedPrimes n, (Real.log (p : ℝ)) ^ 2) +
        ∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ cubeRetainedPrimes n,
          Real.log (p : ℝ) * Real.log (l : ℝ) * K ((p : ℤ) - l) := by
      simp only [hPair, sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro p hp
      simp only [sum_ite_eq, ite_eq_left hp]
    _ = _ := by
      rw [sum_retained_pairs_eq_twice_positive n K hK h0]
      apply congrArg (fun x : ℝ => (∑ p ∈ cubeRetainedPrimes n, (Real.log (p : ℝ)) ^ 2) + 2 * x)
      apply sum_congr rfl
      intro h hh
      have hnz : (h : ℤ) ≠ 0 := by have := (mem_Icc.mp hh).1; omega
      simp only [K, ite_eq_right hnz]

/-- The same coefficients pair with arbitrary real pointwise weights on any
finite grid. The diagonal depends only on the sum of the weights. -/
theorem sum_weighted_frozenCubePrimeLogSeries_norm_sq_eq_positive_spectrum
    {ι : Type*} (n : ℕ) (S : Finset ι) (w x : ι → ℝ) :
    (∑ j ∈ S, w j * ‖frozenCubePrimeLogSeries n (x j)‖ ^ 2) =
      (∑ j ∈ S, w j) * (∑ p ∈ cubeRetainedPrimes n, (Real.log (p : ℝ)) ^ 2) +
        2 * ∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h *
          ∑ j ∈ S, w j * (integerFourierPhase (h : ℤ) (x j)).re := by
  let D : ℝ := ∑ p ∈ cubeRetainedPrimes n, (Real.log (p : ℝ)) ^ 2
  have hTerm (j : ι) : w j * ‖frozenCubePrimeLogSeries n (x j)‖ ^ 2 =
      w j * D + 2 * ∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h *
        (w j * (integerFourierPhase (h : ℤ) (x j)).re) := by
    rw [frozenCubePrimeLogSeries_norm_sq_eq_positive_spectrum, mul_add, mul_left_comm (w j) 2]
    apply congrArg (fun z : ℝ => w j * D + 2 * z)
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    rw [mul_left_comm (w j)]
  simp only [hTerm, sum_add_distrib]
  rw [← sum_mul, ← mul_sum]
  apply congrArg (fun z : ℝ => (∑ j ∈ S, w j) * D + 2 * z)
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenCubePrimeLogSeries_norm_sq_eq_positive_spectrum
#print axioms Goldbach.PrivateResearch.FrozenFarey.sum_weighted_frozenCubePrimeLogSeries_norm_sq_eq_positive_spectrum
