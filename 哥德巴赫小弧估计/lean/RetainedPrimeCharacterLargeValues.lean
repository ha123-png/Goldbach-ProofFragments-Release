import RetainedPrimeSemiprimeMoment
import Conjectures.Goldbach.FrontierType2B1B4

open Finset
open BombieriVinogradov.LargeSieve (primitiveCharacters intervalCharacterSum characterLargeSieveNat)

namespace Goldbach.PrivateResearch

noncomputable def retainedPrimeCharacterSum {q : ℕ} (n : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ cubeRetainedPrimes n, (Real.log p : ℂ) * χ (p : ZMod q)

private theorem retainedPrimeLogSquareMass_le (n : ℕ) :
    (∑ p ∈ cubeRetainedPrimes n, (Real.log p) ^ 2) ≤ Real.log 4 * n * Real.log n := by
  have h := frozenCubePrimeLogSeries_energy_chebyshev n
  rw [← intervalIntegral.integral_of_le zero_le_one] at h
  simp_rw [frozenCubePrimeLogSeries_eq_retained, residualPolynomial_eq_sum,
    finite_polynomial_parseval] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- A fourth moment of the actual cube-retained prime character sums, using
the primitive character large sieve on their semiprime coefficients. -/
theorem retainedPrimeCharacter_fourth_moment_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ q ∈ Icc 1 n, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveCharacters q, ‖retainedPrimeCharacterSum n χ‖ ^ 4) ≤
      256 * (n : ℝ) ^ 2 * (Real.log 4 * n * Real.log n) ^ 2 := by
  let a (m : ℤ) := (retainedPrimeSemiprimeCoefficient n m : ℂ)
  have hChi (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖intervalCharacterSum a 0 (n ^ 2) q χ‖ ^ 2 = ‖retainedPrimeCharacterSum n χ‖ ^ 4 := by
    have hEq : intervalCharacterSum a 0 (n ^ 2) q χ = (retainedPrimeCharacterSum n χ) ^ 2 := by
      simpa only [a, intervalCharacterSum, zero_add, retainedPrimeCharacterSum] using
        (retainedPrimeCharacterSum_sq_eq_semiprime n χ).symm
    rw [hEq, norm_pow]
    ring
  have hSieve := characterLargeSieveNat 0 (n ^ 2) n a hn
  simp only [hChi, zero_add] at hSieve
  have hCoef := (retainedPrimeSemiprimeCoefficient_norm_sq_le n).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) (retainedPrimeLogSquareMass_le n) 2)
      (by norm_num))
  calc
    _ ≤ _ := hSieve
    _ ≤ 64 * ((((n ^ 2 : ℕ) : ℝ)) + (n : ℝ) ^ 2) * (2 * (Real.log 4 * n * Real.log n) ^ 2) :=
      mul_le_mul_of_nonneg_left hCoef (by positivity)
    _ = _ := by push_cast; ring

/-- The weighted squared mass of the exceptional primitive character values
is bounded directly by the true-prime fourth moment. -/
theorem retainedPrimeCharacter_large_values_energy_le (n : ℕ) (hn : 1 ≤ n)
    {T : ℝ} (hT : 0 < T) :
    (∑ q ∈ Icc 1 n, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (primitiveCharacters q).filter (fun χ => T < ‖retainedPrimeCharacterSum n χ‖),
        ‖retainedPrimeCharacterSum n χ‖ ^ 2) ≤
      (256 * (n : ℝ) ^ 2 * (Real.log 4 * n * Real.log n) ^ 2) / T ^ 2 := by
  classical
  have hRow (q : ℕ) :
      (∑ χ ∈ (primitiveCharacters q).filter (fun χ => T < ‖retainedPrimeCharacterSum n χ‖),
          ‖retainedPrimeCharacterSum n χ‖ ^ 2) * T ^ 2 ≤
        ∑ χ ∈ primitiveCharacters q, ‖retainedPrimeCharacterSum n χ‖ ^ 4 := by
    rw [sum_mul]
    calc
      _ ≤ ∑ χ ∈ (primitiveCharacters q).filter (fun χ => T < ‖retainedPrimeCharacterSum n χ‖),
          ‖retainedPrimeCharacterSum n χ‖ ^ 4 := by
        apply sum_le_sum
        intro χ hχ
        have hLe := (mem_filter.mp hχ).2.le
        calc
          _ ≤ ‖retainedPrimeCharacterSum n χ‖ ^ 2 * ‖retainedPrimeCharacterSum n χ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hLe 2) (sq_nonneg _)
          _ = _ := by ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
  apply (le_div_iff₀ (by positivity : 0 < T ^ 2)).mpr
  rw [sum_mul]
  refine (sum_le_sum (fun q _ => ?_)).trans (retainedPrimeCharacter_fourth_moment_le n hn)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hRow q) (by positivity)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.retainedPrimeCharacter_fourth_moment_le
#print axioms Goldbach.PrivateResearch.retainedPrimeCharacter_large_values_energy_le

