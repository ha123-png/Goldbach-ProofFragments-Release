import DyadicPrimeEnergyProjection

open Finset

namespace Goldbach.PrivateResearch

-- Finite average rules as in DyadicPrimeEnergyProjection.
private theorem shiftMean_finsetSum {ι : Type*} (m : ℕ) (S : Finset ι)
    (f : ι → ℝ → ℝ) (t : ℝ) :
    shiftMean m (fun x => ∑ p ∈ S, f p x) t =
      ∑ p ∈ S, shiftMean m (f p) t := by
  simp only [shiftMean, ← sum_div]
  rw [sum_comm]

private theorem shiftMean_mul_const (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftMean m (fun x => c * f x) t = c * shiftMean m f t := by
  simp only [shiftMean, ← mul_sum, mul_div_assoc]

/-- Averaging the projected spectrum over a finer dyadic grid gives the
projection for that finer grid. -/
theorem shiftMean_frozenPrimeTrace_eq {i j : ℕ} (hij : i ≤ j) (n : ℕ) (t : ℝ) :
    shiftMean (2 ^ (j + 1)) (frozenPrimeTrace n i) t = frozenPrimeTrace n j t := by
  have hDj : 0 < (2 : ℕ) ^ (j + 1) := by positivity
  have hDij : (2 : ℕ) ^ (i + 1) ∣ 2 ^ (j + 1) :=
    pow_dvd_pow _ (Nat.add_le_add_right hij 1)
  conv_lhs =>
    arg 2
    intro u
    rw [frozenPrimeTrace_eq_divisible_prime_pairs]
  rw [frozenPrimeTrace_eq_divisible_prime_pairs n j t]
  simp_rw [shiftMean_finsetSum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  by_cases hj : (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs
  · have hi := hDij.trans hj
    simp only [hi, hj, ite_true, shiftMean_mul_const, shiftMean_cos_mode hDj]
  · by_cases hi : (2 : ℕ) ^ (i + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs
    · simp only [hi, hj, ite_true, ite_false, shiftMean_mul_const, shiftMean_cos_mode hDj, mul_zero]
    · simp [hi, hj, shiftMean]

/-- The change between dyadic projections keeps exactly the prime differences
divisible by the first modulus and outside the second modulus. -/
theorem frozenPrimeTrace_sub_eq_prime_pairs {i j : ℕ} (hij : i ≤ j) (n : ℕ) (t : ℝ) :
    frozenPrimeTrace n i t - frozenPrimeTrace n j t =
      ∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n,
        if (2 : ℕ) ^ (i + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs ∧
            ¬ (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs then
          Real.log (p : ℝ) * Real.log (q : ℝ) *
            Real.cos (2 * Real.pi * ((((p : ℤ) - (q : ℤ)).natAbs : ℝ) * t))
        else 0 := by
  have hDij : (2 : ℕ) ^ (i + 1) ∣ 2 ^ (j + 1) :=
    pow_dvd_pow _ (Nat.add_le_add_right hij 1)
  simp_rw [frozenPrimeTrace_eq_divisible_prime_pairs, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  by_cases hj : (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs
  · have hi := hDij.trans hj
    simp [hi, hj]
  · by_cases hi : (2 : ℕ) ^ (i + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs <;> simp [hi, hj]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shiftMean_frozenPrimeTrace_eq
#print axioms Goldbach.PrivateResearch.frozenPrimeTrace_sub_eq_prime_pairs
