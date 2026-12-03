import FejerCompositeGram
import SieveBandIntersections
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- If the prime step exceeds the Fourier radius, the total weighted
long-prime energy is exactly the weight mean times the coefficient energy. -/
theorem sum_fejerPow64_longPrimeBlock_eq_mean_mul (n W M : ℕ) (J : Finset ℕ)
    (hLarge : ∀ p ∈ longBlockPrimes n, 64*((M : ℤ)-1) < (p : ℤ)) :
    (∑ p ∈ longBlockPrimes n,
      ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖longPrimeBlock n W p t‖^2) =
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) *
        (∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2) := by
  rw [← sum_longPrimeBlock_parseval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp =>
    integral_fejerPow64_longPrimeBlock_eq_mean_mul n W p M J (hLarge p hp)

theorem integral_fejerPow64_jointBlock_eq_mean_mul (n W p R b M : ℕ) (J : Finset ℕ)
    (hLarge : 64*((M : ℤ)-1) < (p : ℤ)) :
    (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖jointBlock n W p R b t‖^2) =
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) *
        (∫ t in (0 : ℝ)..1, ‖jointBlock n W p R b t‖^2) := by
  let S := jointSupport n p R b
  let c (k : ℕ) := (asymmetricUnitLongPrimeCoeff n W k : ℂ)
  have hDvd (k : ℕ) (hk : k ∈ S) : (p : ℤ) ∣ (k : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.2
  have hSep (k : ℕ) (hk : k ∈ S) (l : ℕ) (hl : l ∈ S) (hkl : k ≠ l) :
      64*((M : ℤ)-1) < |(k : ℤ)-(l : ℤ)| := by
    have hNe : (k : ℤ)-(l : ℤ) ≠ 0 := by omega
    exact hLarge.trans_le (Int.le_abs_of_dvd hNe (dvd_sub (hDvd k hk) (hDvd l hl)))
  rw [jointBlock_parseval]
  simpa only [jointBlock, residualPolynomial_eq_sum, S, c, integerFourierPhase, Int.cast_natCast] using
    interval_weighted_fourier_energy_eq_mean_mul_of_separated (shiftedFejerPowerSum M J 64)
      (continuous_shiftedFejerPowerSum M J 64) S (fun k : ℕ => (k : ℤ)) c
      (64*((M : ℤ)-1)) (fun h => integral_shiftedFejerPow64_mul_phase_eq_zero M J h) hSep

/-- Refining into integer bands preserves the same weighted total. -/
theorem sum_fejerPow64_jointBlock_eq_mean_mul (n W M R : ℕ) (J : Finset ℕ)
    (hLarge : ∀ p ∈ longBlockPrimes n, 64*((M : ℤ)-1) < (p : ℤ)) :
    (∑ p ∈ longBlockPrimes n, ∑ b ∈ range (n/R+1),
      ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖jointBlock n W p R b t‖^2) =
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) *
        (∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2) := by
  rw [← sum_jointBlock_parseval n W R, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ =>
    integral_fejerPow64_jointBlock_eq_mean_mul n W p R b M J (hLarge p hp)

/-- The prime degree times either weighted total is eventually smaller than
any prescribed fraction of the logarithmic energy budget. -/
theorem eventually_fejerPow64_primeBlock_budgets {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W M R Δ : ℕ) (J : Finset ℕ),
      (∀ p ∈ longBlockPrimes n, 64*((M : ℤ)-1) < (p : ℤ)) →
      (Δ : ℝ) ≤ (n : ℝ)^(11/100 : ℝ) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) ≤ 2*(n : ℝ)^(-(3/25) : ℝ) →
      (Δ : ℝ)*(∑ p ∈ longBlockPrimes n,
        ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖longPrimeBlock n W p t‖^2) ≤
        ε*n/(1+Real.log n)^2 ∧
      (Δ : ℝ)*(∑ p ∈ longBlockPrimes n, ∑ b ∈ range (n/R+1),
        ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖jointBlock n W p R b t‖^2) ≤
        ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_asymmetricUnitLongPrime_diagonal_le
      (by norm_num : (0 : ℝ) < 1/100) (half_pos hε)] with n hn hDiag
  intro W M R Δ J hLarge hΔ hMean
  let A : ℝ := ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t
  let B : ℝ := ∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : 0 ≤ A := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    exact Finset.sum_nonneg (fun j _ => pow_nonneg (normalizedFejer_nonneg M _) 64)
  have hProd : (Δ : ℝ)*A ≤ 2*(n : ℝ)^(-(1/100) : ℝ) := calc
    _ ≤ (n : ℝ)^(11/100 : ℝ)*(2*(n : ℝ)^(-(3/25) : ℝ)) :=
      mul_le_mul hΔ hMean hA (by positivity)
    _ = 2*((n : ℝ)^(11/100 : ℝ)*(n : ℝ)^(-(3/25) : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num
  have hHalf : (Δ : ℝ)*A/2 ≤ (n : ℝ)^(-(1/100) : ℝ) :=
    (div_le_iff₀ (by norm_num)).mpr (hProd.trans_eq (mul_comm _ _))
  have hDiagonal := hDiag W ((Δ : ℝ)*A/2)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg Δ) hA) (by norm_num)) hHalf
  have hBudget : ((Δ : ℝ)*A)*B ≤ ε*n/(1+Real.log n)^2 := calc
    _ = 2*(((Δ : ℝ)*A/2)*B) := by ring
    _ ≤ 2*((ε/2)*n/(1+Real.log n)^2) := mul_le_mul_of_nonneg_left hDiagonal (by norm_num)
    _ = _ := by ring
  constructor
  · rw [sum_fejerPow64_longPrimeBlock_eq_mean_mul n W M J hLarge, ← mul_assoc]
    exact hBudget
  · rw [sum_fejerPow64_jointBlock_eq_mean_mul n W M R J hLarge, ← mul_assoc]
    exact hBudget

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_fejerPow64_longPrimeBlock_eq_mean_mul
#print axioms Goldbach.PrivateResearch.sum_fejerPow64_jointBlock_eq_mean_mul
#print axioms Goldbach.PrivateResearch.eventually_fejerPow64_primeBlock_budgets
