import SelectedPrimeTransfer
import Mathlib.NumberTheory.Chebyshev

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The actual frozen coefficients use only one logarithm in their squared sum. -/
theorem frozen_prime_coeff_square_sum_le (n : ℕ) :
    (∑ k ∈ frozenRamanujanIndices n, (if k.Prime then Real.log (k:ℝ) else 0)^2) ≤
      Real.log 4*(n:ℝ)*Real.log (n:ℝ) := by
  let p (k : ℕ) : ℝ := if k.Prime then Real.log (k:ℝ) else 0
  have hθ : (∑ k ∈ range (n+1), p k) = Chebyshev.theta (n:ℝ) := by
    have hRange : Icc 0 n = range (n+1) := by ext k; simp
    rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,hRange,sum_filter]
  have hp (k : ℕ) (hk : k ∈ range (n+1)) : p k ^ 2 ≤ Real.log (n:ℝ)*p k := by
    by_cases h : k.Prime
    · have hk' : k ≤ n := by have := mem_range.mp hk; omega
      have hlog := Real.log_le_log (Nat.cast_pos.mpr h.pos) (Nat.cast_le.mpr hk')
      simpa only [p,h,ite_true,pow_two] using mul_le_mul_of_nonneg_right hlog (Real.log_natCast_nonneg k)
    · simp [p,h]
  change (∑ k ∈ frozenRamanujanIndices n, p k^2) ≤ _
  calc
    _ ≤ ∑ k ∈ range (n+1), p k^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => sq_nonneg _)
    _ ≤ ∑ k ∈ range (n+1), Real.log (n:ℝ)*p k := sum_le_sum hp
    _ = Real.log (n:ℝ)*Chebyshev.theta (n:ℝ) := by rw [← mul_sum,hθ]
    _ ≤ Real.log (n:ℝ)*(Real.log 4*(n:ℝ)) := mul_le_mul_of_nonneg_left
      (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)) (Real.log_natCast_nonneg n)
    _ = _ := by ring

/-- Integrate the simultaneous shifted row bound over variable half-widths.
The additive large sieve supplies `C` before the frequency integration. -/
theorem frozen_thin_arc_energy_le_of_row_bound (n : ℕ) (Z : Finset (ℕ×ℕ))
    (ρ : ℕ×ℕ → ℝ) {r C : ℝ} (hr : 0 ≤ r)
    (hρ : ∀ z ∈ Z, 0 ≤ ρ z ∧ ρ z ≤ r)
    (hRow : ∀ β, (∑ z ∈ Z, ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2) ≤ C) :
    (∑ z ∈ Z, ∫ β in -(ρ z)..ρ z, ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2) ≤ 2*r*C := by
  let F (z : ℕ×ℕ) (β : ℝ) := ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2
  have hCont (z : ℕ×ℕ) : Continuous (F z) := by
    unfold F frozenShiftedPrimeSeries
    fun_prop
  have hi (z : ℕ×ℕ) : IntervalIntegrable (F z) volume (-r) r := (hCont z).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun _ : ℝ => C) volume (-r) r := continuous_const.intervalIntegrable _ _
  have hSum : IntervalIntegrable (fun β => ∑ z ∈ Z, F z β) volume (-r) r := by
    have hEq : (∑ z ∈ Z, F z) = fun β => ∑ z ∈ Z, F z β := by
      funext β
      rw [Finset.sum_apply]
    rw [← hEq]
    exact IntervalIntegrable.sum Z (fun z _ => hi z)
  calc
    _ ≤ ∑ z ∈ Z, ∫ β in -r..r, F z β := by
      apply sum_le_sum
      intro z hz
      obtain ⟨h0,h1⟩ := hρ z hz
      exact intervalIntegral.integral_mono_interval (neg_le_neg h1) (neg_le_self h0) h1
        (Eventually.of_forall (fun β => sq_nonneg _)) (hi z)
    _ = ∫ β in -r..r, ∑ z ∈ Z, F z β :=
      (intervalIntegral.integral_finsetSum fun z _ => hi z).symm
    _ ≤ ∫ _β in -r..r, C := intervalIntegral.integral_mono (neg_le_self hr) hSum hC hRow
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

/-- Sharp finite budget for any shifted rational coefficient sieve input. -/
theorem frozen_thin_arc_energy_le_of_sieve (n : ℕ) (Z : Finset (ℕ×ℕ))
    (ρ : ℕ×ℕ → ℝ) {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hρ : ∀ z ∈ Z, 0 ≤ ρ z ∧ ρ z ≤ r)
    (hRow : ∀ β, (∑ z ∈ Z, ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2) ≤
      B*(∑ k ∈ frozenRamanujanIndices n, (if k.Prime then Real.log (k:ℝ) else 0)^2)) :
    (∑ z ∈ Z, ∫ β in -(ρ z)..ρ z, ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2) ≤
      2*r*(B*(Real.log 4*(n:ℝ)*Real.log (n:ℝ))) :=
  frozen_thin_arc_energy_le_of_row_bound n Z ρ hr hρ
    (fun β => (hRow β).trans (mul_le_mul_of_nonneg_left (frozen_prime_coeff_square_sum_le n) hB))

/-- A small number of unit-modulus modes can only contribute their number
times the selected fraction of the normalized full-row energy. -/
theorem selected_few_modes_energy_le {α κ : Type*} (A : Finset α) (K : Finset κ)
    (φ : κ → α → ℂ) (hφ : ∀ i ∈ A, ∀ k ∈ K, ‖φ k i‖ ≤ 1)
    (c : κ → ℂ) {g E : ℝ}
    (hFull : (∑ k ∈ K, ‖c k‖^2) ≤ E/g) :
    (∑ i ∈ A, ‖∑ k ∈ K, c k*φ k i‖^2) ≤ ((A.card:ℝ)/g)*(K.card:ℝ)*E := by
  have hCS : (∑ k ∈ K, ‖c k‖)^2 ≤ (K.card:ℝ)*∑ k ∈ K, ‖c k‖^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq K (fun _ => (1:ℝ)) (fun k => ‖c k‖)
  have hEach (i : α) (hi : i ∈ A) :
      ‖∑ k ∈ K, c k*φ k i‖^2 ≤ (K.card:ℝ)*(E/g) := by
    have hNorm : ‖∑ k ∈ K, c k*φ k i‖ ≤ ∑ k ∈ K, ‖c k‖ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hφ i hi k hk)
    exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
      (hCS.trans (mul_le_mul_of_nonneg_left hFull (Nat.cast_nonneg _)))
  calc
    _ ≤ ∑ _i ∈ A, (K.card:ℝ)*(E/g) := sum_le_sum hEach
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozen_prime_coeff_square_sum_le
#print axioms Goldbach.PrivateResearch.frozen_thin_arc_energy_le_of_row_bound
#print axioms Goldbach.PrivateResearch.frozen_thin_arc_energy_le_of_sieve
#print axioms Goldbach.PrivateResearch.selected_few_modes_energy_le
