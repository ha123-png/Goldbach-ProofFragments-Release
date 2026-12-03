import CenteredFejerCoefficients
import LogCutoffPeakMass

open Finset

namespace Goldbach.PrivateResearch

private theorem translated_variation_le (A : ℤ → ℝ) {V : ℝ}
    (hV : ∀ I : Finset ℤ, ∑ u ∈ I, |A (u + 1) - A u| ≤ V)
    (I : Finset ℤ) (z : ℤ) :
    (∑ u ∈ I, |A (u + z + 1) - A (u + z)|) ≤ V := by
  have h := hV (I.image (fun u => u + z))
  rw [sum_image (fun a _ b _ hab => add_right_cancel hab)] at h
  exact h

private theorem forward_variation_le (A : ℤ → ℝ) {V : ℝ}
    (hV : ∀ I : Finset ℤ, ∑ u ∈ I, |A (u + 1) - A u| ≤ V)
    (I : Finset ℤ) (k : ℕ) :
    (∑ u ∈ I, |A (u + k) - A u|) ≤ (k : ℝ) * V := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ ∑ u ∈ I, (|A (u + k + 1) - A (u + k)| + |A (u + k) - A u|) := by
        apply sum_le_sum
        intro u _
        simpa only [Nat.cast_succ, ← add_assoc] using
          abs_sub_le (A (u + k + 1)) (A (u + k)) (A u)
      _ = _ := sum_add_distrib
      _ ≤ V + (k : ℝ) * V := add_le_add (translated_variation_le A hV I k) ih
      _ = _ := by push_cast; ring

/-- Discrete total variation controls the change under any integer translation
and on any finite set of testing indices. -/
theorem integer_translation_l1_le_variation (A : ℤ → ℝ) {V : ℝ}
    (hV : ∀ I : Finset ℤ, ∑ u ∈ I, |A (u + 1) - A u| ≤ V)
    (I : Finset ℤ) (v : ℤ) :
    (∑ u ∈ I, |A (u - v) - A u|) ≤ (v.natAbs : ℝ) * V := by
  by_cases hv : 0 ≤ v
  · have h := forward_variation_le A hV (I.image (fun u => u - v)) v.natAbs
    have hInjective (a : ℤ) (_ : a ∈ I) (b : ℤ) (_ : b ∈ I)
        (hab : a - v = b - v) : a = b := by omega
    rw [sum_image hInjective] at h
    have hNat : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv
    simpa only [hNat, sub_add_cancel, abs_sub_comm] using h
  · have hNat := Int.natAbs_of_nonneg (show 0 ≤ -v by omega)
    rw [Int.natAbs_neg] at hNat
    simpa only [hNat, ← sub_eq_add_neg] using forward_variation_le A hV I v.natAbs

/-- This takes the place of the convolution difference at one spatial index.
The kernel is indexed in units of its shift lattice. -/
noncomputable def localWeightCommutator
    (A : ℤ → ℝ) (E : ℤ → ℂ) (U : Finset ℤ) (κ : ℤ → ℝ) (h : ℤ) : ℂ :=
  ∑ v ∈ U, (κ v : ℂ) * ((A (h - v) - A h : ℝ) : ℂ) * E (h - v)

/-- The two-sided support condition concerns every shifted value of E sampled by
the finite convolution. -/
theorem finite_localWeightCommutator_l1_le
    (A : ℤ → ℝ) (E : ℤ → ℂ) (I U : Finset ℤ) (κ : ℤ → ℝ) {V K : ℝ}
    (hV : ∀ S : Finset ℤ, ∑ h ∈ S, |A (h + 1) - A h| ≤ V)
    (hκ : ∀ v ∈ U, 0 ≤ κ v) (hK : 0 ≤ K)
    (hE : ∀ h ∈ I, ∀ v ∈ U, ‖E (h - v)‖ ≤ K) :
    (∑ h ∈ I, ‖localWeightCommutator A E U κ h‖) ≤
      K * V * ∑ v ∈ U, κ v * (v.natAbs : ℝ) := by
  have hPoint (h : ℤ) (hh : h ∈ I) :
      ‖localWeightCommutator A E U κ h‖ ≤
        K * ∑ v ∈ U, κ v * |A (h - v) - A h| := by
    unfold localWeightCommutator
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hκ v hv), mul_comm K]
    exact mul_le_mul_of_nonneg_left (hE h hh v hv) (mul_nonneg (hκ v hv) (abs_nonneg _))
  calc
    _ ≤ ∑ h ∈ I, K * ∑ v ∈ U, κ v * |A (h - v) - A h| := sum_le_sum hPoint
    _ = K * ∑ v ∈ U, κ v * ∑ h ∈ I, |A (h - v) - A h| := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ K * ∑ v ∈ U, κ v * ((v.natAbs : ℝ) * V) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
        (integer_translation_l1_le_variation A hV I v) (hκ v hv)
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro v _
      ring

/-- If the kernel is a probability supported within radius R, its first
moment is at most R. The phases may depend jointly on grid point and lag. -/
theorem finite_localWeightCommutator_grid_le
    (A : ℤ → ℝ) (E : ℤ → ℂ) (I U : Finset ℤ) (J : Finset ℕ) (κ : ℤ → ℝ)
    (phase : ℕ → ℤ → ℂ) {V K R : ℝ}
    (hV : ∀ S : Finset ℤ, ∑ h ∈ S, |A (h + 1) - A h| ≤ V)
    (hV0 : 0 ≤ V) (hκ : ∀ v ∈ U, 0 ≤ κ v) (hMass : (∑ v ∈ U, κ v) = 1)
    (hRadius : ∀ v ∈ U, (v.natAbs : ℝ) ≤ R)
    (hK : 0 ≤ K) (hE : ∀ h ∈ I, ∀ v ∈ U, ‖E (h - v)‖ ≤ K)
    (hPhase : ∀ j ∈ J, ∀ h ∈ I, ‖phase j h‖ ≤ 1) :
    |∑ j ∈ J, (∑ h ∈ I, localWeightCommutator A E U κ h * phase j h).re| ≤
      (J.card : ℝ) * (K * V * R) := by
  have hMoment : (∑ v ∈ U, κ v * (v.natAbs : ℝ)) ≤ R := calc
    _ ≤ ∑ v ∈ U, κ v * R :=
      sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hRadius v hv) (hκ v hv))
    _ = _ := by rw [← sum_mul, hMass, one_mul]
  have hNorm := (finite_localWeightCommutator_l1_le A E I U κ hV hκ hK hE).trans
    (mul_le_mul_of_nonneg_left hMoment (mul_nonneg hK hV0))
  have hSingle (j : ℕ) (hj : j ∈ J) :
      |(∑ h ∈ I, localWeightCommutator A E U κ h * phase j h).re| ≤ K * V * R := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    exact (sum_le_sum (fun h hh => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hPhase j hj h hh))).trans hNorm
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hSingle).trans_eq (by
    rw [sum_const, nsmul_eq_mul]))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integer_translation_l1_le_variation
#print axioms Goldbach.PrivateResearch.finite_localWeightCommutator_grid_le
