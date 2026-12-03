import CenteredFejerCoefficients
import SlidingFejerLagWindow
import SharpPolynomialParseval

open Finset MeasureTheory OAI.Problem337
open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

private theorem lagWindowPhase_mul_conj (k l : ℕ) (t : ℝ) :
    integerFourierPhase (k : ℤ) t * conj (integerFourierPhase (l : ℤ) t) =
      integerFourierPhase ((k : ℤ) - (l : ℤ)) t := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem lagWindow_double_sum_eq_norm (S : Finset ℕ) (d : ℕ → ℂ) :
    (∑ k ∈ S, ∑ l ∈ S, (d k * conj (d l)).re) = ‖∑ k ∈ S, d k‖ ^ 2 := by
  have h := congrArg Complex.re (Complex.mul_conj' (∑ k ∈ S, d k))
  rw [map_sum, sum_mul, Finset.sum_congr rfl (fun _ _ => mul_sum ..)] at h
  simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- The Fejer energy at a single grid point is exactly the squared short-window sum
averaged with the normalization given by the window length. -/
theorem normalizedFejer_grid_energy_eq_window_sq (n M j : ℕ) (hM : 0 < M)
    (c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, normalizedFejer M (t - (j : ℝ) / M) *
      ‖∑ m ∈ range (n + 1), c m * integerFourierPhase (m : ℤ) t‖ ^ 2) =
      (∑ b ∈ slidingWindowStarts n M,
        ‖∑ m ∈ slidingWindowIndices n M b, c m *
          integerFourierPhase (m : ℤ) ((j : ℝ) / M)‖ ^ 2) / (M : ℝ) ^ 2 := by
  let d (m : ℕ) : ℂ := c m * integerFourierPhase (m : ℤ) ((j : ℝ) / M)
  let G (k l : ℕ) : ℝ := (d k * conj (d l)).re
  let w (t : ℝ) : ℝ := normalizedFejer M (t - (j : ℝ) / M)
  have hw : shiftedFejerPowerSum M {j} 1 = w := by ext t; simp [shiftedFejerPowerSum, w]
  have hCont : Continuous w := hw ▸ continuous_shiftedFejerPowerSum M {j} 1
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hMoment (h : ℤ) : intervalWeightFourierMoment w h =
      ((triangularLagWeight M h / (M : ℝ) : ℝ) : ℂ) *
        integerFourierPhase h ((j : ℝ) / M) := by
    rw [← hw, intervalWeightFourierMoment_shiftedFejerPower_eq_coeff, sum_singleton,
      centeredFejerPowerCoeff_one, centeredFejerBaseCoeff_eq_triangle, triangularLagWeight]
    congr 2
    field_simp
  change (∫ t in (0 : ℝ)..1, w t * _) = _
  rw [interval_weighted_fourier_energy_eq w hCont _ (fun m : ℕ => (m : ℤ)) c]
  simp_rw [hMoment]
  calc
    _ = triangularGramSum n M G / (M : ℝ) := by
      unfold triangularGramSum
      simp only [sum_div]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro l _
      have hTerm :
          c k * conj (c l) * (((triangularLagWeight M ((k : ℤ) - (l : ℤ)) / (M : ℝ) : ℝ) : ℂ) *
            integerFourierPhase ((k : ℤ) - (l : ℤ)) ((j : ℝ) / M)) =
          ((triangularLagWeight M ((k : ℤ) - (l : ℤ)) / (M : ℝ) : ℝ) : ℂ) *
            (d k * conj (d l)) := by
        simp only [d, map_mul, ← lagWindowPhase_mul_conj k l ((j : ℝ) / M)]
        ring
      rw [hTerm, Complex.re_ofReal_mul]
      dsimp only [G]
      ring
    _ = _ := by
      rw [triangularGramSum_eq_window_average hM]
      simp_rw [G, lagWindow_double_sum_eq_norm, d]
      rw [div_div, pow_two]

/-- A power-64 Fejer packet is bounded by the sum of these sliding-window energies
over the very same selected set of grid points. -/
theorem fejerPow64_grid_energy_le_window_sq (n M : ℕ) (hM : 0 < M) (J : Finset ℕ)
    (c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t *
      ‖∑ m ∈ range (n + 1), c m * integerFourierPhase (m : ℤ) t‖ ^ 2) ≤
      (∑ j ∈ J, ∑ b ∈ slidingWindowStarts n M,
        ‖∑ m ∈ slidingWindowIndices n M b, c m *
          integerFourierPhase (m : ℤ) ((j : ℝ) / M)‖ ^ 2) / (M : ℝ) ^ 2 := by
  let W (r : ℕ) := shiftedFejerPowerSum M J r
  let E (t : ℝ) : ℝ := ‖∑ m ∈ range (n + 1), c m * integerFourierPhase (m : ℤ) t‖ ^ 2
  have hE : Continuous E := by
    unfold E integerFourierPhase
    fun_prop
  have hw (t : ℝ) : W 64 t ≤ W 1 t := by
    simpa only [W, shiftedFejerPowerSum, pow_one] using
      (fejer_weight_between_zero_and_grid hM J t).2
  have hterm (j : ℕ) : Continuous (fun t =>
      normalizedFejer M (t - (j : ℝ) / M) * E t) := by
    have h : (fun t => normalizedFejer M (t - (j : ℝ) / M)) =
        shiftedFejerPowerSum M {j} 1 := by ext t; simp [shiftedFejerPowerSum]
    have hc : Continuous (fun t => normalizedFejer M (t - (j : ℝ) / M)) :=
      h.symm ▸ continuous_shiftedFejerPowerSum M {j} 1
    exact hc.mul hE
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, W 1 t * E t :=
      intervalIntegral.integral_mono_on zero_le_one
        (((continuous_shiftedFejerPowerSum M J 64).mul hE).intervalIntegrable ..)
        (((continuous_shiftedFejerPowerSum M J 1).mul hE).intervalIntegrable ..)
        (fun t _ => mul_le_mul_of_nonneg_right (hw t) (sq_nonneg _))
    _ = ∑ j ∈ J, ∫ t in (0 : ℝ)..1,
        normalizedFejer M (t - (j : ℝ) / M) * E t := by
      simp only [W, shiftedFejerPowerSum, pow_one, sum_mul]
      exact intervalIntegral.integral_finsetSum (fun j _ => (hterm j).intervalIntegrable ..)
    _ = _ := by
      rw [sum_div]
      exact sum_congr rfl (fun j _ => normalizedFejer_grid_energy_eq_window_sq n M j hM c)


/-- At all grid points together the normalized short-window squares give Parseval
with exactly the factor arising from the window length. -/
theorem full_grid_window_sq_eq (n M : ℕ) (hM : 0 < M) (c : ℕ → ℂ) :
    (∑ j ∈ range M, ∑ b ∈ slidingWindowStarts n M,
      ‖∑ m ∈ slidingWindowIndices n M b, c m *
        integerFourierPhase (m : ℤ) ((j : ℝ) / M)‖ ^ 2) =
      (M : ℝ) ^ 2 * ∑ m ∈ range (n + 1), ‖c m‖ ^ 2 := by
  let E (t : ℝ) : ℝ := ‖∑ m ∈ range (n + 1), c m * integerFourierPhase (m : ℤ) t‖ ^ 2
  have hE : Continuous E := by
    unfold E integerFourierPhase
    fun_prop
  have hterm (j : ℕ) : Continuous (fun t =>
      normalizedFejer M (t - (j : ℝ) / M) * E t) := by
    have h : (fun t => normalizedFejer M (t - (j : ℝ) / M)) =
        shiftedFejerPowerSum M {j} 1 := by ext t; simp [shiftedFejerPowerSum]
    have hc : Continuous (fun t => normalizedFejer M (t - (j : ℝ) / M)) :=
      h.symm ▸ continuous_shiftedFejerPowerSum M {j} 1
    exact hc.mul hE
  have hGrid :
      (∑ j ∈ range M, ∫ t in (0 : ℝ)..1, normalizedFejer M (t - (j : ℝ) / M) * E t) =
        ∫ t in (0 : ℝ)..1, E t := by
    rw [← intervalIntegral.integral_finsetSum (fun j _ => (hterm j).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro t _
    change (∑ j ∈ range M, normalizedFejer M (t - (j : ℝ) / M) * E t) = E t
    rw [← sum_mul, normalizedFejer_grid_sum_eq_one hM, one_mul]
  have hWin :
      (∑ j ∈ range M, ∫ t in (0 : ℝ)..1, normalizedFejer M (t - (j : ℝ) / M) * E t) =
        (∑ j ∈ range M, ∑ b ∈ slidingWindowStarts n M,
          ‖∑ m ∈ slidingWindowIndices n M b, c m *
            integerFourierPhase (m : ℤ) ((j : ℝ) / M)‖ ^ 2) / (M : ℝ) ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl (fun j _ => normalizedFejer_grid_energy_eq_window_sq n M j hM c)
  rw [hGrid] at hWin
  have hParseval : (∫ t in (0 : ℝ)..1, E t) = ∑ m ∈ range (n + 1), ‖c m‖ ^ 2 := by
    simpa only [E, integerFourierPhase, Int.cast_natCast, mul_assoc] using
      finite_polynomial_parseval (range (n + 1)) c
  rw [hParseval] at hWin
  exact ((eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hM.ne'))).mp hWin).symm.trans (mul_comm ..)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.normalizedFejer_grid_energy_eq_window_sq
#print axioms Goldbach.PrivateResearch.fejerPow64_grid_energy_le_window_sq
#print axioms Goldbach.PrivateResearch.full_grid_window_sq_eq

