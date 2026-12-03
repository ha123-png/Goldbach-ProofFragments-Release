import FejerFiniteSpectrum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped BigOperators

namespace Goldbach.PrivateResearch

private theorem finEquiv_eq_natCast (M : ℕ) [NeZero M] (j : Fin M) :
    ZMod.finEquiv M j = (j.val : ZMod M) := by
  have h : (ZMod.finEquiv M j).val = j.val := by
    cases M with
    | zero => exact j.elim0
    | succ M => rfl
  rw [← h, ZMod.natCast_zmod_val]

private theorem gridChar_eq_phase (M : ℕ) [NeZero M] (d : ℤ) (j : ℕ) :
    ZMod.stdAddChar ((d : ZMod M) * (j : ZMod M)) = integerFourierPhase d ((j : ℝ) / M) := by
  have h := ZMod.stdAddChar_coe (N := M) (d * (j : ℤ))
  push_cast at h
  rw [h, integerFourierPhase]
  congr 1
  push_cast
  ring

/-- Exact Fourier orthogonality on the equally spaced grid. -/
theorem sum_grid_integerFourierPhase (M : ℕ) (hM : 0 < M) (d : ℤ) :
    (∑ j ∈ Finset.range M, integerFourierPhase d ((j : ℝ) / M)) =
      if (d : ZMod M) = 0 then (M : ℂ) else 0 := by
  let _ : NeZero M := ⟨hM.ne'⟩
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin M, ZMod.stdAddChar ((d : ZMod M) * ZMod.finEquiv M j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [finEquiv_eq_natCast, gridChar_eq_phase]
    _ = ∑ j : ZMod M, ZMod.stdAddChar ((d : ZMod M) * j) :=
      (ZMod.finEquiv M).toEquiv.sum_comp fun j => ZMod.stdAddChar ((d : ZMod M) * j)
    _ = _ := by
      by_cases hd : (d : ZMod M) = 0
      · simp [hd, ZMod.card, nsmul_eq_mul]
      · rw [ite_eq_right hd]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M hd)

private theorem integerFourierPhase_sub_time (d : ℤ) (t u : ℝ) :
    integerFourierPhase d (t - u) = integerFourierPhase d t * integerFourierPhase (-d) u := by
  unfold integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sum_grid_phase_difference {M : ℕ} (hM : 0 < M) {k l : ℕ} (hk : k < M) (hl : l < M) :
    (∑ j ∈ Finset.range M, integerFourierPhase ((l : ℤ) - (k : ℤ)) ((j : ℝ) / M)) =
      if k = l then (M : ℂ) else 0 := by
  rw [sum_grid_integerFourierPhase M hM]
  by_cases hkl : k = l
  · simp [hkl]
  have hCast : (l : ZMod M) - (k : ZMod M) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply hkl
    simpa only [ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hk] using
      (congrArg ZMod.val he).symm
  have hNe : ((((l : ℤ) - (k : ℤ)) : ℤ) : ZMod M) ≠ 0 := by
    simpa only [Int.cast_sub, Int.cast_natCast] using hCast
  rw [ite_eq_right hNe, ite_eq_right hkl]

/-- The full set of normalized Fejér translates is a partition of unity. -/
theorem normalizedFejer_grid_sum_eq_one {M : ℕ} (hM : 0 < M) (t : ℝ) :
    (∑ j ∈ Finset.range M, normalizedFejer M (t - (j : ℝ) / M)) = 1 := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_one, Complex.ofReal_sum, normalizedFejer_coe_eq_pairSum, ← Finset.sum_div]
  apply (div_eq_iff (pow_ne_zero 2 hMC)).mpr
  rw [one_mul]
  simp_rw [integerFourierPhase_sub_time, neg_sub]
  calc
    _ = ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M, ∑ j ∈ Finset.range M,
        integerFourierPhase ((k : ℤ) - (l : ℤ)) t *
          integerFourierPhase ((l : ℤ) - (k : ℤ)) ((j : ℝ) / M) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ _k ∈ Finset.range M, (M : ℂ) := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        _ = ∑ l ∈ Finset.range M, if k = l then (M : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [← Finset.mul_sum, sum_grid_phase_difference hM (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)]
          by_cases h : k = l
          · simp [h, integerFourierPhase]
          · simp [h]
        _ = _ := by rw [Finset.sum_ite_eq, ite_eq_left hk]
    _ = _ := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two]

/-- Selecting any of the grid nodes gives a mask with values in `[0, 1]`. -/
theorem normalizedFejer_grid_partial_nonneg_le_one {M : ℕ} (hM : 0 < M)
    (J : Finset ℕ) (hJ : J ⊆ Finset.range M) (t : ℝ) :
    0 ≤ (∑ j ∈ J, normalizedFejer M (t - (j : ℝ) / M)) ∧
      (∑ j ∈ J, normalizedFejer M (t - (j : ℝ) / M)) ≤ 1 := by
  exact ⟨Finset.sum_nonneg (fun _ _ => normalizedFejer_nonneg _ _),
    (Finset.sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => normalizedFejer_nonneg _ _)).trans_eq
      (normalizedFejer_grid_sum_eq_one hM t)⟩

private theorem integral_shifted_integerFourierPhase (d : ℤ) (a : ℝ) :
    (∫ t in (0 : ℝ)..1, integerFourierPhase d (t - a)) = if d = 0 then 1 else 0 := by
  simp_rw [integerFourierPhase_sub_time]
  rw [intervalIntegral.integral_mul_const, intervalIntegral_integerFourierPhase]
  by_cases hd : d = 0 <;> simp [hd, integerFourierPhase]

/-- Every translate of the normalized kernel has mean `1/M`. -/
theorem integral_normalizedFejer_translate {M : ℕ} (hM : 0 < M) (a : ℝ) :
    (∫ t in (0 : ℝ)..1, normalizedFejer M (t - a)) = 1 / (M : ℝ) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [normalizedFejer_coe_eq_pairSum]
  rw [intervalIntegral.integral_div]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have hCont (d : ℤ) : Continuous (fun t : ℝ => integerFourierPhase d (t - a)) := by
    unfold integerFourierPhase
    fun_prop
  have hContRow (k : ℕ) : Continuous (fun t : ℝ =>
      ∑ l ∈ Finset.range M, integerFourierPhase ((k : ℤ) - (l : ℤ)) (t - a)) :=
    continuous_finsetSum _ (fun l _ => hCont ((k : ℤ) - (l : ℤ)))
  have hCount :
      (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        integerFourierPhase ((k : ℤ) - (l : ℤ)) (t - a)) = (M : ℂ) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hContRow k).intervalIntegrable ..)]
    calc
      _ = ∑ _k ∈ Finset.range M, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [intervalIntegral.integral_finsetSum
          (fun (l : ℕ) _ => (hCont ((k : ℤ) - (l : ℤ))).intervalIntegrable ..)]
        simp_rw [integral_shifted_integerFourierPhase, sub_eq_zero, Nat.cast_inj]
        rw [Finset.sum_ite_eq, ite_eq_left hk]
      _ = _ := by simp [Finset.sum_const, Finset.card_range]
  rw [hCount, pow_two, div_mul_eq_div_div, div_self hMC]

/-- The integral of the selected mask equals the fraction of grid nodes selected. -/
theorem integral_normalizedFejer_grid_partial {M : ℕ} (hM : 0 < M) (J : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, ∑ j ∈ J, normalizedFejer M (t - (j : ℝ) / M)) = (J.card : ℝ) / M := by
  have hContinuous (j : ℕ) : Continuous (fun t : ℝ => normalizedFejer M (t - (j : ℝ) / M)) := by
    unfold normalizedFejer OAI.Problem337.RealPhase.phase
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hContinuous j).intervalIntegrable ..)]
  simp_rw [integral_normalizedFejer_translate hM]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.normalizedFejer_grid_sum_eq_one
#print axioms Goldbach.PrivateResearch.normalizedFejer_grid_partial_nonneg_le_one
#print axioms Goldbach.PrivateResearch.integral_normalizedFejer_grid_partial
