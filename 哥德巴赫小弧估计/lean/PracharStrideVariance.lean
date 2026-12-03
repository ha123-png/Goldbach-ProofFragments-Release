import Conjectures.Cuts.Task880472fb0b5daadb04b588fa

open Finset MeasureTheory
open scoped Classical Interval

noncomputable section

namespace Goldbach.Research.PracharStride

def residuePrefix (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0

def residueWindow (q : ℕ) (a : ZMod q) (x h : ℝ) : ℝ :=
  if IsUnit a then residuePrefix q a (x + h) - residuePrefix q a x - h / (q.totient : ℝ)
  else 0

theorem residueWindow_zero_twist (q : ℕ) (a : ZMod q) (x h : ℝ) :
    BalancedShiftedResidues.residueWindow q 0 x h a = (residueWindow q a x h : ℂ) := by
  have hp (t : ℝ) :
      BalancedShiftedResidues.residuePrefix q 0 t a = (residuePrefix q a t : ℂ) := by
    simp only [BalancedShiftedResidues.residuePrefix, residuePrefix, Complex.ofReal_zero,
      zero_mul, Complex.cpow_zero, mul_one, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs <;> simp
  have hPole (t : ℝ) : BalancedShiftedFixedSharp.polePrimitive 0 t = (t : ℂ) := by
    simp [BalancedShiftedFixedSharp.polePrimitive, BalancedShiftedSmoothed.pole, Complex.cpow_one]
  unfold BalancedShiftedResidues.residueWindow residueWindow
  split_ifs <;>
    simp only [hp, hPole, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_zero] <;> ring

theorem residueWindow_nat (q : ℕ) (a : ZMod q) (x h : ℕ) :
    residueWindow q a x h =
      if IsUnit a then
        (∑ n ∈ Finset.Ioc x (x+h),
          if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
            (h : ℝ) / (q.totient : ℝ)
      else 0 := by
  unfold residueWindow residuePrefix
  rw [← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast]
  have hEq : Finset.Ico (x+1) (x+h+1) = Finset.Ioc x (x+h) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_Ico_eq_sub _ (by omega : x+1 ≤ x+h+1), hEq]

theorem residueWindow_zero_twist_norm_sq (q : ℕ) (a : ZMod q) (x h : ℝ) :
    ‖BalancedShiftedResidues.residueWindow q 0 x h a‖ ^ 2 = (residueWindow q a x h) ^ 2 := by
  rw [residueWindow_zero_twist, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem window_square_integrable (q : ℕ) (a : ZMod q) {x y h : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t => (residueWindow q a t h) ^ 2) volume x y := by
  simpa only [residueWindow_zero_twist_norm_sq] using
    BalancedShiftedResidues.residue_integrable_sq q a 0 hx hxy hh

theorem additive_residue_variance (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (X h : ℝ),
      2 ≤ X → (q : ℝ) ≤ X → 1 ≤ h → h ≤ X / 3 →
      (∑ a : ZMod q, ∫ x in X..2*X, (residueWindow q a x h) ^ 2) ≤
        C * h * X * Real.log (24 * (q : ℝ) * X) ^ 2 := by
  obtain ⟨C, hC, hMean⟩ := BalancedShiftedResidues.residue_fixed_window_mean hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ X h hX hq hh hhX
  simpa only [residueWindow_zero_twist_norm_sq] using
    hMean q 0 X h hX hq (by simpa only [abs_zero] using sq_nonneg X) hh hhX

theorem residuePrefix_eq_on_cell {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ)
    (hx : (x : ZMod q) = a) {y : ℝ} (hy : y ∈ Set.Ico (x : ℝ) ((x : ℝ) + q)) :
    residuePrefix q a y = residuePrefix q a x := by
  have hy₀ : 0 ≤ y := (Nat.cast_nonneg x).trans hy.1
  have hxf : x ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy₀).2 hy.1
  have hyf : ⌊y⌋₊ < x + q := by
    have h := (Nat.floor_le hy₀).trans_lt hy.2
    exact_mod_cast h
  unfold residuePrefix
  rw [Nat.floor_natCast]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hxf)) ?_
  intro n hn hnx
  have hnf : n < ⌊y⌋₊ + 1 := Finset.mem_range.mp hn
  have hnx' : x < n := by
    have hk : ¬ n < x + 1 := fun hk => hnx (Finset.mem_range.mpr hk)
    omega
  apply if_neg
  intro hna
  have hcast : (x : ZMod q) = (n : ZMod q) := hx.trans hna.symm
  have hmod : x ≡ n [MOD q] := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
  have hdvd : q ∣ n-x := (Nat.modEq_iff_dvd' hnx'.le).mp hmod
  have hqle := Nat.le_of_dvd (Nat.sub_pos_of_lt hnx') hdvd
  omega

theorem residueWindow_eq_on_cell {q : ℕ} [NeZero q] (a : ZMod q) (x H : ℕ)
    (hx : (x : ZMod q) = a) {y : ℝ} (hy : y ∈ Set.Ico (x : ℝ) ((x : ℝ) + q)) :
    residueWindow q a y ((H*q : ℕ) : ℝ) = residueWindow q a x ((H*q : ℕ) : ℝ) := by
  have hxH : ((x+H*q : ℕ) : ZMod q) = a := by
    simp [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, hx]
  have hyH : y + ((H*q : ℕ) : ℝ) ∈
      Set.Ico ((x+H*q : ℕ) : ℝ) (((x+H*q : ℕ) : ℝ) + q) := by
    constructor <;> push_cast <;> linarith [hy.1, hy.2]
  have hRight :
      residuePrefix q a (y + ((H*q : ℕ) : ℝ)) =
        residuePrefix q a ((x : ℝ) + ((H*q : ℕ) : ℝ)) := by
    simpa only [Nat.cast_add] using residuePrefix_eq_on_cell a (x+H*q) hxH hyH
  unfold residueWindow
  rw [hRight, residuePrefix_eq_on_cell a x hx hy]

theorem cell_square_integral {q : ℕ} [NeZero q] (a : ZMod q) (x H : ℕ)
    (hx : (x : ZMod q) = a) :
    (∫ y in (x : ℝ)..((x : ℝ) + q), (residueWindow q a y ((H*q : ℕ) : ℝ)) ^ 2) =
      (q : ℝ) * (residueWindow q a x ((H*q : ℕ) : ℝ)) ^ 2 := by
  have hle : (x : ℝ) ≤ (x : ℝ) + q := le_add_of_nonneg_right (Nat.cast_nonneg q)
  calc
    _ = ∫ y in Set.Ico (x : ℝ) ((x : ℝ) + q),
        (residueWindow q a y ((H*q : ℕ) : ℝ)) ^ 2 := by
      rw [intervalIntegral.integral_of_le hle, integral_Ico_eq_integral_Ioc]
    _ = ∫ _ in Set.Ico (x : ℝ) ((x : ℝ) + q),
        (residueWindow q a x ((H*q : ℕ) : ℝ)) ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro y hy
      rw [residueWindow_eq_on_cell a x H hx hy]
    _ = _ := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const, smul_eq_mul]
      ring

theorem stride_square_integral {q : ℕ} [NeZero q] (a : ZMod q) (b H M : ℕ)
    (hb : 0 < b) (hr : (b : ZMod q) = a) :
    (q : ℝ) * (∑ j ∈ Finset.range M,
      (residueWindow q a ((b+j*q : ℕ) : ℝ) ((H*q : ℕ) : ℝ)) ^ 2) =
      ∫ y in (b : ℝ)..((b+M*q : ℕ) : ℝ), (residueWindow q a y ((H*q : ℕ) : ℝ)) ^ 2 := by
  let x (j : ℕ) : ℝ := ((b+j*q : ℕ) : ℝ)
  have hxs (j : ℕ) : x (j+1) = x j + q := by
    dsimp [x]
    push_cast
    ring
  have hx₀ (j : ℕ) : 0 < x j := by
    dsimp [x]
    exact_mod_cast (show 0 < b+j*q by omega)
  have hcast (j : ℕ) : ((b+j*q : ℕ) : ZMod q) = a := by
    simp [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, hr]
  calc
    _ = ∑ j ∈ Finset.range M, ∫ y in x j..x (j+1),
        (residueWindow q a y ((H*q : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hxs]
      exact (cell_square_integral a (b+j*q) H (hcast j)).symm
    _ = ∫ y in x 0..x M, (residueWindow q a y ((H*q : ℕ) : ℝ)) ^ 2 := by
      apply intervalIntegral.sum_integral_adjacent_intervals
      intro j hj
      apply window_square_integrable q a (hx₀ j) ?_ (Nat.cast_nonneg _)
      rw [hxs]
      exact le_add_of_nonneg_right (Nat.cast_nonneg q)
    _ = _ := by simp [x]

/-- Each residue is sampled at its own grid starts. The factor from the window
length H*q cancels the grid cell length q without a rounding term. -/
theorem same_residue_stride_variance (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (X H : ℕ) (b M : ZMod q → ℕ),
      2 ≤ X → 0 < H → 3*(H*q) ≤ X →
      (∀ a, (b a : ZMod q) = a) →
      (∀ a, X ≤ b a) → (∀ a, b a + M a*q ≤ 2*X) →
      (∑ a : ZMod q, ∑ j ∈ Finset.range (M a),
        (residueWindow q a ((b a+j*q : ℕ) : ℝ) ((H*q : ℕ) : ℝ)) ^ 2) ≤
        C * (H : ℝ) * (X : ℝ) * Real.log (24 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hMean⟩ := additive_residue_variance hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ X H b M hX hH hSize hb hLower hUpper
  have hq : 0 < q := NeZero.pos q
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hqx : q ≤ X := (Nat.le_mul_of_pos_left q hH).trans (by omega)
  have hh : (1 : ℝ) ≤ ((H*q : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hH.ne' hq.ne')
  have hh₃ : ((H*q : ℕ) : ℝ) ≤ (X : ℝ) / 3 := by
    have hc : (3 : ℝ) * ((H*q : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hSize
    linarith
  have hRow (a : ZMod q) :
      (q : ℝ) * (∑ j ∈ Finset.range (M a),
        (residueWindow q a ((b a+j*q : ℕ) : ℝ) ((H*q : ℕ) : ℝ)) ^ 2) ≤
          ∫ y in (X : ℝ)..2*(X : ℝ), (residueWindow q a y ((H*q : ℕ) : ℝ)) ^ 2 := by
    rw [stride_square_integral a (b a) H (M a) (by have := hLower a; omega) (hb a)]
    apply intervalIntegral.integral_mono_interval
    · exact_mod_cast hLower a
    · exact_mod_cast (Nat.le_add_right (b a) (M a*q))
    · exact_mod_cast hUpper a
    · exact Eventually.of_forall (fun _ => sq_nonneg _)
    · exact window_square_integrable q a (by linarith) (by linarith) (Nat.cast_nonneg _)
  have hBound := (Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (ZMod q))) =>
    hRow a).trans (hMean q X ((H*q : ℕ) : ℝ) hXr (by exact_mod_cast hqx) hh hh₃)
  rw [← Finset.mul_sum] at hBound
  have hFactor :
      C * ((H*q : ℕ) : ℝ) * (X : ℝ) * Real.log (24 * (q : ℝ) * (X : ℝ)) ^ 2 =
        (q : ℝ) * (C * (H : ℝ) * (X : ℝ) * Real.log (24 * (q : ℝ) * (X : ℝ)) ^ 2) := by
    push_cast
    ring
  rw [hFactor] at hBound
  exact le_of_mul_le_mul_left hBound (Nat.cast_pos.mpr hq)

end Goldbach.Research.PracharStride

#print axioms Goldbach.Research.PracharStride.additive_residue_variance
#print axioms Goldbach.Research.PracharStride.residueWindow_eq_on_cell
#print axioms Goldbach.Research.PracharStride.same_residue_stride_variance
