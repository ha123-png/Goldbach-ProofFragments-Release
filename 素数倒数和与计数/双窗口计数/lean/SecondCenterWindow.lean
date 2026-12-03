import LmoPageAnchorFinal
import GridLiEnvelope
import AffineShortGroup

namespace MertensSecondCenter

open Real Set MertensPiPsi MertensHighSquares

private abbrev center : ℕ := 717162635263
private abbrev centerCount : ℕ := 27313039356
private abbrev left : ℕ := 717161916518
private abbrev affineLeft : ℕ := 717161916531
private abbrev right : ℕ := 717164926069
private abbrev allowance : ℕ := 137242

private theorem center_exact : Nat.primeCounting center = centerCount :=
  MertensLmoPage.actualAnchor_primeCounting_exact

private theorem budget_from_upper_log {a b r ell : ℕ} (ha : gridLiStart ≤ a)
    (hab : a ≤ b) (hb : b ≤ gridLiEnd) (hRoot : r^2 ≤ a)
    (hLog : gridLogUpper b ≤ ell)
    (hInt : (allowance : ℝ) * (ell / (gridLogScale : ℝ)) ≤
      2964e-9 * a + 1.914 * r - 28) :
    (allowance : ℝ) * log (b : ℝ) ≤ highCountDeficit 1.914 a := by
  have hU := (grid_log_bounds b (ha.trans hab) hb).2.1
  have hU' : log (b : ℝ) ≤ (ell : ℝ) / gridLogScale :=
    hU.trans (div_le_div_of_nonneg_right (by exact_mod_cast hLog) (by positivity))
  have hr : (r : ℝ) ≤ √(a : ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hRoot)
  have hs := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 1.914)
  calc
    _ ≤ (allowance : ℝ) * (ell / (gridLogScale : ℝ)) :=
      mul_le_mul_of_nonneg_left hU' (Nat.cast_nonneg _)
    _ ≤ _ := hInt.trans (by unfold highCountDeficit; linarith only [hs])

private theorem left_budget :
    (allowance : ℝ) * log (center : ℝ) ≤ highCountDeficit 1.914 left :=
  budget_from_upper_log (r := 846854) (ell := 27298568488910697)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num [left, allowance, gridLogScale])

private theorem right_budget :
    (allowance : ℝ) * log (right : ℝ) ≤ highCountDeficit 1.914 center :=
  budget_from_upper_log (r := 846854) (ell := 27298571683168499)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num [center, allowance, gridLogScale])

private theorem from_count_bound {n : ℕ} (hn : 2 ≤ n)
    (h : li standardOffset n - highCountDeficit 1.914 n / log n ≤ (Nat.primeCounting n : ℝ)) :
    RelaxedHighCountBound 1.914 n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hLog := log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hnR)
  have hd : -(highCountDeficit 1.914 n / log n) ≤ discrepancy standardOffset n := by
    unfold discrepancy piCount
    rw [Nat.floor_natCast]
    linarith only [h]
  have hh := mul_le_mul_of_nonneg_right hd hLog.le
  rw [neg_mul, div_mul_cancel₀ _ hLog.ne'] at hh
  exact hh

private theorem li_monotone_from_two : MonotoneOn (li standardOffset) (Ici 2) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 / log x)
    (convex_Ici _) (fun x hx => (li_hasDerivAt standardOffset hx).continuousAt.continuousWithinAt)
    (fun x hx => (li_hasDerivAt standardOffset (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx2 : (2 : ℝ) ≤ x := interior_subset hx
  exact one_div_nonneg.mpr (log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hx2)).le

private theorem left_segment {u v C e : ℕ} (hu : left ≤ u) (hv : v ≤ center)
    (hLoss : 30656102400 * (center - u) + 76858041073152 < 200560490130 * (e + 1))
    (hC : C + e ≤ centerCount) (hLi : gridLiUpper v ≤ C + allowance)
    (n : ℕ) (hn : u ≤ n) (hn' : n ≤ v) : RelaxedHighCountBound 1.914 n := by
  have hUC : u ≤ center := hn.trans (hn'.trans hv)
  have hU31 := (by decide : 31 ≤ left).trans hu
  have hi := MertensShortPrimeInterval.prime_counting_interval_31 hU31 hUC
  have he : Nat.primeCounting center - Nat.primeCounting u ≤ e :=
    Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by decide : 0 < 200560490130)).mp (hi.trans_lt hLoss))
  have hm := Nat.monotone_primeCounting hUC
  rw [center_exact] at he hm
  have hC' : C ≤ Nat.primeCounting u := by omega
  have hCount : (C : ℝ) ≤ Nat.primeCounting n := by
    exact_mod_cast hC'.trans (Nat.monotone_primeCounting hn)
  have hn2 := (by decide : 2 ≤ left).trans (hu.trans hn)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn'R : (n : ℝ) ≤ v := by exact_mod_cast hn'
  have hl := li_monotone_from_two hnR (hnR.trans hn'R) hn'R
  have hUL := (grid_li_bounds v ((by decide : gridLiStart ≤ left).trans
    (hu.trans (hn.trans hn'))) (hv.trans (by decide : center ≤ gridLiEnd))).1
  have hInt : (gridLiUpper v : ℝ) ≤ (C : ℝ) + allowance := by exact_mod_cast hLi
  have hK := group_allowance_of_endpoints (by decide : 2 ≤ left)
    (by norm_num : (0 : ℝ) ≤ 1.914) left_budget n (hu.trans hn) (hn'.trans hv)
  apply from_count_bound hn2
  exact sub_le_iff_le_add.mpr ((hl.trans (hUL.trans hInt)).trans (add_le_add hCount hK))

private def eleven : ShortPrimeModel :=
  ShortPrimeModel.of_scaled 31 200560490130 30656102400 76858041073152 (by decide)
    MertensShortPrimeInterval.prime_counting_interval_31

private theorem left_affine (n : ℕ) (hn : affineLeft ≤ n) (hn' : n ≤ center) :
    RelaxedHighCountBound 1.914 n := by
  let I : ℝ := (27313066355 : ℝ) - allowance
  let s : ℝ := 1 / 27
  have ha : 2 ≤ affineLeft := by decide
  have hULog : 27000000000000000 ≤ gridLogLower affineLeft := by decide +kernel
  have hLow := (grid_log_bounds affineLeft (by decide) (by decide)).1
  have hL : (27 : ℝ) ≤ log (affineLeft : ℝ) := by
    apply le_trans _ hLow
    have hh := div_le_div_of_nonneg_right
      (by exact_mod_cast hULog : (27000000000000000 : ℝ) ≤ gridLogLower affineLeft)
      (by positivity : (0 : ℝ) ≤ gridLogScale)
    norm_num [gridLogScale] at hh
    exact hh
  have hU : li standardOffset (affineLeft : ℝ) ≤ 27313066355 :=
    (grid_li_bounds affineLeft (by decide) (by decide)).1.trans
      (by exact_mod_cast (show gridLiUpper affineLeft ≤ 27313066355 by decide +kernel))
  have hK : (allowance : ℝ) * log (center : ℝ) ≤ highCountDeficit 1.914 affineLeft :=
    budget_from_upper_log (r := 846854) (ell := 27298568488910697)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by norm_num [affineLeft, allowance, gridLogScale])
  have ht : li standardOffset n - highCountDeficit 1.914 n / log n ≤ macroLine affineLeft I s n :=
    macroLine_upper_of_tangent ha hn hn' (by norm_num) (by norm_num) hL hU le_rfl hK
  have hStart : eleven.first ≤ n := (by decide : eleven.first ≤ affineLeft).trans hn
  have hCount := intervalRight_le_primeCounting eleven hStart hn' center_exact.ge
  have hAt : macroLine affineLeft I s affineLeft ≤ intervalRight eleven center centerCount affineLeft := by
    norm_num [macroLine, intervalRight, I, s, affineLeft, center, centerCount, allowance,
      eleven, ShortPrimeModel.of_scaled, Rat.cast_div, Rat.cast_natCast]
  have hs : s ≤ (eleven.rho : ℝ) := by
    norm_num [s, eleven, ShortPrimeModel.of_scaled, Rat.cast_div, Rat.cast_natCast]
  have hnR : (affineLeft : ℝ) ≤ n := by exact_mod_cast hn
  have hdiff := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hnR)
  have hline : macroLine affineLeft I s n =
      macroLine affineLeft I s affineLeft + s * ((n : ℝ) - affineLeft) := by
    unfold macroLine
    ring
  have hright : intervalRight eleven center centerCount n =
      intervalRight eleven center centerCount affineLeft + (eleven.rho : ℝ) * ((n : ℝ) - affineLeft) := by
    unfold intervalRight
    ring
  have hcmp : macroLine affineLeft I s n ≤ intervalRight eleven center centerCount n := by
    rw [hline, hright]
    exact add_le_add hAt hdiff
  exact from_count_bound (ha.trans hn) (ht.trans (hcmp.trans hCount))

private theorem right_window (n : ℕ) (hn : center + 1 ≤ n) (hn' : n ≤ right) :
    RelaxedHighCountBound 1.914 n := by
  have hCount : centerCount ≤ Nat.primeCounting (center + 1 - 1) := by
    simpa only [Nat.add_sub_cancel] using center_exact.ge
  have hLI : gridLiUpper right ≤ centerCount + allowance := by decide +kernel
  apply strict_prefix_group_of_right (β := 1.914) (K := (allowance : ℝ))
    (u := center + 1) (v := right) (by decide) hCount _ _ n hn hn'
  · intro m hm hm'
    exact group_allowance_of_endpoints (by decide : 2 ≤ center)
      (by norm_num : (0 : ℝ) ≤ 1.914) right_budget m (by omega) hm'
  · exact (grid_li_bounds right (by decide) (by decide)).1.trans (by exact_mod_cast hLI)

/-- The closed window around the one exact ordinary prime-count anchor. -/
theorem window_count {n : ℕ} (hl : 717161916518 ≤ n) (hr : n ≤ 717164926069) :
    RelaxedHighCountBound 1.914 n := by
  by_cases hn : 717162635264 ≤ n
  · exact right_window n hn hr
  by_cases hL : 717161916531 ≤ n
  · exact left_affine n hL (show n ≤ 717162635263 by omega)
  by_cases hM : 717161916526 ≤ n
  · exact left_segment (u := 717161916526) (v := 717161916530)
      (C := 27312929113) (e := 110243) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide +kernel) n hM (by omega)
  · exact left_segment (u := 717161916518) (v := 717161916525)
      (C := 27312929112) (e := 110244) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide +kernel) n hl (by omega)

end MertensSecondCenter

#print axioms MertensSecondCenter.window_count
