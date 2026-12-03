import AnchorWindow1914Strict

namespace MertensAnchor1914

open Real MertensPiPsi MertensHighSquares

private theorem backward_allowance :
    (37897 : ℝ) * log (110485487615 : ℝ) ≤ highCountDeficit 1.914 110485409077 := by
  have hInt : gridLogUpper 110485487615 ≤ 25428150024420234 := by decide +kernel
  have hLog := (grid_log_bounds 110485487615 (by decide) (by decide)).2.1.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hInt : (gridLogUpper 110485487615 : ℝ) ≤
      (25428150024420234 : ℝ)) (by positivity))
  have hRoot : (332393 : ℝ) ≤ √(110485409077 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  calc
    _ ≤ (37897 : ℝ) * (25428150024420234 / (gridLogScale : ℝ)) :=
      mul_le_mul_of_nonneg_left hLog (by norm_num)
    _ ≤ 2964e-9 * (110485409077 : ℝ) + 1.914 * 332393 - 28 := by norm_num [gridLogScale]
    _ ≤ _ := by unfold highCountDeficit; linarith only [hRoot]

private theorem backward_segment {u v C : ℕ}
    (hu : 110485409077 ≤ u) (hv : v ≤ 110485487615)
    (hw : C + 480 * ((110485487615 - (u-1))/2310+1) ≤ 4531196877)
    (hLi : gridLiUpper v ≤ C + 37897)
    (n : ℕ) (hl : u ≤ n) (hr : n ≤ v) : RelaxedHighCountBound 1.914 n := by
  have hW : 2310 ≤ u-1 := (by decide : 2310 ≤ 110485409077-1).trans (Nat.sub_le_sub_right hu 1)
  have hq : u-1 ≤ 110485487615 := (Nat.sub_le u 1).trans (hl.trans (hr.trans hv))
  have h := Nat.primeCounting_add_le (a := 2310) (k := u - 1) (by decide) hW
    (110485487615 - (u-1))
  rw [show (u-1) + (110485487615 - (u-1)) = 110485487615 by
      simpa only [Nat.add_comm] using Nat.sub_add_cancel hq,
    show Nat.totient 2310 = 480 by decide +kernel, MertensFirstAnchor.first_actual_prime_count] at h
  have hC : C ≤ Nat.primeCounting (u-1) := Nat.le_of_add_le_add_right (hw.trans h)
  have hvLow : gridLiStart ≤ v := (by decide : gridLiStart ≤ 110485409077).trans
    ((hu.trans hl).trans hr)
  have hvHigh := hv.trans (by decide : 110485487615 ≤ gridLiEnd)
  apply strict_prefix_group_of_right ((by decide : 2 ≤ 110485409077).trans hu) hC (K := (37897 : ℝ)) _ _ n hl hr
  · intro m hm hm'
    exact group_allowance_of_endpoints (by decide : 2 ≤ 110485409077)
      (by norm_num : (0 : ℝ) ≤ 1.914) backward_allowance m (hu.trans hm) (hm'.trans hv)
  · exact (grid_li_bounds v hvLow hvHigh).1.trans (by exact_mod_cast hLi)

theorem extended_count_both_sides {n : ℕ} (hl : 110485409077 ≤ n)
    (hr : n ≤ 110485903070) : RelaxedHighCountBound 1.914 n := by
  by_cases h : 110485487615 ≤ n
  · exact extended_count h hr
  by_cases h₁ : 110485422937 ≤ n
  · exact backward_segment (u := 110485422937) (v := 110485487615) (C := 4531183437)
      (by decide) le_rfl (by decide +kernel) (by decide +kernel) n h₁ (by omega)
  by_cases h₂ : 110485411387 ≤ n
  · exact backward_segment (u := 110485411387) (v := 110485422936) (C := 4531181037)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) n h₂ (by omega)
  exact backward_segment (u := 110485409077) (v := 110485411386) (C := 4531180557)
    le_rfl (by decide) (by decide +kernel) (by decide +kernel) n hl (by omega)

theorem extended_strict_both_sides (F : ℝ → ℝ) (hp : PrimitiveIdentity F) (hb : PrimitiveBound F)
    (hs : SeedPsiBounds) (hπ : PiRHBound) (hm : MertensLimit) {n : ℕ}
    (hl : 110485409077 ≤ n) (hr : n ≤ 110485903070) (ht : TailBound n) : StrictTarget n :=
  high_from_count_1914 F hp hb hs hπ hm n
    ((by decide : 10^11 ≤ 110485409077).trans hl) (hr.trans (by decide)) ht
    (extended_count_both_sides hl hr)

end MertensAnchor1914

#print axioms MertensAnchor1914.extended_count_both_sides
#print axioms MertensAnchor1914.extended_strict_both_sides
