import BackwardAnchor1914
import ShortPrimeInterval

namespace MertensAnchor1914.SmallSlope

open Real MertensPiPsi MertensHighSquares

private theorem backward_allowance :
    (37897 : ℝ) * log (110485487615 : ℝ) ≤ highCountDeficit 1.914 110485370256 := by
  have hInt : gridLogUpper 110485487615 ≤ 25428150024420234 := by decide +kernel
  have hLog := (grid_log_bounds 110485487615 (by decide) (by decide)).2.1.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hInt : (gridLogUpper 110485487615 : ℝ) ≤
      (25428150024420234 : ℝ)) (by positivity))
  have hRoot : (332393 : ℝ) ≤ √(110485370256 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  calc
    _ ≤ (37897 : ℝ) * (25428150024420234 / (gridLogScale : ℝ)) :=
      mul_le_mul_of_nonneg_left hLog (by norm_num)
    _ ≤ 2964e-9 * (110485370256 : ℝ) + 1.914 * 332393 - 28 := by norm_num [gridLogScale]
    _ ≤ _ := by unfold highCountDeficit; linarith only [hRoot]

private theorem backward_segment {u v C e : ℕ}
    (hu : 110485370256 ≤ u) (hv : v ≤ 110485487615)
    (hLoss : 30656102400 * (110485487615 - (u - 1)) + 76858041073152 <
      200560490130 * (e + 1))
    (hCAdd : C + e ≤ 4531196877) (hLi : gridLiUpper v ≤ C + 37897)
    (n : ℕ) (hl : u ≤ n) (hr : n ≤ v) : RelaxedHighCountBound 1.914 n := by
  have hq : u - 1 ≤ 110485487615 := (Nat.sub_le u 1).trans (hl.trans (hr.trans hv))
  have hq31 : 31 ≤ u - 1 :=
    (by decide : 31 ≤ 110485370256 - 1).trans (Nat.sub_le_sub_right hu 1)
  have h := MertensShortPrimeInterval.prime_counting_interval_31 hq31 hq
  have hLoss' : Nat.primeCounting 110485487615 - Nat.primeCounting (u - 1) ≤ e :=
    Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by decide : 0 < 200560490130)).mp (h.trans_lt hLoss))
  have hMono := Nat.monotone_primeCounting hq
  rw [MertensFirstAnchor.first_actual_prime_count] at hLoss' hMono
  have hC : C ≤ Nat.primeCounting (u - 1) := by omega
  have hvLow : gridLiStart ≤ v := (by decide : gridLiStart ≤ 110485370256).trans
    ((hu.trans hl).trans hr)
  have hvHigh := hv.trans (by decide : 110485487615 ≤ gridLiEnd)
  apply strict_prefix_group_of_right ((by decide : 2 ≤ 110485370256).trans hu) hC
    (K := (37897 : ℝ)) _ _ n hl hr
  · intro m hm hm'
    exact group_allowance_of_endpoints (by decide : 2 ≤ 110485370256)
      (by norm_num : (0 : ℝ) ≤ 1.914) backward_allowance m (hu.trans hm) (hm'.trans hv)
  · exact (grid_li_bounds v hvLow hvHigh).1.trans (by exact_mod_cast hLi)

/-- The extended closed window using the same two exact prime-count anchors. -/
theorem extended_count {n : ℕ} (hl : 110485370256 ≤ n) (hr : n ≤ 110485903070) :
    RelaxedHighCountBound 1.914 n := by
  by_cases h : 110485409077 ≤ n
  · exact MertensAnchor1914.extended_count_both_sides h hr
  by_cases h1 : 110485380233 ≤ n
  · exact backward_segment (u := 110485380233) (v := 110485409076) (C := 4531180081) (e := 16796)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) n h1 (by omega)
  by_cases h2 : 110485372821 ≤ n
  · exact backward_segment (u := 110485372821) (v := 110485380232) (C := 4531178948) (e := 17929)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) n h2 (by omega)
  by_cases h3 : 110485370910 ≤ n
  · exact backward_segment (u := 110485370910) (v := 110485372820) (C := 4531178656) (e := 18221)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) n h3 (by omega)
  by_cases h4 : 110485370420 ≤ n
  · exact backward_segment (u := 110485370420) (v := 110485370909) (C := 4531178581) (e := 18296)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) n h4 (by omega)
  by_cases h5 : 110485370295 ≤ n
  · exact backward_segment (u := 110485370295) (v := 110485370419) (C := 4531178562) (e := 18315)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) n h5 (by omega)
  by_cases h6 : 110485370263 ≤ n
  · exact backward_segment (u := 110485370263) (v := 110485370294) (C := 4531178557) (e := 18320)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) n h6 (by omega)
  exact backward_segment (u := 110485370256) (v := 110485370262) (C := 4531178556) (e := 18321)
    le_rfl (by decide) (by decide +kernel) (by decide) (by decide +kernel) n hl (by omega)

theorem extended_strict (F : ℝ → ℝ) (hp : PrimitiveIdentity F) (hb : PrimitiveBound F)
    (hs : SeedPsiBounds) (hπ : PiRHBound) (hm : MertensLimit) {n : ℕ}
    (hl : 110485370256 ≤ n) (hr : n ≤ 110485903070) (ht : TailBound n) : StrictTarget n :=
  high_from_count_1914 F hp hb hs hπ hm n
    ((by decide : 10^11 ≤ 110485370256).trans hl) (hr.trans (by decide)) ht (extended_count hl hr)

end MertensAnchor1914.SmallSlope

#print axioms MertensAnchor1914.SmallSlope.extended_count
#print axioms MertensAnchor1914.SmallSlope.extended_strict
