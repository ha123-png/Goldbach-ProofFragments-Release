import FrozenDyadicShallowSplit

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch

/-- The height of the larger family of arcs removed by the frozen task. -/
def frozenOrbitHeight (n : ℕ) : ℕ := ((Nat.log 2 (n+2))^2)^2

noncomputable def orbitDepthCutoff (n : ℕ) : ℕ := 2^(shallowPacketDepth n+1) * frozenOrbitHeight n

theorem frozenOrbitHeight_le (n : ℕ) (hn : 2 ≤ n) :
    (frozenOrbitHeight n : ℝ) ≤ 16 * (1 + Real.log n)^4 := by
  let L : ℝ := 1 + Real.log n
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ)^Nat.log 2 (n+2) ≤ (n : ℝ)+2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  have h' := Real.log_le_log (by positivity : 0 < (n : ℝ)+2) (show (n : ℝ)+2 ≤ 2*n by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne'] at h'
  have hb : 1/2 ≤ Real.log (2 : ℝ) := by linarith only [Real.log_two_gt_d9.le]
  have he : (Nat.log 2 (n+2) : ℝ) ≤ 2 * L := by
    dsimp [L]
    linarith only [h,h',Real.log_two_lt_d9.le,
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n+2)))]
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) he 4
  simp only [frozenOrbitHeight, Nat.cast_pow]
  calc
    _ = (Nat.log 2 (n+2) : ℝ)^4 := by ring
    _ ≤ (2*L)^4 := h4
    _ = _ := by dsimp [L]; ring

theorem orbitDepthCutoff_le (n : ℕ) (hn : 2 ≤ n) :
    (orbitDepthCutoff n : ℝ) ≤ 128 * (1 + Real.log n)^44 := by
  have hd := (shallowPacketDepth_bounds n).2.2
  have hw := frozenOrbitHeight_le n hn
  simp only [orbitDepthCutoff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact (mul_le_mul hd hw (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

theorem eventually_logScale_power_linear {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (1 + Real.log n)^k ≤ ε * (n : ℝ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl : Tendsto (fun n : ℕ => (Real.log (n : ℝ))^k / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hcast)
  have hs : Tendsto (fun n : ℕ => C * 2^k * ((Real.log n)^k / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul (C * 2^k)
  filter_upwards [hs.eventually_lt_const hε, (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with n he hg hn
  change 1 ≤ Real.log (n : ℝ) at hg
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx : 1 + Real.log (n : ℝ) ≤ 2 * Real.log n := by linarith
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log (n:ℝ)) hx k) hC
  have h2 : C * 2^k * (Real.log (n : ℝ))^k / n < ε := by simpa only [mul_div_assoc] using he
  calc
    _ ≤ C * (2 * Real.log (n:ℝ))^k := h1
    _ = C * 2^k * (Real.log (n:ℝ))^k := by rw [mul_pow]; ring
    _ ≤ _ := ((div_lt_iff₀ hp).mp h2).le

/-- The orbit centers stay inside the unit interval, the common radius is
admissible, and the accumulated per-denominator squared errors are negligible. -/
theorem eventually_orbit_residual_scale {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let W := (frozenOrbitHeight n : ℝ)
      let P := (orbitDepthCutoff n : ℝ)
      2 ≤ n ∧ orbitDepthCutoff n ≤ n ∧
      W/(n:ℝ) ≤ 1/48 ∧ (W/(n:ℝ))*P < 1 ∧
      2*C*W*(1+Real.log n)^4*P^2 ≤ ε*(n:ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_logScale_power_linear (C := 128) (by norm_num) (ε := 1) (by norm_num) 44,
    eventually_logScale_power_linear (C := 16) (by norm_num) (ε := 1/48) (by norm_num) 4,
    eventually_logScale_power_linear (C := 2048) (by norm_num) (ε := 1/2) (by norm_num) 48,
    eventually_logScale_power_linear (C := 524288*C) (by positivity) hε 96]
    with n hn hP hW hWP hSum
  let L := 1 + Real.log (n : ℝ)
  let W := (frozenOrbitHeight n : ℝ)
  let P := (orbitDepthCutoff n : ℝ)
  have hw : W ≤ 16*L^4 := frozenOrbitHeight_le n hn
  have hp : P ≤ 128*L^44 := orbitDepthCutoff_le n hn
  have hp0 : 0 ≤ P := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hProd : W * P ≤ 2048 * L^48 :=
    (mul_le_mul hw hp hp0 (by positivity)).trans_eq (by ring)
  have hCost : 2*C*W*L^4*P^2 ≤ 524288*C*L^96 := by
    calc
      _ ≤ 2*C*(16*L^4)*L^4*(128*L^44)^2 := by gcongr
      _ = _ := by ring
  refine ⟨hn, Nat.cast_le.mp (hp.trans (by simpa only [one_mul] using hP)),
    (div_le_iff₀ hn0).mpr (hw.trans hW), ?_, hCost.trans hSum⟩
  change (W / (n : ℝ)) * P < 1
  rw [div_mul_eq_mul_div, div_lt_iff₀ hn0, one_mul]
  exact (hProd.trans hWP).trans_lt (by linarith only [hn0])

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_orbit_residual_scale
