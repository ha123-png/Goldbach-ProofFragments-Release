import FrozenDyadicShallowSplit

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

/-- The two explicit trace errors in the final band reduction have total
energy at most any fixed positive multiple of the cutoff, eventually. -/
theorem eventually_frozen_signed_band_scale {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-((length n - shallowPacketDepth n : ℕ) : ℝ) / 8) *
        (((n : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2) +
        (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 5 ≤ ε * (n : ℝ) := by
  have hLinf : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hSlow := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 224 by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_shallowPacketDepth_le,
    hLinf.eventually hSlow, hLinf.eventually_ge_atTop 32, hLinf.eventually_ge_atTop (3 / ε)]
    with n hn hjk hLog hLarge hEps
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  change 32 ≤ L at hLarge
  change 3 / ε ≤ L at hEps
  change ‖Real.log L‖ ≤ (1 / 224 : ℝ) * ‖id L‖ at hLog
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), id_eq,
    Real.norm_eq_abs, abs_of_nonneg hLp.le] at hLog
  have hLength : L ≤ 2 * (length n : ℝ) + 3 := by
    have h := (packet_length_log_bounds hn).2.trans
      (mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
        linarith only [Real.log_two_lt_d9.le]) (by positivity))
    dsimp only [L]
    linarith only [h]
  have hCeil := (Nat.ceil_lt_add_one
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 56) (Real.log_nonneg hL))).le
  have hDepth : (shallowPacketDepth n : ℝ) ≤ 56 * Real.log L + 2 := by
    change ((⌈56 * Real.log L⌉₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith only [hCeil]
  have hGap : 24 * Real.log L ≤ ((length n - shallowPacketDepth n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjk]
    linarith only [hLength, hDepth, hLog, hLarge]
  have hDecay : Real.exp (-((length n - shallowPacketDepth n : ℕ) : ℝ) / 8) ≤ 1 / L ^ 3 := by
    calc
      _ ≤ Real.exp (-3 * Real.log L) := Real.exp_le_exp.mpr (by linarith only [hGap])
      _ = _ := by
        have hPower : -3 * Real.log L = -Real.log (L ^ 3) := by
          rw [Real.log_pow]
          ring
        rw [hPower, Real.exp_neg, Real.exp_log (pow_pos hLp 3), one_div]
  have hnR : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hLate : Real.exp (-((length n - shallowPacketDepth n : ℕ) : ℝ) / 8) *
      (((n : ℝ) + 1) * L ^ 2) ≤ 2 * (n : ℝ) / L := by
    calc
      _ ≤ (1 / L ^ 3) * (((n : ℝ) + 1) * L ^ 2) :=
        mul_le_mul_of_nonneg_right hDecay (by positivity)
      _ = ((n : ℝ) + 1) / L := by field_simp [hLp.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hnR]) hLp.le
  have hEarly : (n : ℝ) / L ^ 5 ≤ (n : ℝ) / L :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) hLp (le_self_pow₀ hL (by decide))
  change _ * (((n : ℝ) + 1) * L ^ 2) + (n : ℝ) / L ^ 5 ≤ ε * (n : ℝ)
  calc
    _ ≤ 2 * (n : ℝ) / L + (n : ℝ) / L := add_le_add hLate hEarly
    _ = 3 * (n : ℝ) / L := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hLp).mpr
      calc
        _ ≤ (L * ε) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hEps) (Nat.cast_nonneg _)
        _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozen_signed_band_scale
