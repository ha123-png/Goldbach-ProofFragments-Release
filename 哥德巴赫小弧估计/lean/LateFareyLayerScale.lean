import HalfHighFareyLayerScale
import FrozenDyadicShallowSplit

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch

/-- The loss from dropping the initial block at the shallow packet depth. -/
noncomputable def lateFareyLayerConstant (n : ℕ) : ℝ :=
  2 * Real.exp (1 + (13 / 20 : ℝ) * (3 * (shallowPacketDepth n : ℝ) / 2 + 32))

theorem lateFareyLayerConstant_le (n : ℕ) :
    lateFareyLayerConstant n ≤ 2 * Real.exp (95 / 4) * (1 + Real.log (n : ℝ)) ^ (55 : ℕ) := by
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hDepth : (shallowPacketDepth n : ℝ) ≤ 56 * Real.log L + 2 := by
    have hCeil := (Nat.ceil_lt_add_one (show 0 ≤ 56 * Real.log L by positivity)).le
    simp only [shallowPacketDepth, Nat.cast_add, Nat.cast_one]
    change (⌈56 * Real.log L⌉₊ : ℝ) + 1 ≤ _
    linarith only [hCeil]
  unfold lateFareyLayerConstant
  calc
    _ ≤ 2 * Real.exp (95 / 4 + Real.log L * 55) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 95 / 4 + (273 / 5 : ℝ) * Real.log L := by linarith only [hDepth]
        _ ≤ _ := by linarith only [hLog]
    _ = _ := by
      change 2 * Real.exp (95 / 4 + Real.log L * 55) = 2 * Real.exp (95 / 4) * L ^ (55 : ℕ)
      rw [Real.exp_add, show (55 : ℝ) = ((55 : ℕ) : ℝ) by norm_num,
        ← Real.rpow_def_of_pos hL₀, Real.rpow_natCast, mul_assoc]

private theorem eventually_lateFareyLayer_log_weight_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (1 + Real.log (n : ℝ)) ^ (55 : ℕ) ≤ ε * (n : ℝ) ^ (1 / 500 : ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hSmall : Tendsto (fun n : ℕ =>
      Real.log (n : ℝ) ^ (55 : ℕ) / (n : ℝ) ^ (1 / 500 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop ((55 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 500)
        ).tendsto_div_nhds_zero.comp hNat)
  have hScaled := hSmall.const_mul (C * 2 ^ (55 : ℕ))
  simp only [mul_zero] at hScaled
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    hScaled.eventually_lt_const hε] with n hn hLog' hε'
  have hL : 1 ≤ Real.log (n : ℝ) := hLog'
  have hPos : 0 < (n : ℝ) ^ (1 / 500 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hScale : C * 2 ^ (55 : ℕ) * (Real.log (n : ℝ)) ^ (55 : ℕ) / (n : ℝ) ^ (1 / 500 : ℝ) < ε := by
    simpa only [mul_div_assoc] using hε'
  calc
    _ ≤ C * (2 * Real.log (n : ℝ)) ^ (55 : ℕ) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC
    _ = C * 2 ^ (55 : ℕ) * (Real.log (n : ℝ)) ^ (55 : ℕ) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := ((div_lt_iff₀ hPos).mp hScale).le

/-- The strict power saving in the Farey estimate absorbs the shallow packet loss. -/
theorem eventually_lateFareyLayer_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) ^ (73 / 125 : ℝ)) ^ 2 * (1 / Real.sqrt (n : ℝ)) *
          ((n : ℝ) ^ (1 / 4 : ℝ) + 2 * lateFareyLayerConstant n *
            (n : ℝ) ^ (-(13 / 100) : ℝ) * (n : ℝ) ^ (23 / 50 : ℝ)) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_lateFareyLayer_log_weight_le (C := 2 + 8 * Real.exp (95 / 4)) (by positivity) hε]
    with n hn hSmall
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hSqrt : 1 / Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) := by
    calc
      _ = Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ) ^ 2 := by
        rw [pow_two]
        field_simp [(Real.sqrt_pos.2 hn₀).ne']
      _ = _ := by rw [Real.sq_sqrt hn₀.le, Real.sqrt_eq_rpow]
  have hConstant : 0 ≤ lateFareyLayerConstant n := by unfold lateFareyLayerConstant; positivity
  have hL : 1 ≤ 1 + Real.log (n : ℝ) := by linarith only [Real.log_natCast_nonneg n]
  have hL55 : 1 ≤ (1 + Real.log (n : ℝ)) ^ (55 : ℕ) := one_le_pow₀ hL
  have hCoeff : 2 + 4 * lateFareyLayerConstant n ≤ ε * (n : ℝ) ^ (1 / 500 : ℝ) := by
    calc
      _ ≤ 2 * (1 + Real.log (n : ℝ)) ^ (55 : ℕ) +
          4 * (2 * Real.exp (95 / 4) * (1 + Real.log (n : ℝ)) ^ (55 : ℕ)) :=
        add_le_add (by linarith only [hL55])
          (mul_le_mul_of_nonneg_left (lateFareyLayerConstant_le n) (by norm_num))
      _ = (2 + 8 * Real.exp (95 / 4)) * (1 + Real.log (n : ℝ)) ^ (55 : ℕ) := by ring
      _ ≤ _ := hSmall
  rw [hSqrt]
  calc
    _ ≤ (2 + 4 * lateFareyLayerConstant n) * (n : ℝ) ^ (499 / 500 : ℝ) :=
      halfHighFareyLayer_explicit_bound hn₁ hConstant
    _ ≤ ε * (n : ℝ) ^ (1 / 500 : ℝ) * (n : ℝ) ^ (499 / 500 : ℝ) :=
      mul_le_mul_of_nonneg_right hCoeff (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hn₀, show (1 / 500 + 499 / 500 : ℝ) = 1 by norm_num,
        Real.rpow_one]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_lateFareyLayer_bound
