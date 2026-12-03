module

public import ProperPowerExponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Real

namespace Goldbach.PrivateResearch

/-- The power saving on proper powers survives two divisor-bound losses. -/
theorem eventually_divisor_properPower_budget {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (C * (n : ℝ)^(1/64 : ℝ))^2 *
        ((n : ℝ) * (1 + Real.log n)^3 / (⌊(n : ℝ)^(1/40 : ℝ)⌋₊ : ℝ)^5) ≤
          ε * n / (1 + Real.log n)^2 := by
  let δ := ε / (1024 * C^2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hNat.eventually ((isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (show (0 : ℝ) < 3/32 by norm_num)).bound hδ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog,
    (tendsto_log_atTop.comp hNat).eventually_ge_atTop 1] with n hn hLog hL1
  let x : ℝ := n
  let L := 1 + log x
  let U := ⌊x^(1/40 : ℝ)⌋₊
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hl : 1 ≤ log x := hL1
  have hL : 0 < L := by dsimp [L]; linarith
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (properPower_cutoffs hn).1
  have hU : 0 < (U : ℝ) := zero_lt_one.trans_le hU₁
  have hf : x^(1/40 : ℝ) ≤ 2 * U := by
    have ht : x^(1/40 : ℝ) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hL5 : L^5 ≤ 32 * δ * x^(3/32 : ℝ) := by
    have he : ‖log x ^ (5 : ℝ)‖ ≤ δ * ‖x^(3/32 : ℝ)‖ := hLog
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hl) _),
      Real.norm_of_nonneg (rpow_nonneg hx.le _)] at he
    calc
      _ ≤ (2 * log x)^5 := pow_le_pow_left₀ hL.le (by dsimp [L]; linarith) 5
      _ = 32 * (log x)^5 := by ring
      _ ≤ 32 * (δ * x^(3/32 : ℝ)) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  have h8 : x^(1/8 : ℝ) ≤ 32 * (U : ℝ)^5 := calc
    _ = (x^(1/40 : ℝ))^5 := by rw [← rpow_mul_natCast hx.le]; norm_num
    _ ≤ (2 * (U : ℝ))^5 := pow_le_pow_left₀ (rpow_nonneg hx.le _) hf 5
    _ = _ := by ring
  have hSc : (C * x^(1/64 : ℝ))^2 * L^5 ≤ ε * (U : ℝ)^5 := calc
    _ ≤ (C * x^(1/64 : ℝ))^2 * (32 * δ * x^(3/32 : ℝ)) :=
      mul_le_mul_of_nonneg_left hL5 (sq_nonneg _)
    _ = (32 * δ * C^2) * ((x^(1/64 : ℝ))^(2 : ℕ) * x^(3/32 : ℝ)) := by ring
    _ = (32 * δ * C^2) * x^(1/8 : ℝ) := by
      rw [← rpow_mul_natCast hx.le, ← rpow_add hx]; norm_num
    _ ≤ (32 * δ * C^2) * (32 * U^5) :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by dsimp only [δ]; field_simp; ring
  change (C * x^(1/64 : ℝ))^2 * (x * L^3 / (U : ℝ)^5) ≤ ε * x / L^2
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hU _) (pow_pos hL _)).mpr
  calc
    _ = ((C * x^(1/64 : ℝ))^2 * L^5) * x := by ring
    _ ≤ (ε * (U : ℝ)^5) * x := mul_le_mul_of_nonneg_right hSc hx.le
    _ = _ := by ring

end Goldbach.PrivateResearch
