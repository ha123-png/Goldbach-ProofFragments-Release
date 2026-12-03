module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch

/-- Logarithm comparison as used in Taske09c851025b79efb44eed763. -/
private theorem shifted_nat_log_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  have h' : Real.log ((n : ℝ) + 2) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne'] at h'
  have htwo' := Real.log_le_log (by norm_num : (0 : ℝ) < 2) htwo
  have hh : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2)))]

theorem eventually_frontier_caps :
    ∀ᶠ n : ℕ in atTop,
      let C := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let W := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      C ≤ W ∧ 256 * C * (Nat.log 2 (n + 2))^2 ≤ W := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 15)).bound
    (c := 1 / 4096) (by norm_num)
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hnat, eventually_ge_atTop 2] with n h hn
  dsimp only
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hlog0 := Real.log_natCast_nonneg n
  have hlog2 : (Real.log (n : ℝ))^2 ≤ 1 / 4096 * (n : ℝ)^(1 / 15 : ℝ) := by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), Real.rpow_two] using h
  have hsmall : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  refine ⟨Nat.floor_mono hsmall, Nat.le_floor ?_⟩
  push_cast
  have hc := Nat.floor_le (show 0 ≤ (n : ℝ)^(1 / 3 : ℝ) by positivity)
  have hfactor : 256 * (Nat.log 2 (n + 2) : ℝ)^2 ≤ (n : ℝ)^(1 / 15 : ℝ) := by
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2)))
      (shifted_nat_log_le hn) 2
    nlinarith only [hs, hlog2]
  calc
    _ = (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (256 * (Nat.log 2 (n + 2) : ℝ)^2) := by ring
    _ ≤ (n : ℝ)^(1 / 3 : ℝ) * (n : ℝ)^(1 / 15 : ℝ) :=
      mul_le_mul hc hfactor (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn0]; norm_num

/-- Every arc excluded by FrontierDeepThreeQuartersSaving is eventually
contained in the first exterior mask of the present residual estimate. -/
theorem eventually_frontier_arcs_subset :
    ∀ᶠ n : ℕ in atTop,
      let C := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let W := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      let H : ℕ := 256 * C * (Nat.log 2 (n + 2))^2
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ C ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)} ⊆
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ W ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (W : ℝ) / ((q : ℝ) * n)} := by
  filter_upwards [eventually_frontier_caps] with n h
  dsimp only
  intro t ht
  obtain ⟨q, a, hq, hqC, ha, hcop, hdist⟩ := ht
  exact ⟨q, a, hq, hqC.trans h.1, ha, hcop, hdist.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2) (by positivity))⟩

end Goldbach.PrivateResearch
