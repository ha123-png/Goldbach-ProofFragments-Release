import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MertensLargeLower

open Finset Real

private theorem log_ten_billion_lower : (23 : ℝ) ≤ Real.log ((10 : ℝ) ^ 10) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  calc
    Real.exp 23 = Real.exp 1 ^ (23 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.719 : ℝ) ^ (23 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _)
      (by linarith only [Real.exp_one_lt_d9]) _
    _ ≤ (10 : ℝ) ^ 10 := by norm_num

private theorem log_trillion_upper : Real.log ((10 : ℝ) ^ 12) ≤ 28 := by
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    (10 : ℝ) ^ 12 ≤ (2.7 : ℝ) ^ (28 : ℕ) := by norm_num
    _ ≤ Real.exp 1 ^ (28 : ℕ) := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.exp_one_gt_d9]) _
    _ = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num

private theorem budget_inputs {n : ℕ} (hlo : 10 ^ 10 ≤ n) (hhi : n ≤ 10 ^ 12) :
    (100000 : ℝ) ≤ √(n : ℝ) ∧ 23 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 28 := by
  have hloR : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hlo
  have hhiR : (n : ℝ) ≤ 10 ^ 12 := by exact_mod_cast hhi
  have hn : 0 < (n : ℝ) := (by positivity : (0 : ℝ) < (10 : ℝ) ^ 10).trans_le hloR
  exact ⟨Real.le_sqrt_of_sq_le
      ((by norm_num : (100000 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 10).trans hloR),
    log_ten_billion_lower.trans (Real.log_le_log (by positivity) hloR),
    (Real.log_le_log hn hhiR).trans log_trillion_upper⟩

private theorem floor_sqrt_nat (n : ℕ) : ⌊√(n : ℝ)⌋₊ = n.sqrt := by
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr
  constructor
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  · apply (Real.sqrt_lt (Nat.cast_nonneg n) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' n

/-- The finite square-prime tail covers both smoothed error terms and the strict endpoint. -/
private theorem strict_budget_from_tail (cap n : ℕ)
    (htail : (1 : ℝ) + 28 / 100000 ≤
      (23 / 2) * √(n : ℝ) *
        (∑ p ∈ (Ioc n.sqrt cap).filter Nat.Prime, 1 / (p : ℝ) ^ 2) +
        2.964e-6 * √(n : ℝ))
    (hroot : (100000 : ℝ) ≤ √(n : ℝ)) (hlo : (23 : ℝ) ≤ Real.log (n : ℝ))
    (hhi : Real.log (n : ℝ) ≤ 28) :
    (0.94 : ℝ) / (√(n : ℝ) * Real.log (n : ℝ)) +
        0.06 / (√(n : ℝ) * Real.log (n : ℝ)) + 1 / (n : ℝ) ≤
      (1 / 2 : ℝ) * (∑ p ∈ (Ioc n.sqrt cap).filter Nat.Prime, 1 / (p : ℝ) ^ 2) +
        2.964e-6 / Real.log (n : ℝ) := by
  let x := (n : ℝ)
  let y := √x
  let L := Real.log x
  let S : ℝ := ∑ p ∈ (Ioc n.sqrt cap).filter Nat.Prime, 1 / (p : ℝ) ^ 2
  change 0.94 / (y * L) + 0.06 / (y * L) + 1 / x ≤ (1 / 2) * S + 2.964e-6 / L
  have hy : (0 : ℝ) < y := (by norm_num : (0 : ℝ) < 100000).trans_le hroot
  have hL : (0 : ℝ) < L := (by norm_num : (0 : ℝ) < 23).trans_le hlo
  have hySq : y * y = x := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hratio : L / y ≤ (28 : ℝ) / 100000 :=
    div_le_div₀ (by norm_num) hhi (by norm_num) hroot
  have hcoeff : (23 / 2 : ℝ) ≤ (1 / 2) * L := by linarith only [hlo]
  have hscale : (23 / 2) * y * S ≤ ((1 / 2) * S) * (y * L) := by
    calc
      _ ≤ ((1 / 2) * L) * y * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hy.le) hS
      _ = _ := by ring
  have hden : 0 < y * L := mul_pos hy hL
  have hend : 1 / x * (y * L) = L / y := by
    have hx : 0 < x := by rw [← hySq]; exact mul_pos hy hy
    apply (eq_div_iff hy.ne').mpr
    calc
      _ = 1 / x * (y * y) * L := by ring
      _ = _ := by rw [hySq]; field_simp [hx.ne']
  apply le_of_mul_le_mul_right _ hden
  calc
    _ = 1 + L / y := by
      rw [add_mul, add_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne', hend]
      ring
    _ ≤ 1 + 28 / 100000 := add_le_add (le_refl (1 : ℝ)) hratio
    _ ≤ (23 / 2) * y * S + 2.964e-6 * y := htail
    _ ≤ ((1 / 2) * S) * (y * L) + 2.964e-6 * y := add_le_add hscale le_rfl
    _ = _ := by field_simp [hL.ne']

theorem square_tail_budget_of_tail (cap n : ℕ) (hlo : 10 ^ 10 ≤ n) (hhi : n ≤ 10 ^ 12)
    (htail : ∀ y : ℝ, 100000 ≤ y →
      (1 : ℝ) + 28 / 100000 ≤
        (23 / 2) * y * (∑ p ∈ (Ioc ⌊y⌋₊ cap).filter Nat.Prime, 1 / (p : ℝ) ^ 2) +
          2.964e-6 * y) :
    0.94 / (√(n : ℝ) * log n) + 0.06 / (√(n : ℝ) * log n) + 1 / (n : ℝ) ≤
      (1 / 2 : ℝ) * (∑ p ∈ (Ioc n.sqrt cap).filter Nat.Prime, 1 / (p : ℝ) ^ 2) +
        2.964e-6 / log n := by
  obtain ⟨hroot, hloglo, hloghi⟩ := budget_inputs hlo hhi
  have hspecial := htail (√(n : ℝ)) hroot
  rw [floor_sqrt_nat n] at hspecial
  exact strict_budget_from_tail cap n hspecial hroot hloglo hloghi

end MertensLargeLower
