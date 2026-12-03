import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SchoenfeldFinite

private theorem psi_nat_lt_self {n : ℕ} (hn : 1 ≤ n) (hn17 : n < 17) :
    Chebyshev.psi (n : ℝ) < n := by
  have hInteger : 10 ^ n * Nat.lcmUpto n < 27 ^ n := by
    interval_cases n <;> decide +kernel
  have hCast : (10 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) < (27 : ℝ) ^ n := by
    exact_mod_cast hInteger
  have hRational : (Nat.lcmUpto n : ℝ) < ((27 : ℝ) / 10) ^ n := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    simpa only [mul_comm] using hCast
  have hBase : (27 : ℝ) / 10 < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hExp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    conv_lhs => rw [← mul_one (n : ℝ)]
    rw [Real.exp_nat_mul]
  rw [Chebyshev.psi_eq_log_lcmUpto]
  apply (Real.log_lt_iff_lt_exp (by exact_mod_cast Nat.lcmUpto_pos n)).2
  rw [hExp]
  exact hRational.trans_le (pow_le_pow_left₀ (by norm_num) hBase.le n)

theorem psi_lt_self_of_lt_seventeen {x : ℝ} (hx : 1 ≤ x) (hx17 : x < 17) :
    Chebyshev.psi x < x := by
  have hx0 : 0 ≤ x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  have hn17 : ⌊x⌋₊ < 17 := (Nat.floor_lt hx0).2 (by exact_mod_cast hx17)
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact (psi_nat_lt_self hn hn17).trans_le (Nat.floor_le hx0)

end SchoenfeldFinite

#print axioms SchoenfeldFinite.psi_lt_self_of_lt_seventeen
