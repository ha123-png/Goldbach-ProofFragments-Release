import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Goldbach.PrivateResearch

private theorem cos_third_orbit (x : ℝ) :
    Real.cos x + Real.cos (x + 2 * Real.pi / 3) +
      Real.cos (x + 2 * Real.pi * 2 / 3) = 0 := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_sub,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  rw [show x + 2 * Real.pi * 2 / 3 = (x - 2 * Real.pi / 3) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add, Real.cos_sub, hc]
  ring

private theorem cos_shift_mod_three (x : ℝ) (q : ℕ) :
    Real.cos (x + 2 * Real.pi * (q : ℝ) / 3) =
      Real.cos (x + 2 * Real.pi * ((q % 3 : ℕ) : ℝ) / 3) := by
  have hq : ((q % 3 : ℕ) : ℝ) + 3 * ((q / 3 : ℕ) : ℝ) = q := by
    exact_mod_cast Nat.mod_add_div q 3
  rw [show x + 2 * Real.pi * (q : ℝ) / 3 =
      (x + 2 * Real.pi * ((q % 3 : ℕ) : ℝ) / 3) +
        ((q / 3 : ℕ) : ℝ) * (2 * Real.pi) by rw [← hq]; ring,
    Real.cos_add_nat_mul_two_pi]

private theorem two_pow_residue (j : ℕ) : 2 ^ j % 3 = 1 ∨ 2 ^ j % 3 = 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod (2 ^ j) 2 3]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem cos_dyadic_orbit (j : ℕ) (t : ℝ) :
    Real.cos (2 * Real.pi * (2 : ℝ) ^ j * t) +
      Real.cos (2 * Real.pi * (2 : ℝ) ^ j * (t + 1 / 3)) +
      Real.cos (2 * Real.pi * (2 : ℝ) ^ j * (t + 2 / 3)) = 0 := by
  let x := 2 * Real.pi * (2 : ℝ) ^ j * t
  have h₁ : 2 * Real.pi * (2 : ℝ) ^ j * (t + 1 / 3) =
      x + 2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / 3 := by
    push_cast
    dsimp [x]
    ring
  have h₂ : 2 * Real.pi * (2 : ℝ) ^ j * (t + 2 / 3) =
      x + 2 * Real.pi * (((2 ^ j * 2 : ℕ)) : ℝ) / 3 := by
    push_cast
    dsimp [x]
    ring
  rw [h₁, h₂, cos_shift_mod_three x (2 ^ j), cos_shift_mod_three x (2 ^ j * 2)]
  have hmod : (2 ^ j * 2 : ℕ) % 3 = (2 ^ j % 3 * 2) % 3 := by
    simpa only [show (2 : ℕ) % 3 = 2 by decide] using Nat.mul_mod (2 ^ j) 2 3
  rw [hmod]
  change Real.cos x + Real.cos (x + 2 * Real.pi * ((2 ^ j % 3 : ℕ) : ℝ) / 3) +
    Real.cos (x + 2 * Real.pi * ((((2 ^ j % 3 * 2) % 3) : ℕ) : ℝ) / 3) = 0
  rcases two_pow_residue j with h | h
  · simpa [h] using cos_third_orbit x
  · rw [h]
    norm_num
    linarith only [cos_third_orbit x]

noncomputable def dyadicSum (L : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range L, Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)

theorem dyadic_sum_mod_three (L : ℕ) (t : ℝ) :
    dyadicSum L t + dyadicSum L (t + 1 / 3) + dyadicSum L (t + 2 / 3) = 0 := by
  unfold dyadicSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => cos_dyadic_orbit (j + 1) t

private theorem dyadic_sum_lower (L : ℕ) (t : ℝ) : -(L : ℝ) ≤ dyadicSum L t := by
  unfold dyadicSum
  calc
    -(L : ℝ) = ∑ _ ∈ Finset.range L, (-1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => Real.neg_one_le_cos _

/-- A coset of the three shifts has at most one point above half the maximal sum. -/
theorem dyadic_mod_three_exclusive (L : ℕ) (t : ℝ) :
    (L / 2 < dyadicSum L t →
      dyadicSum L (t + 1 / 3) ≤ L / 2 ∧ dyadicSum L (t + 2 / 3) ≤ L / 2) ∧
    (L / 2 < dyadicSum L (t + 1 / 3) → dyadicSum L (t + 2 / 3) ≤ L / 2) := by
  have hsum := dyadic_sum_mod_three L t
  have h₀ := dyadic_sum_lower L t
  have h₁ := dyadic_sum_lower L (t + 1 / 3)
  have h₂ := dyadic_sum_lower L (t + 2 / 3)
  constructor
  · intro ht
    constructor <;> linarith
  · intro ht
    linarith

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.dyadic_mod_three_exclusive
