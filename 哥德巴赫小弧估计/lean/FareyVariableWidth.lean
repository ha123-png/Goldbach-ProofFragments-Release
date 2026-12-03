module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.NumberTheory.Harmonic.Bounds

public section

open scoped BigOperators

namespace Goldbach.PrivateResearch

/-- The integral radius parameter gives an enclosing arc and adds at most one
unit of radius parameter. -/
theorem roundedFareyRadius {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {w : ℝ} (hw : 0 ≤ w) :
    let H : ℕ := ⌈((q : ℝ) * n) * w⌉₊
    w ≤ (H : ℝ) / ((q : ℝ) * n) ∧
      (H : ℝ) / ((q : ℝ) * n) ≤ w + 1 / ((q : ℝ) * n) := by
  dsimp only
  have hqn : 0 < (q : ℝ) * n := mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hn)
  constructor
  · apply (le_div_iff₀ hqn).mpr
    simpa only [mul_comm] using Nat.le_ceil (((q : ℝ) * n) * w)
  · calc
      _ ≤ (((q : ℝ) * n) * w + 1) / ((q : ℝ) * n) :=
        div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (mul_nonneg hqn.le hw)).le hqn.le
      _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hqn.ne']

/-- Summing the rounded reciprocal radii costs one additive term per denominator. -/
theorem sumRoundedFareyHeights (Q : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (∑ q ∈ Finset.Icc 1 Q, (⌈A / (q : ℝ)⌉₊ : ℝ)) ≤
      A * (1 + Real.log Q) + Q := by
  have hHarm : (∑ q ∈ Finset.Icc 1 Q, (q : ℝ)⁻¹) ≤ 1 + Real.log Q := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log Q
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (A / (q : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro q _
      exact (Nat.ceil_lt_add_one (div_nonneg hA (Nat.cast_nonneg q))).le
    _ = A * (∑ q ∈ Finset.Icc 1 Q, (q : ℝ)⁻¹) + Q := by
      simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hHarm hA) le_rfl

/-- A per-denominator estimate bounded by the rounded height sums over all
denominators with only a harmonic loss. -/
theorem sumFareyEnergyOfPerHeight (Q : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (E : ℕ → ℝ) (hE : ∀ q ∈ Finset.Icc 1 Q, E q ≤ C * (⌈A / (q : ℝ)⌉₊ : ℝ)) :
    (∑ q ∈ Finset.Icc 1 Q, E q) ≤ C * (A * (1 + Real.log Q) + Q) := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, C * (⌈A / (q : ℝ)⌉₊ : ℝ) := Finset.sum_le_sum hE
    _ = C * (∑ q ∈ Finset.Icc 1 Q, (⌈A / (q : ℝ)⌉₊ : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sumRoundedFareyHeights Q hA) hC

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.roundedFareyRadius
#print axioms Goldbach.PrivateResearch.sumRoundedFareyHeights
#print axioms Goldbach.PrivateResearch.sumFareyEnergyOfPerHeight
