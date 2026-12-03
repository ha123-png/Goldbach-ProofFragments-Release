import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace ThreeRowCounterexample

private def rows : Finset (ℕ × ℕ) := range 4 ×ˢ range 3

private theorem in_grid : ∀ p ∈ rows, p.1 < 4 ∧ p.2 < 4 := by
  intro p hp
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
  exact ⟨Finset.mem_range.mp hu, (Finset.mem_range.mp hv).trans (by decide)⟩

private theorem three_in_column : ∀ j < 4, (rows.filter (fun p => p.1 = j)).card = 3 := by
  intro j hj
  interval_cases j <;> decide

private def tripleWeight (n : ℕ) (a b c : ℕ × ℕ) : ℕ :=
  let d : ℤ := ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
  ((if d = 0 then n - (c.1 - a.1) else 0) +
    (if d = -(n : ℤ) * ((b.2 : ℤ) - a.2) then c.1 - b.1 else 0)) +
    (if d = (n : ℤ) * ((c.2 : ℤ) - b.2) then b.1 - a.1 else 0)

private def before (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
private instance (a b : ℕ × ℕ) : Decidable (before a b) := by unfold before; infer_instance

private def cost (n : ℕ) (U : Finset (ℕ × ℕ)) : ℕ :=
  let T := ((U ×ˢ U) ×ˢ U).filter (fun t => before t.1.1 t.1.2 ∧ before t.1.2 t.2)
  ∑ t ∈ T.filter (fun t => ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1)),
    tripleWeight n t.1.1 t.1.2 t.2

theorem three_row_weight : cost 4 rows = 64 := by decide +kernel

/-- Even a fixed positive margin cannot make the proposed bound hold on every grid. -/
theorem violates_bound_for_every_positive_margin {ε : ℝ} (hε : 0 < ε) :
    (27 / 16 - ε) * 4 * 4 < (cost 4 rows : ℝ) := by
  rw [three_row_weight]
  push_cast
  linarith

/-- The second hypothesis of the public cut at revision b935e860. -/
theorem refute_universal_grid_bound :
    ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∀ (x3 : ℕ) (x4 : Finset (ℕ × ℕ)),       (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) →         (∀ x6 < x3, {x8 ∈ x4 | x8.1 = x6}.card = (3 : ℕ)) →           have x7 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x7 x8 x9 : ℕ × ℕ) => (↑x8.1 - ↑x7.1) * (↑x9.2 - ↑x7.2) - (↑x8.2 - ↑x7.2) * (↑x9.1 - ↑x7.1);           have x8 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x8 : ℕ) (x9 x10 x11 : ℕ × ℕ) => ((if x7 x9 x10 x11 = (0 : ℤ) then x8 - (x11.1 - x9.1) else (0 : ℕ)) + if x7 x9 x10 x11 = -↑x8 * (↑x10.2 - ↑x9.2) then x11.1 - x10.1 else (0 : ℕ)) + if x7 x9 x10 x11 = ↑x8 * (↑x11.2 - ↑x10.2) then x10.1 - x9.1 else (0 : ℕ);           let x9 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x9 x10 : ℕ × ℕ) => x9.1 < x10.1 ∨ x9.1 = x10.1 ∧ x9.2 < x10.2;           have x10 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x10 : Finset (ℕ × ℕ)) => {x11 ∈ (x10 ×ˢ x10) ×ˢ x10 | x9 x11.1.1 x11.1.2 ∧ x9 x11.1.2 x11.2};           ↑(∑ x11 ∈ x10 x4 with ¬(x11.1.1.1 = x11.1.2.1 ∧ x11.1.2.1 = x11.2.1), x8 x3 x11.1.1 x11.1.2 x11.2) ≤ ((27 / 16 : ℝ) - x1) * ↑x3 * ↑x3) := by
  intro h
  have bad := h (1 / 16 : ℝ) (by norm_num) 4 rows in_grid three_in_column
  change (cost 4 rows : ℝ) ≤ (27 / 16 - 1 / 16) * 4 * 4 at bad
  exact (not_le_of_gt (violates_bound_for_every_positive_margin (ε := 1 / 16) (by norm_num))) bad

end ThreeRowCounterexample

#print axioms ThreeRowCounterexample.refute_universal_grid_bound
