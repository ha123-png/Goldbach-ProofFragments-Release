module

public import LowConductorArcBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory

namespace Goldbach.PrivateResearch

/-- The standard arc width cancels a perturbation proportional to its denominator. -/
theorem nearRootPerturbationIntegral {n : ℕ} (Q : Finset ℕ)
    (hQ : Q ⊆ Finset.Icc 1 n.sqrt) (L : ℝ) (D E : ℕ → ℝ → ℝ) :
    let r (q : ℕ) := 1 / ((q : ℝ) * Real.sqrt n)
    (∀ q ∈ Q, IntervalIntegrable (D q) volume (-(r q)) (r q)) →
    (∀ q ∈ Q, IntervalIntegrable (E q) volume (-(r q)) (r q)) →
    (∀ q ∈ Q, ∀ β ∈ Set.Icc (-(r q)) (r q),
      D q β ≤ 2 * E q β + 2 * (q : ℝ) * L ^ 2) →
    (∑ q ∈ Q, ∫ β in -(r q)..(r q), D q β) ≤
      2 * (∑ q ∈ Q, ∫ β in -(r q)..(r q), E q β) + 4 * L ^ 2 := by
  intro r hD hE hPoint
  have hCard := standard_denominator_card Q n hQ
  by_cases hNonempty : Q.Nonempty
  · have hH : 0 < Real.sqrt n :=
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hNonempty)).trans_le hCard
    have hEach (q : ℕ) (hq : q ∈ Q) :
        (∫ β in -(r q)..(r q), D q β) ≤
          2 * (∫ β in -(r q)..(r q), E q β) + 4 * L ^ 2 / Real.sqrt n := by
      have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (hQ hq)).1
      have hr : 0 ≤ r q := one_div_nonneg.mpr (mul_nonneg hqR.le hH.le)
      calc
        _ ≤ ∫ β in -(r q)..(r q), 2 * E q β + 2 * (q : ℝ) * L ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith only [hr]) (hD q hq)
            (((hE q hq).const_mul 2).add intervalIntegrable_const) (hPoint q hq)
        _ = _ := by
          rw [intervalIntegral.integral_add ((hE q hq).const_mul 2) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
          congr 1
          dsimp [r]
          field_simp [hqR.ne', hH.ne']
          ring
    calc
      _ ≤ ∑ q ∈ Q, (2 * (∫ β in -(r q)..(r q), E q β) + 4 * L ^ 2 / Real.sqrt n) :=
        Finset.sum_le_sum hEach
      _ = 2 * (∑ q ∈ Q, ∫ β in -(r q)..(r q), E q β) +
          (Q.card : ℝ) * (4 * L ^ 2 / Real.sqrt n) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply add_le_add le_rfl
        calc
          _ ≤ Real.sqrt n * (4 * L ^ 2 / Real.sqrt n) :=
            mul_le_mul_of_nonneg_right hCard (by positivity)
          _ = _ := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hH.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty]
    simp only [Finset.sum_empty, mul_zero, zero_add]
    positivity

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.nearRootPerturbationIntegral
