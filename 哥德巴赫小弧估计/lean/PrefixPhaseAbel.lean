module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace Goldbach.PrivateResearch

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private theorem phase_step_norm_le (k : ℕ) (β : ℝ) :
    ‖phase (((k + 1 : ℕ) : ℝ) * β) - phase ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  have hStep : (((k + 1 : ℕ) : ℝ) * β) = (k : ℝ) * β + β := by
    push_cast
    ring
  rw [hStep, phase_add, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  unfold phase
  rw [mul_comm _ Complex.I]
  calc
    _ ≤ ‖(2 * Real.pi * β : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)]

/-- Apply to the centered coefficients
`w k = (primeWeight k : ℂ) * χ (k : ZMod q) - (if χ = 1 then 1 else 0)`
to carry an unmodulated character prefix bound to the local frequency displacement. -/
theorem norm_phase_twist_le_of_prefix (w : ℕ → ℂ) (n : ℕ) (β : ℝ) {B : ℝ}
    (hPrefix : ∀ m ≤ n, ‖∑ k ∈ Finset.range (m + 1), w k‖ ≤ B) :
    ‖∑ k ∈ Finset.range (n + 1),
      w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * β) : ℝ) : ℂ) * Complex.I)‖ ≤
      B * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
  let A (m : ℕ) : ℂ := ∑ j ∈ Finset.range (m + 1), w j
  let V (k : ℕ) : ℂ := A k * (phase (((k + 1 : ℕ) : ℝ) * β) - phase ((k : ℝ) * β))
  have hB : 0 ≤ B := (norm_nonneg (A n)).trans (hPrefix n le_rfl)
  have hAbel : (∑ k ∈ Finset.range (n + 1), w k * phase ((k : ℝ) * β)) =
      A n * phase ((n : ℝ) * β) - ∑ k ∈ Finset.range n, V k := by
    simpa only [smul_eq_mul, Nat.add_sub_cancel, A, V] using
      Finset.sum_range_by_parts' w (fun k => phase ((k : ℝ) * β)) (n + 1)
  change ‖∑ k ∈ Finset.range (n + 1), w k * phase ((k : ℝ) * β)‖ ≤ _
  rw [hAbel]
  calc
    _ ≤ ‖A n * phase ((n : ℝ) * β)‖ + ‖∑ k ∈ Finset.range n, V k‖ := norm_sub_le _ _
    _ ≤ ‖A n * phase ((n : ℝ) * β)‖ + ∑ k ∈ Finset.range n, ‖V k‖ :=
      add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ B + ∑ _k ∈ Finset.range n, B * (2 * Real.pi * |β|) := by
      apply add_le_add
      · rw [norm_mul, phase_norm, mul_one]
        exact hPrefix n le_rfl
      · apply Finset.sum_le_sum
        intro k hk
        simp only [V, norm_mul]
        exact mul_le_mul (hPrefix k (Nat.le_of_lt (Finset.mem_range.mp hk)))
          (phase_step_norm_le k β) (norm_nonneg _) hB
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_phase_twist_le_of_prefix
