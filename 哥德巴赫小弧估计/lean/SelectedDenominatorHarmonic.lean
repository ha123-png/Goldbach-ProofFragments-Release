import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace Goldbach.PrivateResearch

/-- Recover an inverse-denominator estimate from quadratic cumulative row
counts. An auxiliary endpoint term preserves the saving at every step. -/
theorem harmonic_sum_of_quadratic_prefix (a : ℕ → ℝ) (R : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ k ≤ R, (∑ i ∈ range k, a (i+1)) ≤ C*(k:ℝ)^2) :
    (∑ i ∈ range R, a (i+1)/((i:ℝ)+1)) ≤ 2*C*R := by
  let A (t : ℕ) := ∑ i ∈ range t, a (i+1)
  have hStep (k : ℕ) (hk : k ≤ R) :
      (∑ i ∈ range k, a (i+1)/((i:ℝ)+1)) ≤ C*k + A k/((k:ℝ)+1) := by
    induction k with
    | zero => simp [A]
    | succ k ih =>
      have hk' : k ≤ R := (Nat.le_succ _).trans hk
      have hAk : A (k+1) = A k + a (k+1) := sum_range_succ _ _
      have hAs : A (k+1) ≤ C*((k:ℝ)+1)^2 := by
        simpa only [A,Nat.cast_add,Nat.cast_one] using hA (k+1) hk
      have hden : (0:ℝ) < (k:ℝ)+1 := by positivity
      have hden' : (0:ℝ) < (k:ℝ)+1+1 := by positivity
      have hDrop : A (k+1)/((k:ℝ)+1) - A (k+1)/((k:ℝ)+1+1) ≤ C := by
        rw [show A (k+1)/((k:ℝ)+1) - A (k+1)/((k:ℝ)+1+1) =
            A (k+1)/(((k:ℝ)+1)*((k:ℝ)+1+1)) by field_simp; ring]
        apply (div_le_iff₀ (mul_pos hden hden')).mpr
        exact hAs.trans (by nlinarith only [mul_nonneg hC hden.le])
      rw [sum_range_succ]
      push_cast
      calc
        _ ≤ (C*k + A k/((k:ℝ)+1)) + a (k+1)/((k:ℝ)+1) :=
          add_le_add (ih hk') (le_refl _)
        _ = C*k + A (k+1)/((k:ℝ)+1) := by rw [hAk,add_div]; ring
        _ ≤ _ := by linarith only [hDrop]
  have hEnd : A R/((R:ℝ)+1) ≤ C*R := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < R+1)).mpr
    exact (hA R le_rfl).trans (by nlinarith only [mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) R)])
  linarith only [hStep R le_rfl,hEnd]

/-- Full small rows cost their number. Beyond the real cutoff M, the
quadratic prefix bound charges a total of at most 2*C*R. -/
theorem harmonic_sum_with_small_rows (a : ℕ → ℝ) {R : ℕ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : ∀ q, 0 ≤ a q)
    (hTriv : ∀ q, a q ≤ (q:ℝ))
    (hA : ∀ k ≤ R, M ≤ (k:ℝ) → (∑ i ∈ range k, a (i+1)) ≤ C*(k:ℝ)^2) :
    (∑ i ∈ range R, a (i+1)/((i:ℝ)+1)) ≤ M + 2*C*R := by
  let m := ⌊M⌋₊
  let b (q : ℕ) := if q ≤ m then 0 else a q
  have hb (k : ℕ) (hk : k ≤ R) : (∑ i ∈ range k, b (i+1)) ≤ C*(k:ℝ)^2 := by
    by_cases h : k ≤ m
    · rw [sum_eq_zero (fun i hi => by
        have hsmall : i+1 ≤ m := (Nat.succ_le_of_lt (mem_range.mp hi)).trans h
        simp only [b,ite_eq_left hsmall])]
      positivity
    · have hmk : ((m+1 : ℕ):ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr (by omega)
      have hkM : M < (k:ℝ) := (Nat.lt_floor_add_one M).trans_le (by simpa only [Nat.cast_add, Nat.cast_one, m] using hmk)
      apply (sum_le_sum (fun i _ => ?_)).trans (hA k hk hkM.le)
      dsimp only [b]
      split
      · exact ha _
      · exact le_rfl
  have hPaid := harmonic_sum_of_quadratic_prefix b R hC hb
  have hOne (i : ℕ) : a (i+1)/((i:ℝ)+1) ≤ (if i < m then 1 else 0) + b (i+1)/((i:ℝ)+1) := by
    by_cases hi : i < m
    · have h := hTriv (i+1)
      simp only [b,ite_eq_left hi,ite_eq_left (Nat.succ_le_of_lt hi),zero_div,add_zero]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<i+1)).mpr
      simpa using h
    · simp only [b,ite_eq_right hi,ite_eq_right (show ¬ i+1 ≤ m by omega),zero_add,le_refl]
  have hCount : (∑ i ∈ range R, (if i < m then (1:ℝ) else 0)) ≤ M := by
    have hsub : ((range R).filter (fun i => i < m)) ⊆ range m :=
      fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by simpa [m] using Nat.floor_le hM)
  have h := sum_le_sum (s := range R) (fun i _ => hOne i)
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add hCount hPaid)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.harmonic_sum_with_small_rows
