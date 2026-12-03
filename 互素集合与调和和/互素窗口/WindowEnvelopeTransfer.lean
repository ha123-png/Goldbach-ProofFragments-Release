import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Erdos1210Transfer

private noncomputable def kernel (m : ℕ) : ℝ := 1 / (m : ℝ) - 1 / ((m : ℝ) + 1)

private lemma reciprocal_layer (d N : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N) :
    1 / (d : ℝ) = 1 / (N : ℝ) +
      ∑ m ∈ Ico 1 N, if d ≤ m then kernel m else 0 := by
  have hfilter : (Ico 1 N).filter (d ≤ ·) = Ico d N := by
    ext m
    simp only [mem_filter, mem_Ico]
    omega
  rw [← sum_filter, hfilter]
  have h := Finset.sum_Ico_sub (fun i : ℕ => 1 / (i : ℝ)) hdN
  calc
    1 / (d : ℝ) = 1 / (N : ℝ) -
        ∑ m ∈ Ico d N, (1 / ((m + 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by linarith
    _ = _ := by
      rw [sub_eq_add_neg, ← sum_neg_distrib]
      simp only [kernel, Nat.cast_add, Nat.cast_one, neg_sub]

/-- Discrete partial summation with both endpoints kept. -/
theorem reciprocal_sum_eq_windows (S : Finset ℕ) (w : ℕ → ℕ) {N : ℕ}
    (hw : ∀ a ∈ S, 1 ≤ w a ∧ w a ≤ N) :
    (∑ a ∈ S, 1 / (w a : ℝ)) = (S.card : ℝ) / N +
      ∑ m ∈ Ico 1 N, ((S.filter (fun a => w a ≤ m)).card : ℝ) * kernel m := by
  calc
    _ = ∑ a ∈ S, (1 / (N : ℝ) +
        ∑ m ∈ Ico 1 N, if w a ≤ m then kernel m else 0) := by
      apply sum_congr rfl
      intro a ha
      exact reciprocal_layer _ _ (hw a ha).1 (hw a ha).2
    _ = _ := by
      rw [sum_add_distrib, sum_comm (s := S) (t := Ico 1 N)]
      simp only [sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      apply sum_congr rfl
      intro m _
      rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- A summable envelope for the official excess gives the parent with constant 1 + ∑' e. -/
theorem parent_of_window_envelope :
    (∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ Summable e ∧
      ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a < n) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) → ∀ m : ℕ, 1 ≤ m → m < n - 1 →
        (((A ∩ Ico (n - m) n).card : ℝ) - (((range (m + 1)).filter Nat.Prime).card : ℝ))
          ≤ (m : ℝ) * ((m : ℝ) + 1) * e m) →
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ a < n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
      ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ (∑ p ∈ (range n).filter Nat.Prime, (1 / (p : ℝ))) + C := by
  rintro ⟨e, he0, hes, he⟩
  refine ⟨1 + ∑' m, e m, ?_⟩
  intro n A ha hc
  by_cases hN : 1 ≤ n - 1
  · let N := n - 1
    let P := (range n).filter Nat.Prime
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hA := reciprocal_sum_eq_windows A (fun a => n - a) (N := N) (by
      intro a h
      obtain ⟨h1, h2⟩ := ha a h
      dsimp [N]
      omega)
    have hP := reciprocal_sum_eq_windows P id (N := N) (by
      intro p hp
      obtain ⟨hlt, hpr⟩ := mem_filter.mp hp
      have hp0 := hpr.pos
      have hpn := mem_range.mp hlt
      dsimp [N]
      omega)
    have hca : A.card ≤ N := by
      calc
        A.card ≤ (Ico 1 n).card := card_le_card (fun a h => mem_Ico.mpr (ha a h))
        _ = N := Nat.card_Ico _ _
    have hboundary : (A.card : ℝ) / N ≤ (P.card : ℝ) / N + 1 := by
      have hle : (A.card : ℝ) / N ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast hca)
      have hpos : 0 ≤ (P.card : ℝ) / N := by positivity
      linarith
    have hwindow (m : ℕ) (hm : m ∈ Ico 1 N) :
        (((A.filter (fun a => n - a ≤ m)).card : ℝ) -
          ((P.filter (fun p => id p ≤ m)).card : ℝ)) * kernel m ≤ e m := by
      obtain ⟨h1, h2⟩ := mem_Ico.mp hm
      have hmn : m < n := by dsimp [N] at h2; omega
      have eA : A.filter (fun a => n - a ≤ m) = A ∩ Ico (n - m) n := by
        ext a
        simp only [mem_filter, mem_inter, mem_Ico]
        by_cases h : a ∈ A
        · have hlt := (ha a h).2
          simp [h]
          omega
        · simp [h]
      have eP : P.filter (fun p => id p ≤ m) = (range (m+1)).filter Nat.Prime := by
        ext p
        simp only [P, mem_filter, mem_range, id_eq]
        constructor
        · rintro ⟨⟨_, hp⟩, hpm⟩
          exact ⟨by omega, hp⟩
        · rintro ⟨hpm, hp⟩
          exact ⟨⟨by omega, hp⟩, by omega⟩
      rw [eA, eP]
      have hh := he n A ha hc m h1 h2
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hk : kernel m = 1 / ((m : ℝ) * (m + 1)) := by
        unfold kernel
        field_simp
        ring
      rw [hk, mul_one_div, div_le_iff₀ (by positivity)]
      linarith only [hh]
    have hsum := sum_le_sum hwindow
    simp_rw [sub_mul] at hsum
    rw [sum_sub_distrib] at hsum
    have htotal := hes.sum_le_tsum (Ico 1 N) (fun m _ => he0 m)
    have hleft : (∑ a ∈ A, 1 / ((n : ℝ) - a)) = ∑ a ∈ A, 1 / ((n - a : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro a h
      rw [Nat.cast_sub (Nat.le_of_lt (ha a h).2)]
    rw [hleft]
    change _ ≤ (∑ p ∈ P, 1 / ((id p : ℕ) : ℝ)) + _
    rw [hA, hP]
    linarith
  · have hA : A = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro a h
      obtain ⟨h1, h2⟩ := ha a h
      omega)
    rw [hA, sum_empty]
    have htotal : 0 ≤ ∑' m, e m := tsum_nonneg he0
    positivity

end Erdos1210Transfer

#print axioms Erdos1210Transfer.parent_of_window_envelope
