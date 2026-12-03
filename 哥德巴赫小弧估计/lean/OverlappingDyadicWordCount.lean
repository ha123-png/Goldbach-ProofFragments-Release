module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

public section

open Finset

namespace Goldbach.PrivateResearch

/-- The overlap of two binary words at shift `d` gives `base = 2^d`. The
possible latter words in a prescribed congruence fit in two adjacent integers. -/
theorem card_overlap_word_fiber_le_two (base modulus target : ℕ)
    (hBase : 2 ≤ base) :
    #((range modulus).filter (fun w => (w - w / base) % modulus = target)) ≤ 2 := by
  let step := base - 1
  let z := target / step
  have hstep : 0 < step := by dsimp [step]; omega
  have hbase : step + 1 = base := by dsimp [step]; omega
  have hSub : (range modulus).filter (fun w => (w - w / base) % modulus = target) ⊆
      Icc (target + z - 1) (target + z) := by
    intro w hw
    obtain ⟨hwM, hEq⟩ := mem_filter.mp hw
    have hlt : w - w / base < modulus := (Nat.sub_le _ _).trans_lt (mem_range.mp hwM)
    rw [Nat.mod_eq_of_lt hlt] at hEq
    let a := w / base
    let r := w % base
    have hr : r < base := Nat.mod_lt _ (by omega)
    have hwEq : w = target + a := by
      change w - a = target at hEq
      have ha : a ≤ w := Nat.div_le_self _ _
      omega
    have he : step * a + r = target := by
      have hRec := Nat.div_add_mod w base
      change base * a + r = w at hRec
      rw [← hbase, Nat.add_mul, one_mul, hwEq] at hRec
      omega
    have hlow : step * a ≤ target := by omega
    have hhigh : target ≤ step * (a + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    have hz₁ : a ≤ z := (Nat.le_div_iff_mul_le hstep).mpr (by simpa only [Nat.mul_comm] using hlow)
    have hz₂ : z ≤ a + 1 := by
      calc
        z ≤ (step * (a + 1)) / step := Nat.div_le_div_right hhigh
        _ = a + 1 := Nat.mul_div_cancel_left _ hstep
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  exact (card_le_card hSub).trans (by rw [Nat.card_Icc]; omega)

/-- At most three specified residues cover equality and circular adjacency. -/
theorem card_overlap_word_three_residues_le_six (base modulus : ℕ)
    (targets : Finset ℕ) (hBase : 2 ≤ base) (hTargets : #targets ≤ 3) :
    #((range modulus).filter (fun w => (w - w / base) % modulus ∈ targets)) ≤ 6 := by
  let fiber (target : ℕ) := (range modulus).filter (fun w => (w - w / base) % modulus = target)
  have hSub : (range modulus).filter (fun w => (w - w / base) % modulus ∈ targets) ⊆
      targets.biUnion fiber := by
    intro w hw
    obtain ⟨hr, ht⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨(w - w / base) % modulus, ht, mem_filter.mpr ⟨hr, rfl⟩⟩
  calc
    _ ≤ #(targets.biUnion fiber) := card_le_card hSub
    _ ≤ ∑ t ∈ targets, #(fiber t) := card_biUnion_le
    _ ≤ ∑ _t ∈ targets, 2 := sum_le_sum fun t _ => card_overlap_word_fiber_le_two base modulus t hBase
    _ = #targets * 2 := by simp
    _ ≤ 6 := by omega

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.card_overlap_word_three_residues_le_six
