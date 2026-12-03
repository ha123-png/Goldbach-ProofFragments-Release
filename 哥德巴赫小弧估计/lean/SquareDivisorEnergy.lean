module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Finset

namespace Goldbach.PrivateResearch

/-- Positive times at most n divisible by the square of some b greater than B. -/
def largeSquareTimes (n B : ℕ) : Finset ℕ :=
  (Ioc B n).biUnion fun b => (range (n + 1)).filter (fun k => k ≠ 0 ∧ b ^ 2 ∣ k)

theorem largeSquareTimes_card (n B : ℕ) (hB : 0 < B) :
    ((largeSquareTimes n B).card : ℝ) ≤ ((n : ℝ) / B) * (1 + Real.log n) := by
  have hBr : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hInc : Ioc B n ⊆ Icc 1 n := fun b hb => mem_Icc.mpr ⟨(by
    have := (mem_Ioc.mp hb).1
    omega), (mem_Ioc.mp hb).2⟩
  calc
    _ ≤ ((∑ b ∈ Ioc B n, ((range (n+1)).filter (fun k => k ≠ 0 ∧ b^2 ∣ k)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ = ∑ b ∈ Ioc B n, ((n / b^2 : ℕ) : ℝ) := by
      push_cast
      simp only [Nat.card_multiples']
    _ ≤ ∑ b ∈ Ioc B n, ((n : ℝ) / B) * (b : ℝ)⁻¹ := by
      apply sum_le_sum
      intro b hb
      have hBb : (B : ℝ) ≤ b := Nat.cast_le.mpr (mem_Ioc.mp hb).1.le
      have hb0 : 0 < (b : ℝ) := hBr.trans_le hBb
      calc
        _ ≤ (n : ℝ) / (b : ℝ)^2 := by
          have hc : ((b^2 : ℕ) : ℝ) = (b : ℝ)^2 := by
            rw [sq, Nat.cast_mul, sq]
          rw [← hc]
          exact Nat.cast_div_le
        _ ≤ (n : ℝ) / ((B : ℝ) * b) := div_le_div_of_nonneg_left
          (Nat.cast_nonneg n) (mul_pos hBr hb0) (by rw [sq]; gcongr)
        _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv _ (b : ℝ)]
    _ ≤ ∑ b ∈ Icc 1 n, ((n : ℝ) / B) * (b : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hInc (fun _ _ _ => by positivity)
    _ = ((n : ℝ) / B) * (harmonic n : ℝ) := by
      rw [← mul_sum, harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)

/-- The error coefficient may have either sign. Its support is used in the
squared coefficient norm before angular restrictions are imposed. -/
theorem square_divisor_energy (n U V B : ℕ) (hB : 0 < B) (hBV : B^3 ≤ V)
    (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hAbs : ∀ k ≤ n, |c k| ≤ (U : ℝ) * Real.log k)
    (hSupp : ∀ k ≤ n, c k ≠ 0 → ∃ b : ℕ, V < b^3 ∧ b^2 ∣ k) :
    (∑ k ∈ range (n+1), (c k)^2) ≤
      ((n : ℝ) / B) * (1 + Real.log n) * ((U : ℝ) * Real.log n)^2 := by
  let S := (range (n+1)).filter (fun k => c k ≠ 0)
  have hsub : S ⊆ largeSquareTimes n B := by
    intro k hk
    obtain ⟨hkr, hck⟩ := mem_filter.mp hk
    have hkn : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hkr
    have hkpos : k ≠ 0 := fun he => hck (he ▸ hc0)
    obtain ⟨b, hbV, hdiv⟩ := hSupp k hkn hck
    have hbB : B < b := by
      by_contra! h
      exact (not_lt_of_ge (Nat.pow_le_pow_left h 3 |>.trans hBV)) hbV
    have hbb : b ≤ n :=
      (le_self_pow (by omega : 1 ≤ b) (by decide : (2 : ℕ) ≠ 0)).trans
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero hkpos) hdiv).trans hkn)
    exact mem_biUnion.mpr ⟨b, mem_Ioc.mpr ⟨hbB,hbb⟩, mem_filter.mpr ⟨hkr,hkpos,hdiv⟩⟩
  have hCard : (S.card : ℝ) ≤ ((n : ℝ) / B) * (1 + Real.log n) :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (largeSquareTimes_card n B hB)
  calc
    _ = ∑ k ∈ S, (c k)^2 := by
      symm
      apply sum_subset (filter_subset ..)
      intro k hk hns
      have hz : c k = 0 := by
        by_contra h
        exact hns (mem_filter.mpr ⟨hk,h⟩)
      simp [hz]
    _ ≤ ∑ _k ∈ S, ((U : ℝ) * Real.log n)^2 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hkr,hck⟩ := mem_filter.mp hk
      have hkn : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hkr
      have hkpos : k ≠ 0 := fun he => hck (he ▸ hc0)
      have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkpos)) (Nat.cast_le.mpr hkn)
      have hab := (hAbs k hkn).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg U))
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
    _ = (S.card : ℝ) * ((U : ℝ) * Real.log n)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.square_divisor_energy
