import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace Goldbach.PrivateResearch

/-- Denominators obtainable by multiplying a divisor of the deeper dyadic
grid by a factor at most the original cutoff. Repeated products occur once. -/
def nestedGuardDenominators (d W : ℕ) : Finset ℕ :=
  ((range (d + 2)) ×ˢ (Icc 1 W)).image (fun p => (2 : ℕ) ^ p.1 * p.2)

theorem mem_nestedGuardDenominators_of_dvd {d W q q₀ : ℕ}
    (hq₀ : 0 < q₀) (hqW : q₀ ≤ W / 2) (hdvd : q ∣ 2 ^ (d + 1) * q₀) :
    q ∈ nestedGuardDenominators d W := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hq₀
  have hbW : b ≤ W := (Nat.le_of_dvd hq₀ hb).trans (hqW.trans (Nat.div_le_self W 2))
  exact mem_image.mpr ⟨(i, b), mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hi), mem_Icc.mpr ⟨hb0, hbW⟩⟩, rfl⟩

theorem nestedGuardDenominators_bounds {d W q : ℕ}
    (hq : q ∈ nestedGuardDenominators d W) : 0 < q ∧ q ≤ 2 ^ (d + 1) * W := by
  obtain ⟨⟨i, b⟩, h, rfl⟩ := mem_image.mp hq
  obtain ⟨hi, hb⟩ := mem_product.mp h
  have hi' : i ≤ d + 1 := Nat.le_of_lt_succ (mem_range.mp hi)
  exact ⟨Nat.mul_pos (Nat.two_pow_pos _) (mem_Icc.mp hb).1,
    Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos hi') (mem_Icc.mp hb).2⟩

private theorem sum_powers_two_add_one (k : ℕ) :
    (∑ i ∈ range (k + 1), (2 : ℕ) ^ i) + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, pow_succ (2 : ℕ) (k + 1)]
    omega

/-- The sum of denominators costs one power of the dyadic grid size. -/
theorem sum_nestedGuardDenominators_le (d W : ℕ) :
    (∑ q ∈ nestedGuardDenominators d W, q) ≤ 2 * 2 ^ (d + 1) * W ^ 2 := by
  have hB : (∑ b ∈ Icc 1 W, b) ≤ W ^ 2 := by
    calc
      _ ≤ ∑ _b ∈ Icc 1 W, W := sum_le_sum fun b hb => (mem_Icc.mp hb).2
      _ = _ := by simp [Nat.card_Icc, pow_two]
  have hA : (∑ i ∈ range (d + 2), (2 : ℕ) ^ i) ≤ 2 * 2 ^ (d + 1) := by
    calc
      _ ≤ (∑ i ∈ range (d + 2), (2 : ℕ) ^ i) + 1 := Nat.le_succ _
      _ = (2 : ℕ) ^ ((d + 1) + 1) := sum_powers_two_add_one (d + 1)
      _ = _ := pow_succ' _ _
  unfold nestedGuardDenominators
  calc
    _ ≤ ∑ p ∈ (range (d + 2)) ×ˢ (Icc 1 W), (2 : ℕ) ^ p.1 * p.2 :=
      sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (∑ i ∈ range (d + 2), (2 : ℕ) ^ i) * (∑ b ∈ Icc 1 W, b) := by
      rw [sum_product, sum_mul_sum]
    _ ≤ _ := Nat.mul_le_mul hA hB

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.mem_nestedGuardDenominators_of_dvd
#print axioms Goldbach.PrivateResearch.sum_nestedGuardDenominators_le
