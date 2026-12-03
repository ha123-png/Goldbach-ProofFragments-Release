module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Basic.Complex.BigOperators

public section

open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The normalized Fejér weight formed from a finite set of cyclic frequencies. -/
noncomputable def cyclicFejer {d : ℕ} [NeZero d] (A : Finset (ZMod d)) (j : ZMod d) : ℝ :=
  ‖∑ k ∈ A, ZMod.stdAddChar (k * j)‖ ^ 2 / ((d : ℝ) * A.card)

theorem cyclicFejer_eq_div {d : ℕ} [NeZero d] (A : Finset (ZMod d)) (j : ZMod d) :
    cyclicFejer A j = ‖∑ k ∈ A, ZMod.stdAddChar (k * j)‖ ^ 2 / ((d : ℝ) * A.card) := by
  rfl

theorem cyclicFejer_nonneg {d : ℕ} [NeZero d] (A : Finset (ZMod d)) (j : ZMod d) :
    0 ≤ cyclicFejer A j :=
  div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem sum_cyclic_phase {d : ℕ} [NeZero d] (x : ZMod d) :
    (∑ j : ZMod d, ZMod.stdAddChar (x * j)) = if x = 0 then (d : ℂ) else 0 := by
  by_cases hx : x = 0
  · simp [hx, ZMod.card, nsmul_eq_mul]
  · rw [ite_eq_right hx]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d hx)

/-- The Fourier coefficient at `h` is the number of ordered pairs of frequencies
whose difference is `h`, divided by the cardinality of the set of frequencies. -/
theorem cyclicFejer_fourier {d : ℕ} [NeZero d] (A : Finset (ZMod d)) (h : ZMod d) :
    (∑ j : ZMod d, (cyclicFejer A j : ℂ) * ZMod.stdAddChar (-(h * j))) =
      (∑ k ∈ A, ∑ l ∈ A, if k - l = h then (1 : ℂ) else 0) / (A.card : ℂ) := by
  have hExpand (j : ZMod d) :
      ((‖∑ k ∈ A, ZMod.stdAddChar (k * j)‖ ^ 2 : ℝ) : ℂ) *
          ZMod.stdAddChar (-(h * j)) =
        ∑ k ∈ A, ∑ l ∈ A, ZMod.stdAddChar ((k - l - h) * j) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [← ZMod.stdAddChar.map_neg_eq_conj (l * j),
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    simp only [sub_eq_add_neg, add_mul, neg_mul]
  have hCount :
      (∑ j : ZMod d, ∑ k ∈ A, ∑ l ∈ A, ZMod.stdAddChar ((k - l - h) * j)) =
        (d : ℂ) * (∑ k ∈ A, ∑ l ∈ A, if k - l = h then (1 : ℂ) else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [sum_cyclic_phase, sub_eq_zero, mul_ite, mul_one, mul_zero]
  simp only [cyclicFejer, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    div_mul_eq_mul_div₀, ← Finset.sum_div, hExpand, hCount]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))

theorem cyclicFejer_fourier_eq_zero {d : ℕ} [NeZero d] (A : Finset (ZMod d)) (h : ZMod d)
    (hApart : ∀ k ∈ A, ∀ l ∈ A, k - l ≠ h) :
    (∑ j : ZMod d, (cyclicFejer A j : ℂ) * ZMod.stdAddChar (-(h * j))) = 0 := by
  rw [cyclicFejer_fourier]
  have hCount : (∑ k ∈ A, ∑ l ∈ A, if k - l = h then (1 : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro l hl
    exact ite_eq_right (hApart k hk l hl)
  rw [hCount, zero_div]

theorem sum_cyclicFejer {d : ℕ} [NeZero d] {A : Finset (ZMod d)} (hA : A.Nonempty) :
    (∑ j : ZMod d, cyclicFejer A j) = 1 := by
  have hCount : (∑ k ∈ A, ∑ l ∈ A, if k - l = 0 then (1 : ℂ) else 0) = (A.card : ℂ) := by
    calc
      _ = ∑ _k ∈ A, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [show (∑ l ∈ A, if k - l = 0 then (1 : ℂ) else 0) =
          ∑ l ∈ A, if k = l then (1 : ℂ) else 0 by simp only [sub_eq_zero]]
        rw [Finset.sum_ite_eq, ite_eq_left hk]
      _ = _ := by simp
  have h := cyclicFejer_fourier A 0
  rw [hCount, div_self (Nat.cast_ne_zero.mpr hA.card_ne_zero)] at h
  apply Complex.ofReal_injective
  simpa only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum,
    Complex.ofReal_one] using h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.cyclicFejer_fourier
#print axioms Goldbach.PrivateResearch.sum_cyclicFejer
