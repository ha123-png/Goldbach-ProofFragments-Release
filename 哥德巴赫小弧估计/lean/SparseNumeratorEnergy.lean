module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Basic.Complex.BigOperators

public section

open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The second moment on any set of residues splits into the diagonal energy
and the non-diagonal Fourier coefficients of that set. -/
theorem sparseNumeratorEnergy {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (c : ZMod q → ℂ) :
    (∑ a ∈ A, ‖∑ r : ZMod q, c r * ZMod.stdAddChar (a * r)‖ ^ 2) =
      (A.card : ℝ) * (∑ r : ZMod q, ‖c r‖ ^ 2) +
        (∑ r : ZMod q, ∑ s ∈ (Finset.univ : Finset (ZMod q)).erase r,
          c r * conj (c s) * (∑ a ∈ A, ZMod.stdAddChar (a * (r - s)))).re := by
  let K (a r s : ZMod q) : ℂ := c r * conj (c s) * ZMod.stdAddChar (a * (r - s))
  have hExpand (a : ZMod q) :
      ((‖∑ r : ZMod q, c r * ZMod.stdAddChar (a * r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r : ZMod q, ∑ s : ZMod q, K a r s := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    unfold K
    rw [map_mul (starRingEnd ℂ), ← ZMod.stdAddChar.map_neg_eq_conj (a * s),
      mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
  have hSplit (a : ZMod q) :
      (∑ r : ZMod q, ∑ s : ZMod q, K a r s) =
        (∑ r : ZMod q, ((‖c r‖ ^ 2 : ℝ) : ℂ)) +
          ∑ r : ZMod q, ∑ s ∈ (Finset.univ : Finset (ZMod q)).erase r, K a r s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_erase_add Finset.univ (K a r) (Finset.mem_univ r), add_comm]
    simp only [K, sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one, Complex.mul_conj',
      Complex.ofReal_pow]
  have hOff :
      (∑ a ∈ A, ∑ r : ZMod q, ∑ s ∈ (Finset.univ : Finset (ZMod q)).erase r, K a r s) =
        ∑ r : ZMod q, ∑ s ∈ (Finset.univ : Finset (ZMod q)).erase r,
          c r * conj (c s) * (∑ a ∈ A, ZMod.stdAddChar (a * (r - s))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
  have hComplex :
      ((∑ a ∈ A, ‖∑ r : ZMod q, c r * ZMod.stdAddChar (a * r)‖ ^ 2 : ℝ) : ℂ) =
        (((A.card : ℝ) * (∑ r : ZMod q, ‖c r‖ ^ 2) : ℝ) : ℂ) +
          ∑ r : ZMod q, ∑ s ∈ (Finset.univ : Finset (ZMod q)).erase r,
            c r * conj (c s) * (∑ a ∈ A, ZMod.stdAddChar (a * (r - s))) := by
    rw [Complex.ofReal_sum]
    simp_rw [hExpand, hSplit]
    rw [Finset.sum_add_distrib, hOff, Finset.sum_const, nsmul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simpa only [Complex.ofReal_re, Complex.add_re] using congrArg Complex.re hComplex

/-- The diagonal contribution on a selected subset is exactly its density times
the energy on all additive numerators. This normalization allows use of a
mean-square estimate stated for the whole modulus. -/
theorem sparseNumeratorEnergy_of_full {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (c : ZMod q → ℂ) :
    (∑ a ∈ A, ‖∑ r : ZMod q, c r * ZMod.stdAddChar (a * r)‖ ^ 2) =
      ((A.card : ℝ) / q) * (∑ a : ZMod q, ‖∑ r : ZMod q, c r * ZMod.stdAddChar (a * r)‖ ^ 2) +
        (∑ r : ZMod q, ∑ s ∈ (Finset.univ : Finset (ZMod q)).erase r,
          c r * conj (c s) * (∑ a ∈ A, ZMod.stdAddChar (a * (r - s)))).re := by
  classical
  have hCancel (r s : ZMod q) (hrs : r ≠ s) :
      ∑ a : ZMod q, ZMod.stdAddChar (a * (r - s)) = 0 := by
    simp_rw [mul_comm _ (r - s)]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr hrs))
  have hOff : (∑ r : ZMod q, ∑ s ∈ (Finset.univ : Finset (ZMod q)).erase r,
      c r * conj (c s) * (∑ a : ZMod q, ZMod.stdAddChar (a * (r - s)))) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro s hs
    rw [hCancel r s (Finset.ne_of_mem_erase hs).symm, mul_zero]
  have hFull := sparseNumeratorEnergy (Finset.univ : Finset (ZMod q)) c
  rw [hOff, Complex.zero_re, add_zero, Finset.card_univ, ZMod.card] at hFull
  rw [sparseNumeratorEnergy A c, hFull, ← mul_assoc, div_mul_cancel₀]
  exact Nat.cast_ne_zero.mpr (NeZero.ne q)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sparseNumeratorEnergy
#print axioms Goldbach.PrivateResearch.sparseNumeratorEnergy_of_full
