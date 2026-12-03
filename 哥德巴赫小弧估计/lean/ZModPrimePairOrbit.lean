import SparsePrimeResidual
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring

open Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

private def primeIndicesThrough (n : ℕ) : Finset ℕ := (range (n + 1)).filter Nat.Prime

/-- The genuine prime-pair coefficient on the arithmetic class `p - p' = h mod q`. -/
noncomputable def zmodTruePrimePair {q : ℕ} (n : ℕ) (β : ℝ) (h : ZMod q) : ℂ :=
  ∑ p ∈ ((primeIndicesThrough n ×ˢ primeIndicesThrough n).filter
      (fun p => (p.1 : ZMod q) - (p.2 : ZMod q) = h)),
    (Real.log (p.1 : ℝ) : ℂ) * (Real.log (p.2 : ℝ) : ℂ) *
      primeSeriesPhase (((p.1 : ℝ) - (p.2 : ℝ)) * β)

private theorem fullPrimeLogSeries_eq_sum_primeIndices (n : ℕ) (t : ℝ) :
    fullPrimeLogSeries n t = ∑ p ∈ primeIndicesThrough n,
      (Real.log (p : ℝ) : ℂ) * primeSeriesPhase ((p : ℝ) * t) := by
  simp only [fullPrimeLogSeries, fullPrimeLog, primeIndicesThrough, sum_filter,
    apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]

private theorem primeSeriesPhase_mul_conj (x y : ℝ) :
    primeSeriesPhase x * conj (primeSeriesPhase y) = primeSeriesPhase (x - y) := by
  simp only [primeSeriesPhase, ← Complex.exp_conj, ← Complex.exp_add,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem primeSeriesPhase_add (x y : ℝ) :
    primeSeriesPhase (x + y) = primeSeriesPhase x * primeSeriesPhase y := by
  simp only [primeSeriesPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem stdAddChar_primePair_eq_phase {q : ℕ} [NeZero q]
    (a : ZMod q) (p p' : ℕ) :
    ZMod.stdAddChar (a * ((p : ZMod q) - (p' : ZMod q))) =
      primeSeriesPhase (((p : ℝ) - (p' : ℝ)) * (a.val : ℝ) / q) := by
  have h := ZMod.stdAddChar_coe (N := q) ((a.val : ℤ) * ((p : ℤ) - (p' : ℤ)))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  unfold primeSeriesPhase
  congr 1
  push_cast
  ring

theorem fullPrimeLogSeries_norm_sq_eq_zmodTruePrimePair {q : ℕ} [NeZero q]
    (n : ℕ) (β : ℝ) (a : ZMod q) :
    ((‖fullPrimeLogSeries n ((a.val : ℝ) / q + β)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : ZMod q, zmodTruePrimePair n β h * ZMod.stdAddChar (a * h) := by
  let t := (a.val : ℝ) / q + β
  let I := primeIndicesThrough n
  let c (p : ℕ) := (Real.log (p : ℝ) : ℂ)
  let h (p : ℕ × ℕ) : ZMod q := (p.1 : ZMod q) - (p.2 : ZMod q)
  change ((‖fullPrimeLogSeries n t‖ ^ 2 : ℝ) : ℂ) = _
  calc
    _ = ∑ p ∈ I ×ˢ I, (c p.1 * primeSeriesPhase ((p.1 : ℝ) * t)) *
          conj (c p.2 * primeSeriesPhase ((p.2 : ℝ) * t)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', fullPrimeLogSeries_eq_sum_primeIndices,
        map_sum, sum_mul, sum_product]
      simp only [I, c, mul_sum]
    _ = ∑ p ∈ I ×ˢ I, c p.1 * c p.2 * primeSeriesPhase (((p.1 : ℝ) - (p.2 : ℝ)) * β) *
          ZMod.stdAddChar (a * h p) := by
      apply sum_congr rfl
      intro p _
      rw [map_mul, show conj (c p.2) = c p.2 from Complex.conj_ofReal _,
        mul_mul_mul_comm, primeSeriesPhase_mul_conj]
      have hsplit : (p.1 : ℝ) * t - (p.2 : ℝ) * t =
          ((p.1 : ℝ) - (p.2 : ℝ)) * β + ((p.1 : ℝ) - (p.2 : ℝ)) * (a.val : ℝ) / q := by
        dsimp only [t]
        ring
      rw [hsplit, primeSeriesPhase_add, ← stdAddChar_primePair_eq_phase, ← mul_assoc]
    _ = _ := by
      unfold zmodTruePrimePair
      calc
        _ = ∑ b : ZMod q, ∑ p ∈ (I ×ˢ I).filter (fun p => h p = b),
            c p.1 * c p.2 * primeSeriesPhase (((p.1 : ℝ) - (p.2 : ℝ)) * β) *
              ZMod.stdAddChar (a * h p) := (sum_fiberwise (I ×ˢ I) h _).symm
        _ = _ := by
          apply sum_congr rfl
          intro b _
          rw [sum_mul]
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]

/-- Subtract the uniform density of the selected set among reduced numerators. -/
noncomputable def selectedUnitNumeratorDensity {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)ˣ) : ℝ := (A.card : ℝ) / q.totient

/-- Fourier coefficient of the signed indicator of selected reduced numerators. -/
noncomputable def selectedUnitNumeratorFourier {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)ˣ) (h : ZMod q) : ℂ :=
  (∑ a ∈ A, ZMod.stdAddChar ((a : ZMod q) * h)) -
    (selectedUnitNumeratorDensity A : ℂ) * (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * h))

private theorem selectedUnitNumeratorDensity_mul_totient {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)ˣ) : (selectedUnitNumeratorDensity A : ℂ) * (q.totient : ℂ) = A.card := by
  unfold selectedUnitNumeratorDensity
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, div_mul_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'

theorem selectedUnitNumeratorFourier_zero {q : ℕ} [NeZero q] (A : Finset (ZMod q)ˣ) :
    selectedUnitNumeratorFourier A 0 = 0 := by
  simp only [selectedUnitNumeratorFourier, mul_zero, AddChar.map_zero_eq_one, sum_const,
    nsmul_eq_mul, mul_one, card_univ, ZMod.card_units_eq_totient,
    selectedUnitNumeratorDensity_mul_totient, sub_self]

theorem sum_selectedUnitNumeratorFourier_mul_erase_zero {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)ˣ) (P : ZMod q → ℂ) :
    (∑ h : ZMod q, selectedUnitNumeratorFourier A h * P h) =
      ∑ h ∈ (univ : Finset (ZMod q)).erase 0, selectedUnitNumeratorFourier A h * P h := by
  rw [← sum_erase_add (univ : Finset (ZMod q)) (fun h => selectedUnitNumeratorFourier A h * P h)
    (mem_univ 0), selectedUnitNumeratorFourier_zero, zero_mul, add_zero]

theorem sum_selectedUnitNumeratorFourier_mul {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)ˣ) (P : ZMod q → ℂ) :
    (∑ h : ZMod q, selectedUnitNumeratorFourier A h * P h) =
      (∑ a ∈ A, ∑ h : ZMod q, P h * ZMod.stdAddChar ((a : ZMod q) * h)) -
        (selectedUnitNumeratorDensity A : ℂ) *
          (∑ a : (ZMod q)ˣ, ∑ h : ZMod q, P h * ZMod.stdAddChar ((a : ZMod q) * h)) := by
  have hTerm (h : ZMod q) : selectedUnitNumeratorFourier A h * P h =
      (∑ a ∈ A, P h * ZMod.stdAddChar ((a : ZMod q) * h)) -
        (selectedUnitNumeratorDensity A : ℂ) *
          (∑ a : (ZMod q)ˣ, P h * ZMod.stdAddChar ((a : ZMod q) * h)) := by
    rw [selectedUnitNumeratorFourier, sub_mul, mul_assoc, sum_mul, sum_mul]
    simp only [mul_comm (P h)]
  simp_rw [hTerm]
  rw [sum_sub_distrib, ← mul_sum _ _ (selectedUnitNumeratorDensity A : ℂ)]
  rw [sum_comm (s := univ) (t := A)]
  have hSwap : (∑ h : ZMod q, ∑ a : (ZMod q)ˣ, P h * ZMod.stdAddChar ((a : ZMod q) * h)) =
      ∑ a : (ZMod q)ˣ, ∑ h : ZMod q, P h * ZMod.stdAddChar ((a : ZMod q) * h) := sum_comm
  rw [hSwap]

/-- Every function invariant under multiplying the pair class by a unit
has the same additive transform at each reduced numerator. -/
theorem sum_selectedUnitNumeratorFourier_mul_eq_zero_of_invariant {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)ˣ) (M : ZMod q → ℂ)
    (hM : ∀ (u : (ZMod q)ˣ) (h : ZMod q), M ((u : ZMod q) * h) = M h) :
    (∑ h : ZMod q, selectedUnitNumeratorFourier A h * M h) = 0 := by
  have hRow (a : (ZMod q)ˣ) :
      (∑ h : ZMod q, M h * ZMod.stdAddChar ((a : ZMod q) * h)) =
        ∑ h : ZMod q, M h * ZMod.stdAddChar h := by
    calc
      _ = ∑ h : ZMod q, M (a.mulLeft h) * ZMod.stdAddChar (a.mulLeft h) := by
        exact sum_congr rfl (fun h _ => by rw [Units.mulLeft_apply, hM])
      _ = _ := Equiv.sum_comp a.mulLeft (fun h => M h * ZMod.stdAddChar h)
  rw [sum_selectedUnitNumeratorFourier_mul]
  simp_rw [hRow]
  simp only [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
  rw [← mul_assoc, selectedUnitNumeratorDensity_mul_totient, sub_self]

/-- The exact selected energy after removing its uniform-density part. An
arbitrary unit-invariant pair model may be subtracted in the signed remainder. -/
theorem selectedTruePrimeEnergy_sub_density_eq_signed_pair_remainder {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)ˣ) (n : ℕ) (β : ℝ) (M : ZMod q → ℂ)
    (hM : ∀ (u : (ZMod q)ˣ) (h : ZMod q), M ((u : ZMod q) * h) = M h) :
    (∑ a ∈ A, ‖fullPrimeLogSeries n ((((a : ZMod q).val : ℕ) : ℝ) / q + β)‖ ^ 2) -
       selectedUnitNumeratorDensity A *
         (∑ a : (ZMod q)ˣ, ‖fullPrimeLogSeries n ((((a : ZMod q).val : ℕ) : ℝ) / q + β)‖ ^ 2) =
      (∑ h : ZMod q, selectedUnitNumeratorFourier A h * (zmodTruePrimePair n β h - M h)).re := by
  rw [show (∑ h : ZMod q, selectedUnitNumeratorFourier A h * (zmodTruePrimePair n β h - M h)) =
      ∑ h : ZMod q, selectedUnitNumeratorFourier A h * zmodTruePrimePair n β h by
    simp only [mul_sub, sum_sub_distrib, sum_selectedUnitNumeratorFourier_mul_eq_zero_of_invariant A M hM, sub_zero]]
  have h := sum_selectedUnitNumeratorFourier_mul A (zmodTruePrimePair n β)
  simp_rw [← fullPrimeLogSeries_norm_sq_eq_zmodTruePrimePair] at h
  simpa only [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.ofReal_re] using
    (congrArg Complex.re h).symm

/-- The canonical averaged main term on a unit orbit of pair classes. -/
noncomputable def zmodUnitOrbitAverage {q : ℕ} [NeZero q] (P : ZMod q → ℂ) (h : ZMod q) : ℂ :=
  (∑ a : (ZMod q)ˣ, P ((a : ZMod q) * h)) / (q.totient : ℂ)

theorem zmodUnitOrbitAverage_invariant {q : ℕ} [NeZero q] (P : ZMod q → ℂ)
    (u : (ZMod q)ˣ) (h : ZMod q) : zmodUnitOrbitAverage P ((u : ZMod q) * h) = zmodUnitOrbitAverage P h := by
  unfold zmodUnitOrbitAverage
  congr 1
  simpa only [Equiv.coe_mulRight, Units.val_mul, mul_assoc] using
    Equiv.sum_comp (Equiv.mulRight u) (fun a : (ZMod q)ˣ => P ((a : ZMod q) * h))

theorem zmod_gcd_val_unit_mul {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (h : ZMod q) :
    ((u : ZMod q) * h).val.gcd q = h.val.gcd q := by
  rw [ZMod.val_mul, ← Nat.gcd_rec, (ZMod.val_coe_unit_coprime u).gcd_mul_left_cancel_right, Nat.gcd_comm]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.fullPrimeLogSeries_norm_sq_eq_zmodTruePrimePair
#print axioms Goldbach.PrivateResearch.selectedUnitNumeratorFourier_zero
#print axioms Goldbach.PrivateResearch.sum_selectedUnitNumeratorFourier_mul_eq_zero_of_invariant
#print axioms Goldbach.PrivateResearch.selectedTruePrimeEnergy_sub_density_eq_signed_pair_remainder
#print axioms Goldbach.PrivateResearch.zmodUnitOrbitAverage_invariant
#print axioms Goldbach.PrivateResearch.zmod_gcd_val_unit_mul
