import TightGuardedDifferences
import FejerFiniteSpectrum

open Finset

namespace Goldbach.PrivateResearch.FrozenFarey

/-- Two independent uniform indices in the interval of length H. -/
def tightFejerShiftPairs (H : ℕ) : Finset (ℕ × ℕ) :=
  range H ×ˢ range H

/-- Signed displacement of a Fejér pair, with integral spacing d. -/
def tightFejerShiftOffset (d : ℤ) (pair : ℕ × ℕ) : ℤ :=
  d * ((pair.1 : ℤ) - (pair.2 : ℤ))

noncomputable def tightFejerShiftWeight (H : ℕ) (_ : ℕ × ℕ) : ℝ :=
  ((H : ℝ) ^ 2)⁻¹

theorem tightFejerShiftWeight_nonneg (H : ℕ) (pair : ℕ × ℕ) :
    0 ≤ tightFejerShiftWeight H pair :=
  inv_nonneg.mpr (sq_nonneg (H : ℝ))

theorem sum_tightFejerShiftWeight_eq_one {H : ℕ} (hH : 0 < H) :
    (∑ p ∈ tightFejerShiftPairs H, tightFejerShiftWeight H p) = 1 := by
  have hReal : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  simp only [tightFejerShiftWeight, sum_const, nsmul_eq_mul, tightFejerShiftPairs,
    card_product, card_range, Nat.cast_mul, pow_two]
  exact mul_inv_cancel₀ (mul_ne_zero hReal hReal)

private theorem fejerShiftPhase_add (a b : ℤ) (t : ℝ) :
    integerFourierPhase (a + b) t = integerFourierPhase a t * integerFourierPhase b t := by
  unfold integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fejerShiftPhase_mul (d k : ℤ) (t : ℝ) :
    integerFourierPhase (d * k) t = integerFourierPhase k ((d : ℝ) * t) := by
  unfold integerFourierPhase
  congr 1
  push_cast
  ring

/-- Fejér averaging multiplies the real phase by the normalized Fejér polynomial. -/
theorem sum_tightFejerShiftWeight_mul_phase_re (H : ℕ) (d h : ℤ) (t : ℝ) :
    (∑ p ∈ tightFejerShiftPairs H, tightFejerShiftWeight H p *
      (integerFourierPhase (h + tightFejerShiftOffset d p) t).re) =
      normalizedFejer H ((d : ℝ) * t) * (integerFourierPhase h t).re := by
  let F (p : ℕ × ℕ) := integerFourierPhase
    ((p.1 : ℤ) - (p.2 : ℤ)) ((d : ℝ) * t)
  have hFejer :
      (∑ p ∈ tightFejerShiftPairs H, (tightFejerShiftWeight H p : ℂ) * F p) =
        (normalizedFejer H ((d : ℝ) * t) : ℂ) := by
    rw [normalizedFejer_coe_eq_pairSum]
    simp only [tightFejerShiftWeight, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, ← mul_sum, tightFejerShiftPairs, sum_product, F]
    exact (div_eq_inv_mul _ _).symm
  have hComplex :
      (∑ p ∈ tightFejerShiftPairs H, (tightFejerShiftWeight H p : ℂ) *
        integerFourierPhase (h + tightFejerShiftOffset d p) t) =
        (normalizedFejer H ((d : ℝ) * t) : ℂ) * integerFourierPhase h t := by
    rw [← hFejer, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [fejerShiftPhase_add, tightFejerShiftOffset, fejerShiftPhase_mul]
    change (tightFejerShiftWeight H p : ℂ) * (integerFourierPhase h t * F p) =
      (tightFejerShiftWeight H p : ℂ) * F p * integerFourierPhase h t
    ring
  simpa only [Complex.re_sum, Complex.re_ofReal_mul] using congrArg Complex.re hComplex

private theorem phase_rational_eq_stdAddChar {q : ℕ} [NeZero q] (a : ℕ) (h : ℤ) :
    integerFourierPhase h ((a : ℝ) / q) =
      ZMod.stdAddChar ((a : ZMod q) * (h : ZMod q)) := by
  have hc := ZMod.stdAddChar_coe (N := q) ((a : ℤ) * h)
  push_cast at hc
  rw [hc]
  unfold integerFourierPhase
  congr 1
  push_cast
  ring

/-- The actual signed row uses real parts of the positive Fourier phase. -/
theorem tightDifferenceRow_eq_centers {n q : ℕ} (hq : 0 < q) (S : Finset ℕ) (h : ℤ) :
    tightDifferenceRow n q S h =
      ∑ a ∈ reducedNumerators q,
        staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
          q S a * (integerFourierPhase h ((a : ℝ) / q)).re := by
  letI : NeZero q := ⟨hq.ne'⟩
  simp only [tightDifferenceRow, dite_eq_right hq.ne', signedPrimitiveLag, Complex.re_sum,
    Complex.re_ofReal_mul, phase_rational_eq_stdAddChar]

private theorem fejer_weighted_sum_comm {P Q : Type*} (s : Finset P) (t : Finset Q)
    (f : P → ℝ) (g : Q → ℝ) (x : P → Q → ℝ) :
    (∑ p ∈ s, f p * ∑ q ∈ t, g q * x p q) =
      ∑ q ∈ t, g q * ∑ p ∈ s, f p * x p q := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  rw [mul_comm (f p) (g q)]

/-- The Fejér-weighted translations of the actual tight kernel equal its
center sum with the normalized Fejér multiplier. -/
theorem tightDifferenceKernel_fejerAverage_eq (n H : ℕ) (d h : ℤ)
    (A : ℕ → Finset ℕ) :
    (∑ p ∈ tightFejerShiftPairs H, tightFejerShiftWeight H p *
      tightDifferenceKernel n A (h + tightFejerShiftOffset d p)) =
      2 * ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        ∑ a ∈ reducedNumerators q,
          staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
            q (A q) a * normalizedFejer H ((d : ℝ) * ((a : ℝ) / q)) *
              (integerFourierPhase h ((a : ℝ) / q)).re := by
  let I := tightFejerShiftPairs H
  let Q := regularLongDenominators n
  let w := staticDirichletWidth n
  let c := tightFejerShiftWeight H
  let R (p : ℕ × ℕ) (q : ℕ) := tightDifferenceRow n q (A q)
    (h + tightFejerShiftOffset d p)
  calc
    _ = 2 * ∑ p ∈ I, c p * ∑ q ∈ Q, w q * R p q := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      change c p * (2 * ∑ q ∈ Q, w q * R p q) = 2 * (c p * ∑ q ∈ Q, w q * R p q)
      rw [mul_left_comm (c p) 2]
    _ = 2 * ∑ q ∈ Q, w q * ∑ p ∈ I, c p * R p q := by
      rw [fejer_weighted_sum_comm I Q c w R]
    _ = _ := by
      apply congrArg (fun x : ℝ => 2 * x)
      apply sum_congr rfl
      intro q hq
      have hqpos : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
      let W := staticLongHighConductorWeight
        ((tightConductorRowCutoff (conductorLogScale n) q)^2) q (A q)
      apply congrArg (fun x : ℝ => w q * x)
      change (∑ p ∈ I, c p * tightDifferenceRow n q (A q) (h + tightFejerShiftOffset d p)) =
        ∑ a ∈ reducedNumerators q, W a * normalizedFejer H ((d : ℝ) * ((a : ℝ) / q)) *
          (integerFourierPhase h ((a : ℝ) / q)).re
      simp_rw [tightDifferenceRow_eq_centers hqpos]
      change (∑ p ∈ I, c p * ∑ a ∈ reducedNumerators q, W a *
        (integerFourierPhase (h + tightFejerShiftOffset d p) ((a : ℝ) / q)).re) = _
      rw [fejer_weighted_sum_comm]
      apply sum_congr rfl
      intro a _
      change W a * (∑ p ∈ tightFejerShiftPairs H, tightFejerShiftWeight H p *
        (integerFourierPhase (h + tightFejerShiftOffset d p) ((a : ℝ) / q)).re) = _
      rw [sum_tightFejerShiftWeight_mul_phase_re]
      ring

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.sum_tightFejerShiftWeight_eq_one
#print axioms Goldbach.PrivateResearch.FrozenFarey.sum_tightFejerShiftWeight_mul_phase_re
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightDifferenceRow_eq_centers
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightDifferenceKernel_fejerAverage_eq

