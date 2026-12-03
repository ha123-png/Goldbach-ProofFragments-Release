import CardinalFejerGrid
import SparsePrimeResidual
import DyadicPrimeEnergyComparison

open Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

private theorem phase_mul_conj (k l : ℤ) (t : ℝ) :
    integerFourierPhase k t * conj (integerFourierPhase l t) =
      integerFourierPhase (k - l) t := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_shift_mul_character (h r : ℤ) (t u : ℝ) :
    integerFourierPhase (-r) u * integerFourierPhase h (t + u) =
      integerFourierPhase h t * integerFourierPhase (h - r) u := by
  simp only [integerFourierPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem residualPolynomial_energy_pair_sum (I : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) :
    (↑(‖residualPolynomial I w t‖ ^ 2) : ℂ) =
      ∑ p ∈ I, ∑ l ∈ I, w p * conj (w l) * integerFourierPhase ((p : ℤ) - (l : ℤ)) t := by
  have hPhase (p : ℕ) :
      Complex.exp (((2 * Real.pi * ((p : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
        integerFourierPhase (p : ℤ) t := by
    simp only [integerFourierPhase, Int.cast_natCast]
  simp only [residualPolynomial_eq_sum, hPhase, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, mul_mul_mul_comm, phase_mul_conj]

private theorem lag_character_single_mode {q : ℕ} (hq : 0 < q) (h r : ℤ) (t : ℝ) (c : ℂ) :
    (∑ a ∈ range q, integerFourierPhase (-r) ((a : ℝ) / q) *
      (c * integerFourierPhase h (t + (a : ℝ) / q))) / (q : ℂ) =
      if Int.ModEq (q : ℤ) h r then c * integerFourierPhase h t else 0 := by
  have hTerm (a : ℕ) :
      integerFourierPhase (-r) ((a : ℝ) / q) *
          (c * integerFourierPhase h (t + (a : ℝ) / q)) =
        (c * integerFourierPhase h t) * integerFourierPhase (h - r) ((a : ℝ) / q) := by
    rw [mul_left_comm, phase_shift_mul_character, ← mul_assoc]
  have hResidue : ((h - r : ℤ) : ZMod q) = 0 ↔ Int.ModEq (q : ℤ) h r := by
    rw [Int.cast_sub, sub_eq_zero, ZMod.intCast_eq_intCast_iff]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp_rw [hTerm]
  rw [← Finset.mul_sum, mul_div_assoc, sum_grid_integerFourierPhase q hq]
  by_cases hr : Int.ModEq (q : ℤ) h r
  · rw [ite_eq_left (hResidue.mpr hr), ite_eq_left hr, div_self hqC, mul_one]
  · rw [ite_eq_right (fun hd => hr (hResidue.mp hd)), ite_eq_right hr, zero_div, mul_zero]

/-- The normalized character average of the polynomial energy selects the signed lags
congruent to the requested residue. -/
theorem residualPolynomial_lag_character_eq_pair_sum {q : ℕ} (hq : 0 < q) (r : ℤ)
    (I : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) :
    (∑ a ∈ range q, integerFourierPhase (-r) ((a : ℝ) / q) *
      (↑(‖residualPolynomial I w (t + (a : ℝ) / q)‖ ^ 2) : ℂ)) / (q : ℂ) =
      ∑ p ∈ I, ∑ l ∈ I.filter (fun l : ℕ => Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) r),
        w p * conj (w l) * integerFourierPhase ((p : ℤ) - (l : ℤ)) t := by
  simp only [residualPolynomial_energy_pair_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  exact lag_character_single_mode hq ((p : ℤ) - (l : ℤ)) r t (w p * conj (w l))

/-- For the actual late odd-prime log series, the selected lags are differences
of odd primes in the original sharp interval. -/
theorem lateOddPrimeLogSeries_lag_character_eq_pair_sum {q : ℕ} (hq : 0 < q) (r : ℤ)
    (n X : ℕ) (t : ℝ) :
    let I := (oddPrimeIndices n).filter (X < ·)
    (∑ a ∈ range q, integerFourierPhase (-r) ((a : ℝ) / q) *
      (↑(‖lateOddPrimeLogSeries n X (t + (a : ℝ) / q)‖ ^ 2) : ℂ)) / (q : ℂ) =
      ∑ p ∈ I, ∑ l ∈ I.filter (fun l : ℕ => Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) r),
        ((Real.log (p : ℝ) : ℂ) * (Real.log (l : ℝ) : ℂ)) *
          integerFourierPhase ((p : ℤ) - (l : ℤ)) t := by
  dsimp only [lateOddPrimeLogSeries]
  simpa only [Complex.conj_ofReal] using
    residualPolynomial_lag_character_eq_pair_sum hq r ((oddPrimeIndices n).filter (X < ·))
      (fun p => (Real.log (p : ℝ) : ℂ)) t

/-- Subtracting the real parts of the selected characters removes exactly their
congruence classes of signed lags from the polynomial energy. -/
theorem residualPolynomial_energy_sub_lag_characters_eq_pair_sum {q : ℕ} (hq : 0 < q)
    (R : Finset ℕ) (hR : R ⊆ range q) (I : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) :
    ‖residualPolynomial I w t‖ ^ 2 -
      (∑ r ∈ R, ((∑ a ∈ range q, integerFourierPhase (-(r : ℤ)) ((a : ℝ) / q) *
        (↑(‖residualPolynomial I w (t + (a : ℝ) / q)‖ ^ 2) : ℂ)) / (q : ℂ)).re) =
      (∑ p ∈ I, ∑ l ∈ I.filter (fun l : ℕ =>
        ¬ ∃ r ∈ R, Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) (r : ℤ)),
        w p * conj (w l) * integerFourierPhase ((p : ℤ) - (l : ℤ)) t).re := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let residue (p l : ℕ) := (((p : ℤ) - (l : ℤ) : ℤ) : ZMod q).val
  let pairTerm (p l : ℕ) := w p * conj (w l) * integerFourierPhase ((p : ℤ) - (l : ℤ)) t
  let character (r : ℕ) : ℂ :=
    (∑ a ∈ range q, integerFourierPhase (-(r : ℤ)) ((a : ℝ) / q) *
      (↑(‖residualPolynomial I w (t + (a : ℝ) / q)‖ ^ 2) : ℂ)) / (q : ℂ)
  have hClass (p l r : ℕ) (hr : r ∈ R) :
      Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) (r : ℤ) ↔ residue p l = r := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
    constructor
    · intro h
      simpa only [residue, ZMod.val_natCast_of_lt (mem_range.mp (hR hr))] using
        congrArg ZMod.val h
    · intro h
      rw [← h]
      exact (ZMod.natCast_zmod_val _).symm
  have hDeleted (p l : ℕ) :
      (∃ r ∈ R, Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) (r : ℤ)) ↔ residue p l ∈ R := by
    constructor
    · rintro ⟨r, hr, hl⟩
      rw [(hClass p l r hr).mp hl]
      exact hr
    · intro hr
      exact ⟨residue p l, hr, (hClass p l _ hr).mpr rfl⟩
  have hCharacter (r : ℕ) :
      character r =
        ∑ p ∈ I, ∑ l ∈ I.filter (fun l : ℕ => Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) (r : ℤ)),
          pairTerm p l :=
    residualPolynomial_lag_character_eq_pair_sum hq r I w t
  have hProjected : (∑ r ∈ R, character r) =
      ∑ p ∈ I, ∑ l ∈ I.filter (fun l => residue p l ∈ R), pairTerm p l := by
    simp_rw [hCharacter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    calc
      _ = ∑ r ∈ R, ∑ l ∈ I.filter (fun l => residue p l = r), pairTerm p l := by
        apply Finset.sum_congr rfl
        intro r hr
        exact Finset.sum_congr (Finset.filter_congr fun l _ => hClass p l r hr) (fun _ _ => rfl)
      _ = _ := Finset.sum_fiberwise_eq_sum_filter I R (residue p) (pairTerm p)
  have hSplit : (↑(‖residualPolynomial I w t‖ ^ 2) : ℂ) - (∑ r ∈ R, character r) =
      ∑ p ∈ I, ∑ l ∈ I.filter (fun l : ℕ =>
        ¬ ∃ r ∈ R, Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) (r : ℤ)), pairTerm p l := by
    rw [residualPolynomial_energy_pair_sum, hProjected, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    change (∑ l ∈ I, pairTerm p l) - (∑ l ∈ I.filter (fun l => residue p l ∈ R), pairTerm p l) = _
    rw [← Finset.sum_filter_add_sum_filter_not I (fun l => residue p l ∈ R) (f := pairTerm p),
      add_comm, add_sub_cancel_right]
    simp only [hDeleted]
  simpa only [Complex.sub_re, Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re hSplit

/-- The exact deletion identity for the actual log-weighted odd primes in the late interval. -/
theorem lateOddPrimeLogSeries_energy_sub_lag_characters_eq_pair_sum {q : ℕ} (hq : 0 < q)
    (R : Finset ℕ) (hR : R ⊆ range q) (n X : ℕ) (t : ℝ) :
    let I := (oddPrimeIndices n).filter (X < ·)
    ‖lateOddPrimeLogSeries n X t‖ ^ 2 -
      (∑ r ∈ R, ((∑ a ∈ range q, integerFourierPhase (-(r : ℤ)) ((a : ℝ) / q) *
        (↑(‖lateOddPrimeLogSeries n X (t + (a : ℝ) / q)‖ ^ 2) : ℂ)) / (q : ℂ)).re) =
      (∑ p ∈ I, ∑ l ∈ I.filter (fun l : ℕ =>
        ¬ ∃ r ∈ R, Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) (r : ℤ)),
        ((Real.log (p : ℝ) : ℂ) * (Real.log (l : ℝ) : ℂ)) *
          integerFourierPhase ((p : ℤ) - (l : ℤ)) t).re := by
  dsimp only [lateOddPrimeLogSeries]
  simpa only [Complex.conj_ofReal] using
    residualPolynomial_energy_sub_lag_characters_eq_pair_sum hq R hR
      ((oddPrimeIndices n).filter (X < ·)) (fun p => (Real.log (p : ℝ) : ℂ)) t

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.residualPolynomial_lag_character_eq_pair_sum
#print axioms Goldbach.PrivateResearch.lateOddPrimeLogSeries_lag_character_eq_pair_sum
#print axioms Goldbach.PrivateResearch.residualPolynomial_energy_sub_lag_characters_eq_pair_sum
#print axioms Goldbach.PrivateResearch.lateOddPrimeLogSeries_energy_sub_lag_characters_eq_pair_sum
