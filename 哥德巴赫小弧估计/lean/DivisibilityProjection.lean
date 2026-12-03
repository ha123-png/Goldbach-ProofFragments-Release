module

public import SparsePrimeResidual
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace Goldbach.PrivateResearch

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem shift_phase (k : ℕ) (t u : ℝ) :
    phase ((k : ℝ) * (t + u)) = phase ((k : ℝ) * t) * phase ((k : ℝ) * u) := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem finEquiv_eq_natCast (g : ℕ) [NeZero g] (j : Fin g) :
    ZMod.finEquiv g j = (j.val : ZMod g) := by
  have h : (ZMod.finEquiv g j).val = j.val := by
    cases g with
    | zero => exact j.elim0
    | succ g => rfl
  rw [← h, ZMod.natCast_zmod_val]

private theorem stdAddChar_mul_eq_phase (g : ℕ) [NeZero g] (k j : ℕ) :
    ZMod.stdAddChar ((k : ZMod g) * (j : ZMod g)) = phase ((k : ℝ) * (j / (g : ℝ))) := by
  have h := ZMod.stdAddChar_coe (N := g) (k * j : ℤ)
  push_cast at h
  rw [h, phase]
  congr 1
  push_cast
  ring

private theorem phase_sum (g : ℕ) [NeZero g] (k : ℕ) :
    (∑ j ∈ Finset.range g, phase ((k : ℝ) * (j / (g : ℝ)))) =
      if g ∣ k then (g : ℂ) else 0 := by
  have hSum : (∑ j : ZMod g, ZMod.stdAddChar ((k : ZMod g) * j)) =
      if g ∣ k then (g : ℂ) else 0 := by
    by_cases hd : g ∣ k
    · have hz := (ZMod.natCast_eq_zero_iff k g).mpr hd
      simp [hz, hd, ZMod.card, nsmul_eq_mul]
    · have hn : (k : ZMod g) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff k g).mp hz)
      rw [ite_eq_right hd]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar g hn)
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin g, ZMod.stdAddChar ((k : ZMod g) * ZMod.finEquiv g j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [finEquiv_eq_natCast, stdAddChar_mul_eq_phase]
    _ = ∑ j : ZMod g, ZMod.stdAddChar ((k : ZMod g) * j) :=
      (ZMod.finEquiv g).toEquiv.sum_comp fun j => ZMod.stdAddChar ((k : ZMod g) * j)
    _ = _ := hSum

/-- Averaging over the `g` equally spaced shifts keeps exactly the multiples of `g`. -/
theorem average_shift_polynomial (I : Finset ℕ) (F : ℕ → ℂ) {g : ℕ} (hg : 0 < g) (t : ℝ) :
    (∑ j ∈ Finset.range g, residualPolynomial I F (t + j / (g : ℝ))) / (g : ℂ) =
      residualPolynomial (I.filter fun k => g ∣ k) F t := by
  let _ : NeZero g := ⟨hg.ne'⟩
  have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  simp_rw [residualPolynomial_eq_sum]
  change (∑ j ∈ Finset.range g, ∑ k ∈ I,
    F k * phase ((k : ℝ) * (t + j / (g : ℝ)))) / (g : ℂ) =
      ∑ k ∈ I.filter (fun k => g ∣ k), F k * phase ((k : ℝ) * t)
  simp_rw [shift_phase, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, phase_sum]
  by_cases hd : g ∣ k <;> simp [hd, hgC]

private theorem moebius_divisor_indicator {q : ℕ} (hq : 0 < q) (k : ℕ) :
    - (∑ d ∈ q.divisors.erase 1,
        if d ∣ k then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if k.Coprime q then 0 else 1 := by
  have hgcd : Nat.gcd k q ≠ 0 := (Nat.gcd_pos_of_pos_right k hq).ne'
  have hFilter : q.divisors.filter (fun d => d ∣ k) = (Nat.gcd k q).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hgcd, hq.ne', and_comm]
  have hSum : (∑ d ∈ q.divisors, if d ∣ k then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if k.Coprime q then 1 else 0 := by
    rw [← Finset.sum_filter, hFilter]
    have h : (∑ d ∈ (Nat.gcd k q).divisors, ArithmeticFunction.moebius d) =
        if Nat.gcd k q = 1 then (1 : ℤ) else 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
    have hc := congrArg (fun z : ℤ => (z : ℂ)) h
    by_cases hk : k.Coprime q
    · simp [Nat.Coprime, hk]
    · simpa [Nat.Coprime, hk] using hc
  have hOne : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, hq.ne'⟩
  rw [← Finset.sum_erase_add _ _ hOne] at hSum
  simp only [one_dvd, ite_eq_left, ArithmeticFunction.moebius_apply_one, Int.cast_one] at hSum
  calc
    _ = 1 - ((∑ d ∈ q.divisors.erase 1,
        if d ∣ k then (ArithmeticFunction.moebius d : ℂ) else 0) + 1) := by ring
    _ = _ := by
      rw [hSum]
      split_ifs <;> ring

/-- The non-coprime coefficients are an exact Möbius combination of shift averages. -/
theorem noncoprime_polynomial_eq_shift_averages (I : Finset ℕ) (F : ℕ → ℂ)
    {q : ℕ} (hq : 0 < q) (t : ℝ) :
    residualPolynomial (I.filter fun k => ¬ k.Coprime q) F t =
      - ∑ d ∈ q.divisors.erase 1, (ArithmeticFunction.moebius d : ℂ) *
        ((∑ j ∈ Finset.range d, residualPolynomial I F (t + j / (d : ℝ))) / (d : ℂ)) := by
  let A (k : ℕ) := F k * phase ((k : ℝ) * t)
  calc
    _ = ∑ k ∈ I, (-(∑ d ∈ q.divisors.erase 1,
        if d ∣ k then (ArithmeticFunction.moebius d : ℂ) else 0)) * A k := by
      rw [residualPolynomial_eq_sum]
      change (∑ k ∈ I.filter (fun k => ¬ k.Coprime q), A k) = _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rw [moebius_divisor_indicator hq]
      by_cases hk : k.Coprime q <;> simp [hk]
    _ = -∑ d ∈ q.divisors.erase 1, (ArithmeticFunction.moebius d : ℂ) *
        residualPolynomial (I.filter fun k => d ∣ k) F t := by
      simp only [neg_mul, Finset.sum_neg_distrib, residualPolynomial_eq_sum, Finset.sum_filter]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro k _
      by_cases hd : d ∣ k <;> simp [hd, A, phase]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos
        (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)) hq
      rw [average_shift_polynomial I F hpos]

end Goldbach.PrivateResearch
