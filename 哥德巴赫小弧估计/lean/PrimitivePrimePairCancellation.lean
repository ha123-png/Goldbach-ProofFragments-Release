import LagResiduePolynomial
import CubePrefixPrimeEnergy

open Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- A unit acts trivially on every additive residue killed by doubling. -/
theorem unit_mul_of_double_eq_zero {q a : ℕ} (ha : a.Coprime q) {h : ZMod q}
    (h2 : 2*h = 0) : (a : ZMod q)*h = h := by
  by_cases hq : Even q
  · have haOdd := (ha.coprime_dvd_right hq.two_dvd).odd_of_right
    obtain ⟨k,hk⟩ := haOdd
    rw [hk]
    push_cast
    linear_combination (k : ZMod q) * h2
  · have ho := (Nat.not_even_iff_odd.mp hq).coprime_two_left
    have hu : IsUnit (2 : ZMod q) := by
      exact (ZMod.isUnit_iff_coprime 2 q).mpr ho
    have hz := hu.mul_right_eq_zero.mp h2
    simp [hz]

private theorem phase_at_primitive_translate {q : ℕ} [NeZero q] (a : ℕ) (h : ℤ) (β : ℝ) :
    integerFourierPhase h ((a:ℝ)/q+β) =
      integerFourierPhase h β * ZMod.stdAddChar ((a:ZMod q)*(h:ZMod q)) := by
  have hc := ZMod.stdAddChar_coe (N:=q) ((a:ℤ)*h)
  push_cast at hc
  rw [hc]
  unfold integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The centered primitive row coefficient of a signed lag. -/
noncomputable def signedPrimitiveLag {q : ℕ} [NeZero q] (A : Finset ℕ)
    (w : ℕ → ℝ) (h : ℤ) : ℂ :=
  ∑ a ∈ A, (w a : ℂ) * ZMod.stdAddChar ((a:ZMod q)*(h:ZMod q))

theorem signedPrimitiveLag_eq_zero {q : ℕ} [NeZero q] (A : Finset ℕ)
    (hA : ∀ a ∈ A, a.Coprime q) (w : ℕ → ℝ) (hW : ∑ a ∈ A, w a = 0)
    (h : ℤ) (hd : 2*(h:ZMod q) = 0) : signedPrimitiveLag (q:=q) A w h = 0 := by
  unfold signedPrimitiveLag
  rw [sum_congr rfl (fun a ha => congrArg (fun x => (w a:ℂ)*ZMod.stdAddChar x)
    (unit_mul_of_double_eq_zero (hA a ha) hd)), ← sum_mul, ← Complex.ofReal_sum, hW]
  simp

private theorem polynomial_energy_pair_sum (I : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ‖residualPolynomial I c t‖^2 =
      (∑ p ∈ I, ∑ l ∈ I, c p * conj (c l) * integerFourierPhase ((p:ℤ)-l) t).re := by
  simpa using residualPolynomial_energy_sub_lag_characters_eq_pair_sum
    (q:=1) (by decide) ∅ (empty_subset _) I c t

/-- For zero-sum weights on primitive numerators, the covariance only contains
ordered pairs whose doubled difference is nonzero modulo q. -/
theorem primitive_polynomial_covariance_eq_pairs {q : ℕ} [NeZero q] (A : Finset ℕ)
    (hA : ∀ a ∈ A, a.Coprime q) (w : ℕ → ℝ) (hW : ∑ a ∈ A, w a = 0)
    (I : Finset ℕ) (c : ℕ → ℂ) (β : ℝ) :
    (∑ a ∈ A, w a * ‖residualPolynomial I c ((a:ℝ)/q+β)‖^2) =
      (∑ p ∈ I, ∑ l ∈ I.filter (fun l : ℕ => 2*((p:ZMod q)-(l:ZMod q)) ≠ 0),
        c p * conj (c l) * integerFourierPhase ((p:ℤ)-l) β *
          signedPrimitiveLag (q:=q) A w ((p:ℤ)-l)).re := by
  let F (p l : ℕ) := c p * conj (c l) * integerFourierPhase ((p:ℤ)-l) β
  let X (a p l : ℕ) := (w a:ℂ) * ZMod.stdAddChar ((a:ZMod q)*((p:ZMod q)-(l:ZMod q)))
  have hAexp (a : ℕ) :
      w a * ‖residualPolynomial I c ((a:ℝ)/q+β)‖^2 =
      (∑ p ∈ I, ∑ l ∈ I, F p l * X a p l).re := by
    rw [polynomial_energy_pair_sum, ← Complex.re_ofReal_mul]
    simp only [mul_sum, phase_at_primitive_translate, Int.cast_sub, Int.cast_natCast]
    apply congrArg Complex.re
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro l _
    dsimp only [F,X]
    ring
  simp_rw [hAexp]
  rw [← Complex.re_sum, sum_comm]
  apply congrArg Complex.re
  apply sum_congr rfl
  intro p _
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro l _
  rw [← mul_sum]
  have hX : (∑ a ∈ A, X a p l) = signedPrimitiveLag (q:=q) A w ((p:ℤ)-l) := by
    simp only [X,signedPrimitiveLag,Int.cast_sub,Int.cast_natCast]
  rw [hX]
  split_ifs with hh
  · rfl
  · rw [signedPrimitiveLag_eq_zero A hA w hW _ (by
        simpa only [Int.cast_sub,Int.cast_natCast,not_ne_iff] using hh),mul_zero]

/-- Exactly the primes retained by the frozen polynomial, including both endpoints
with the strict cube cutoff from the leased statement. -/
def cubeRetainedPrimes (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun k => k.Prime ∧ n < k^3

theorem frozenCubePrimeLogSeries_eq_retained (n : ℕ) (t : ℝ) :
    frozenCubePrimeLogSeries n t =
      residualPolynomial (cubeRetainedPrimes n) (fun p => (Real.log p:ℂ)) t := by
  rw [frozenCubePrimeLogSeries_eq_sum,residualPolynomial_eq_sum,cubeRetainedPrimes,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> by_cases hc : p^3 ≤ n <;>
    simp [hp,hc,not_lt_of_ge,lt_of_not_ge,fullPrimeLog,primeSeriesPhase]

theorem frozen_primitive_covariance_eq_retained_prime_pairs {q : ℕ} [NeZero q] (A : Finset ℕ)
    (hA : ∀ a ∈ A, a.Coprime q) (w : ℕ → ℝ) (hW : ∑ a ∈ A, w a = 0)
    (n : ℕ) (β : ℝ) :
    (∑ a ∈ A, w a * ‖frozenCubePrimeLogSeries n ((a:ℝ)/q+β)‖^2) =
      (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ (cubeRetainedPrimes n).filter
        (fun l : ℕ => 2*((p:ZMod q)-(l:ZMod q)) ≠ 0),
        ((Real.log p:ℂ)*(Real.log l:ℂ)) * integerFourierPhase ((p:ℤ)-l) β *
          signedPrimitiveLag (q:=q) A w ((p:ℤ)-l)).re := by
  simp_rw [frozenCubePrimeLogSeries_eq_retained]
  simpa only [Complex.conj_ofReal] using primitive_polynomial_covariance_eq_pairs
    A hA w hW (cubeRetainedPrimes n) (fun p => (Real.log p:ℂ)) β

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.unit_mul_of_double_eq_zero
#print axioms Goldbach.PrivateResearch.frozen_primitive_covariance_eq_retained_prime_pairs
