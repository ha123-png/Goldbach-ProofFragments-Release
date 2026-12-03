module

public import NearRootNonunitInputs
public import VaughanTypeIOriginalSections
import Mathlib.Tactic.Positivity

public section

open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Goldbach.PrivateResearch

open OAI.Problem337

/-- The authentic Vaughan phase and the phase of the shift projection use
the same exponential, with the factors commuted. -/
theorem vaughan_weightedSum_eq_residualPolynomial (I : Finset ℕ)
    (f : ArithmeticFunction ℝ) (t : ℝ) :
    Vaughan.weightedSum I (fun k => RealPhase.phase (t * k)) f =
      residualPolynomial I (fun k => (f k : ℂ)) t := by
  rw [Vaughan.weightedSum, residualPolynomial_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [RealPhase.phase, mul_comm t (k : ℝ), mul_comm Complex.I]

/-- Pointwise bound for the nonunit part of the first authentic Vaughan Type I
term on a reduced rational arc. -/
theorem norm_noncoprime_vaughan_first_typeI_le
    (n U : ℕ) {a q : ℕ} {t : ℝ} (hn : 1 ≤ n) (hq : 0 < q) (hqn : q ≤ n)
    (ha : a.Coprime q) (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖Vaughan.weightedSum ((Finset.Ioc 0 n).filter fun k => ¬ k.Coprime q)
        (fun k => RealPhase.phase (t * k))
        (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤
      16 * (1 + Real.log (2 * (n : ℝ))) ^ 2 * (q.divisors.card : ℝ) *
        (((n : ℝ) / q) * (q.divisors.card : ℝ) + U + q) := by
  rw [vaughan_weightedSum_eq_residualPolynomial]
  refine norm_noncoprime_polynomial_le_of_farey (Finset.Ioc 0 n) _ t n U
    (16 * (1 + Real.log (2 * (n : ℝ))) ^ 2) hq ha (Nat.cast_nonneg n)
    (Nat.cast_nonneg U) (by positivity) hApprox ?_
  intro x c r hr hrq hc hErr
  rw [← vaughan_weightedSum_eq_residualPolynomial]
  exact VaughanHyperbolic.first_typeI_normalized_bound x c r hr hc hErr n U hn (hrq.trans hqn)

/-- Pointwise bound for the nonunit part of the second authentic Vaughan Type I
term on a reduced rational arc. -/
theorem norm_noncoprime_vaughan_second_typeI_le
    (n U V : ℕ) {a q : ℕ} {t : ℝ} (hn : 1 ≤ n) (hq : 0 < q) (hqn : q ≤ n)
    (ha : a.Coprime q) (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖Vaughan.weightedSum ((Finset.Ioc 0 n).filter fun k => ¬ k.Coprime q)
        (fun k => RealPhase.phase (t * k)) (Vaughan.typeICoefficient U V * ζ)‖ ≤
      8 * (1 + Real.log (2 * (n : ℝ))) ^ 2 * (q.divisors.card : ℝ) *
        (((n : ℝ) / q) * (q.divisors.card : ℝ) + ((U * V : ℕ) : ℝ) + q) := by
  rw [vaughan_weightedSum_eq_residualPolynomial]
  refine norm_noncoprime_polynomial_le_of_farey (Finset.Ioc 0 n) _ t n
    ((U * V : ℕ) : ℝ) (8 * (1 + Real.log (2 * (n : ℝ))) ^ 2) hq ha
    (Nat.cast_nonneg n) (Nat.cast_nonneg (U * V)) (by positivity) hApprox ?_
  intro x c r hr hrq hc hErr
  rw [← vaughan_weightedSum_eq_residualPolynomial]
  simpa only [Nat.cast_mul] using
    VaughanHyperbolic.second_typeI_normalized_bound x c r hr hc hErr n U V hn (hrq.trans hqn)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_noncoprime_vaughan_first_typeI_le
#print axioms Goldbach.PrivateResearch.norm_noncoprime_vaughan_second_typeI_le
