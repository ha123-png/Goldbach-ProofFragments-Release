module

public import DivisibilityProjection
public import SharpPolynomialParseval
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FunProp

public section

open MeasureTheory
open Finset
open scoped BigOperators Interval

namespace Goldbach.PrivateResearch

private theorem coprime_polynomial_eq_divisor_sum (I : Finset ℕ) (c : ℕ → ℂ)
    {q : ℕ} (hq : 0 < q) (t : ℝ) :
    residualPolynomial (I.filter (fun k => k.Coprime q)) c t =
      ∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℂ) *
        residualPolynomial (I.filter (fun k => g ∣ k)) c t := by
  have hSplit : residualPolynomial (I.filter (fun k => k.Coprime q)) c t +
      residualPolynomial (I.filter (fun k => ¬k.Coprime q)) c t = residualPolynomial I c t := by
    simp only [residualPolynomial_eq_sum, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Coprime q <;> simp [hk]
  have hNon : residualPolynomial (I.filter (fun k => ¬k.Coprime q)) c t =
      -∑ g ∈ q.divisors.erase 1, (ArithmeticFunction.moebius g : ℂ) *
        residualPolynomial (I.filter (fun k => g ∣ k)) c t := by
    rw [noncoprime_polynomial_eq_shift_averages I c hq t]
    congr 1
    apply Finset.sum_congr rfl
    intro g hg
    exact congrArg ((ArithmeticFunction.moebius g : ℂ) * ·)
      (average_shift_polynomial I c (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hg)) t)
  have hOne : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, hq.ne'⟩
  calc
    _ = residualPolynomial I c t - residualPolynomial (I.filter (fun k => ¬k.Coprime q)) c t :=
      eq_sub_of_add_eq hSplit
    _ = residualPolynomial I c t + ∑ g ∈ q.divisors.erase 1, (ArithmeticFunction.moebius g : ℂ) *
        residualPolynomial (I.filter (fun k => g ∣ k)) c t := by rw [hNon, sub_neg_eq_add]
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ hOne]
      simp [add_comm]

/-- A single envelope for all unit projections with denominators at most `H`. -/
noncomputable def unitDivisorEnergyEnvelope (n H : ℕ) (B : ℝ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  B * ∑ g ∈ Icc 1 H,
    ‖residualPolynomial ((range (n + 1)).filter (fun k => g ∣ k)) c t‖ ^ 2

theorem unitDivisorEnergyEnvelope_eq_sum (n H : ℕ) (B : ℝ) (c : ℕ → ℂ) (t : ℝ) :
    unitDivisorEnergyEnvelope n H B c t =
      B * ∑ g ∈ Icc 1 H, ‖residualPolynomial ((range (n + 1)).filter (fun k => g ∣ k)) c t‖ ^ 2 := by
  rfl

/-- The estimate is pointwise and allows an arbitrary choice of denominator
at each frequency. Only the uniform divisor-count bound enters the envelope. -/
theorem coprime_polynomial_norm_sq_le_unitDivisorEnergyEnvelope
    (n H : ℕ) {q : ℕ} (hq : 0 < q) (hqH : q ≤ H) {B : ℝ}
    (hB : (q.divisors.card : ℝ) ≤ B) (c : ℕ → ℂ) (t : ℝ) :
    ‖residualPolynomial ((range (n + 1)).filter (fun k => k.Coprime q)) c t‖ ^ 2 ≤
      unitDivisorEnergyEnvelope n H B c t := by
  let F (g : ℕ) := residualPolynomial ((range (n + 1)).filter (fun k => g ∣ k)) c t
  have hSub : q.divisors ⊆ Icc 1 H := by
    intro g hg
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hg, (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hg)).trans hqH⟩
  have hTri : ‖∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℂ) * F g‖ ≤
      ∑ g ∈ q.divisors, ‖F g‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro g _
    have hMu : ‖(ArithmeticFunction.moebius g : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := g))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hMu
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq q.divisors (fun _ => (1 : ℝ)) (fun g => ‖F g‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  rw [coprime_polynomial_eq_divisor_sum _ c hq t]
  change ‖∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℂ) * F g‖ ^ 2 ≤
    B * ∑ g ∈ Icc 1 H, ‖F g‖ ^ 2
  exact ((pow_le_pow_left₀ (norm_nonneg _) hTri 2).trans hCS).trans
    (mul_le_mul hB (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans hB))

/-- Parseval sums the envelope by coefficient. A positive frequency (k)
occurs at most `k.divisors.card` times, and the frequency zero is assumed to vanish. -/
theorem integral_unitDivisorEnergyEnvelope_le (n H : ℕ) {B D : ℝ}
    (hB : 0 ≤ B) (hD : ∀ k ∈ Icc 1 n, (k.divisors.card : ℝ) ≤ D)
    (c : ℕ → ℂ) (hc : c 0 = 0) :
    (∫ t in (0 : ℝ)..1, unitDivisorEnergyEnvelope n H B c t) ≤
      B * D * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2 := by
  let I := range (n + 1)
  have hInt (g : ℕ) : IntervalIntegrable
      (fun t => ‖residualPolynomial (I.filter (fun k => g ∣ k)) c t‖ ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    simp_rw [residualPolynomial_eq_sum]
    fun_prop
  have hBudget :
      (∑ g ∈ Icc 1 H, ∑ k ∈ I.filter (fun k => g ∣ k), ‖c k‖ ^ 2) ≤
        D * ∑ k ∈ I, ‖c k‖ ^ 2 := by
    calc
      _ = ∑ k ∈ I, ∑ g ∈ (Icc 1 H).filter (fun g => g ∣ k), ‖c k‖ ^ 2 := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ k ∈ I, D * ‖c k‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hk₀ : k = 0
        · subst k
          simp [hc]
        · have hkd : (Icc 1 H).filter (fun g => g ∣ k) ⊆ k.divisors :=
            fun _ hg => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hg).2, hk₀⟩
          have hkI : k ∈ Icc 1 n :=
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk₀, Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hkd)).trans
            (hD k hkI)) (sq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  unfold unitDivisorEnergyEnvelope
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun g _ => hInt g),
    mul_assoc]
  simp_rw [residualPolynomial_eq_sum, finite_polynomial_parseval]
  exact mul_le_mul_of_nonneg_left hBudget hB

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.coprime_polynomial_norm_sq_le_unitDivisorEnergyEnvelope
#print axioms Goldbach.PrivateResearch.integral_unitDivisorEnergyEnvelope_le
