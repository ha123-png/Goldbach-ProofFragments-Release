import SharpPolynomialParseval
import SparsePrimeResidual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace Goldbach.PrivateResearch

noncomputable def fourierDerivCoeff (c : ℕ → ℂ) (k : ℕ) : ℂ :=
  c k * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I

theorem hasDerivAt_residualPolynomial (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (residualPolynomial S c) (residualPolynomial S (fourierDerivCoeff c) t) t := by
  change HasDerivAt (fun u => residualPolynomial S c u) _ _
  simp_rw [residualPolynomial_eq_sum]
  apply HasDerivAt.fun_sum
  intro k _
  have hd : HasDerivAt (fun u : ℝ => 2 * Real.pi * ((k : ℝ) * u)) (2 * Real.pi * k) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (k : ℝ)).const_mul (2*Real.pi))
  convert (((hd.ofReal_comp.mul_const Complex.I).cexp).const_mul (c k)) using 1
  unfold fourierDerivCoeff
  ring

theorem continuous_finitePolynomial (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (residualPolynomial S c) := continuous_iff_continuousAt.mpr
      (fun t => (hasDerivAt_residualPolynomial S c t).continuousAt)

noncomputable def polynomialEnergyDerivative (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  2 * inner ℝ (residualPolynomial S c t) (residualPolynomial S (fourierDerivCoeff c) t)

theorem hasDerivAt_polynomial_energy (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (fun u => ‖residualPolynomial S c u‖^2) (polynomialEnergyDerivative S c t) t :=
  (hasDerivAt_residualPolynomial S c t).norm_sq

theorem continuous_polynomialEnergyDerivative (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (polynomialEnergyDerivative S c) :=
  continuous_const.mul ((continuous_finitePolynomial S c).inner (continuous_finitePolynomial S _))

/-- Total variation of the squared modulus of a band-limited polynomial,
in terms of its coefficient energy and its maximum frequency. -/
theorem polynomial_energy_variation_le {R : ℕ} (hR : 0 < R) (S : Finset ℕ) (c : ℕ → ℂ)
    (hS : ∀ k ∈ S, k ≤ R) :
    (∫ t in (0:ℝ)..1, |polynomialEnergyDerivative S c t|) ≤
      4 * Real.pi * R * (∑ k ∈ S, ‖c k‖^2) := by
  let B := 2 * Real.pi * (R : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  let P := residualPolynomial S c
  let Q := residualPolynomial S (fourierDerivCoeff c)
  have hP : Continuous (fun t => ‖P t‖^2) := (continuous_finitePolynomial S c).norm.pow 2
  have hQ : Continuous (fun t => ‖Q t‖^2) := (continuous_finitePolynomial S _).norm.pow 2
  have hpoint (t : ℝ) : |polynomialEnergyDerivative S c t| ≤ B*‖P t‖^2 + ‖Q t‖^2/B := by
    change |2 * inner ℝ (P t) (Q t)| ≤ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (‖P t‖ * ‖Q t‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ _ := by
        apply (mul_le_mul_iff_of_pos_right hB).mp
        rw [add_mul, div_mul_cancel₀ _ hB.ne']
        nlinarith only [sq_nonneg (B*‖P t‖ - ‖Q t‖)]
  have hGram : (∫ t in (0:ℝ)..1, ‖P t‖^2) = ∑ k ∈ S, ‖c k‖^2 := by
    simp_rw [P, residualPolynomial_eq_sum, finite_polynomial_parseval]
  have hDeriv : (∫ t in (0:ℝ)..1, ‖Q t‖^2) ≤ B^2 * ∑ k ∈ S, ‖c k‖^2 := by
    simp_rw [Q, residualPolynomial_eq_sum, finite_polynomial_parseval, Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    have h : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
    rw [fourierDerivCoeff, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h, mul_pow]
    rw [mul_comm (‖c k‖^2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hS k hk)) (by positivity)) _) (sq_nonneg _)
  calc
    _ ≤ ∫ t in (0:ℝ)..1, B*‖P t‖^2 + ‖Q t‖^2/B :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_polynomialEnergyDerivative S c).abs.intervalIntegrable ..)
        (((continuous_const.mul hP).add (hQ.div_const B)).intervalIntegrable ..) (fun t _ => hpoint t)
    _ = B*(∫ t in (0:ℝ)..1, ‖P t‖^2) + (∫ t in (0:ℝ)..1, ‖Q t‖^2)/B := by
      rw [intervalIntegral.integral_add (f := fun t => B * ‖P t‖^2) (g := fun t => ‖Q t‖^2 / B)
        ((continuous_const.mul hP).intervalIntegrable ..)
        ((hQ.div_const B).intervalIntegrable ..), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div]
    _ ≤ B*(∑ k ∈ S, ‖c k‖^2) + (B^2 * (∑ k ∈ S, ‖c k‖^2))/B := by
      rw [hGram]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hDeriv hB.le)
    _ = _ := by field_simp; dsimp [B]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.polynomial_energy_variation_le
