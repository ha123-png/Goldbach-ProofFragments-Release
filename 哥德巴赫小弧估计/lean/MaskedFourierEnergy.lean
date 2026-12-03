module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The positive-frequency phase `exp(2πikt)`. -/
noncomputable def integerFourierPhase (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)

/-- The Fourier coefficient of the indicator of a measurable subset of a period. -/
noncomputable def maskFourierCoeff (D : Set ℝ) (h : ℤ) : ℂ :=
  ∫ t in D, integerFourierPhase (-h) t

theorem maskFourierCoeff_zero (D : Set ℝ) :
    maskFourierCoeff D 0 = (volume.real D : ℂ) := by
  simp [maskFourierCoeff, integerFourierPhase, Complex.real_smul]

private theorem phase_mul_conj_phase (i j : ℤ) (t : ℝ) :
    integerFourierPhase i t * conj (integerFourierPhase j t) =
      integerFourierPhase (i - j) t := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Diagonal and signed off-diagonal parts of the masked energy.
The indexing map may also be used with a finite set of natural frequencies. -/
theorem masked_fourier_energy_eq {ι : Type*} [DecidableEq ι]
    (D : Set ℝ) (hD01 : D ⊆ Set.Icc (0 : ℝ) 1)
    (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) :
    (∫ t in D, ‖∑ k ∈ S, c k * integerFourierPhase (m k) t‖^2) =
      volume.real D * (∑ k ∈ S, ‖c k‖^2) +
        ∑ k ∈ S, ∑ l ∈ S.erase k,
          (c k * conj (c l) * maskFourierCoeff D (m l - m k)).re := by
  let a (k l : ι) (t : ℝ) :=
    c k * conj (c l) * integerFourierPhase (m k - m l) t
  have hInt (k l : ι) : Integrable (a k l) (volume.restrict D) :=
    ((show Continuous (a k l) by
      unfold a integerFourierPhase
      fun_prop).continuousOn.integrableOn_Icc).mono_set hD01
  have hPoint (t : ℝ) :
      ((‖∑ k ∈ S, c k * integerFourierPhase (m k) t‖^2 : ℝ) : ℂ) =
        ∑ k ∈ S, ∑ l ∈ S, a k l t := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul, mul_mul_mul_comm, phase_mul_conj_phase]
  have hFull :
      ((∫ t in D, ‖∑ k ∈ S, c k * integerFourierPhase (m k) t‖^2 : ℝ) : ℂ) =
        ∑ k ∈ S, ∑ l ∈ S, c k * conj (c l) * maskFourierCoeff D (m l - m k) := calc
    _ = ∫ t in D, ((‖∑ k ∈ S, c k * integerFourierPhase (m k) t‖^2 : ℝ) : ℂ) :=
      integral_complex_ofReal.symm
    _ = ∫ t in D, ∑ k ∈ S, ∑ l ∈ S, a k l t :=
      integral_congr_ae (ae_of_all _ hPoint)
    _ = _ := by
      rw [integral_finsetSum S (fun k _ => integrable_finsetSum S (fun l _ => hInt k l))]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum S (fun l _ => hInt k l)]
      apply Finset.sum_congr rfl
      intro l _
      simp only [a, maskFourierCoeff, neg_sub, integral_const_mul]
  have hReal := congrArg Complex.re hFull
  simp only [Complex.ofReal_re, Complex.re_sum] at hReal
  rw [hReal, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hDiag :
      (c k * conj (c k) * maskFourierCoeff D (m k - m k)).re =
        volume.real D * ‖c k‖^2 := by
    rw [sub_self, maskFourierCoeff_zero, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rw [← Finset.sum_erase_add S _ hk, hDiag, add_comm]

/-- The same signed identity in the interval-indicator convention. -/
theorem masked_fourier_energy_interval_eq {ι : Type*} [DecidableEq ι]
    (D : Set ℝ) (hD : MeasurableSet D) (hD01 : D ⊆ Set.Icc (0 : ℝ) 1)
    (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) :
    (∫ t in (0 : ℝ)..1, D.indicator (fun t =>
      ‖∑ k ∈ S, c k * integerFourierPhase (m k) t‖^2) t) =
      volume.real D * (∑ k ∈ S, ‖c k‖^2) +
        ∑ k ∈ S, ∑ l ∈ S.erase k,
          (c k * conj (c l) * maskFourierCoeff D (m l - m k)).re := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_indicator hD, Measure.restrict_restrict hD, Set.inter_eq_left.mpr hD01]
  exact masked_fourier_energy_eq D hD01 S m c

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.masked_fourier_energy_interval_eq
