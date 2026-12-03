module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Ring

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Interval

namespace Goldbach.PrivateResearch

/-- Parseval for any finite set of nonnegative integer frequencies. -/
theorem finite_polynomial_parseval (s : Finset ℕ) (F : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1,
      ‖∑ k ∈ s, F k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      ∑ k ∈ s, ‖F k‖ ^ 2 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  let e (k : ℕ) : C(AddCircle (1 : ℝ), ℂ) := fourier (k : ℤ)
  let P : C(AddCircle (1 : ℝ), ℂ) := ∑ k ∈ s, F k • e k
  have hOrthonormal : Orthonormal ℂ (fun k => ContinuousMap.toLp 2 μ ℂ (e k)) := by
    exact (orthonormal_fourier (T := (1 : ℝ))).comp (fun k : ℕ => (k : ℤ)) Int.ofNat_injective
  have hLp : ContinuousMap.toLp 2 μ ℂ P =
      ∑ k ∈ s, F k • ContinuousMap.toLp 2 μ ℂ (e k) := by
    simp only [P, map_sum, map_smul]
  have hInner := hOrthonormal.inner_sum F F s
  rw [← hLp, ContinuousMap.inner_toLp] at hInner
  simp_rw [Complex.mul_conj', Complex.conj_mul'] at hInner
  simp only [← Complex.ofReal_pow, integral_complex_ofReal, ← Complex.ofReal_sum] at hInner
  have hReal : (∫ x, ‖P x‖ ^ 2 ∂μ) = ∑ k ∈ s, ‖F k‖ ^ 2 :=
    Complex.ofReal_injective hInner
  have hμ : (volume : Measure (AddCircle (1 : ℝ))) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [μ]
  calc
    _ = ∫ t in (0 : ℝ)..1, ‖P (t : AddCircle (1 : ℝ))‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [P, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, e]
      congr 2
      apply Finset.sum_congr rfl
      intro k _
      rw [fourier_coe_apply]
      congr 2
      push_cast
      ring
    _ = ∫ x, ‖P x‖ ^ 2 ∂μ := by
      rw [← hμ]
      simpa only [zero_add] using
        (AddCircle.intervalIntegral_preimage (1 : ℝ) 0
          (fun x : AddCircle (1 : ℝ) => ‖P x‖ ^ 2))
    _ = _ := hReal

/-- Sharp Parseval with the endpoint `n` included and phase `exp(2πikt)`. -/
theorem sharp_polynomial_parseval (n : ℕ) (F : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1,
      ‖∑ k ∈ Finset.range (n + 1),
        F k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      ∑ k ∈ Finset.range (n + 1), ‖F k‖ ^ 2 :=
  finite_polynomial_parseval (Finset.range (n + 1)) F

end Goldbach.PrivateResearch
