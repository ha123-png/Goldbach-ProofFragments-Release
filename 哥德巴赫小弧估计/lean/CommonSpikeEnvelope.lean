module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open MeasureTheory

namespace Goldbach.PrivateResearch

/-- The open exceptional set from a continuous nonnegative square envelope. -/
theorem common_spike_exception (E : ℝ → ℝ) (y : ℝ)
    (hContin : Continuous E) (hNonneg : ∀ t, 0 ≤ E t) :
    let B : Set ℝ := {t | y / 1024 < E t}
    IsOpen B ∧
      y * (∫ t in (0 : ℝ)..1, B.indicator (fun _ => (1 : ℝ)) t) ≤
        1024 * (∫ t in (0 : ℝ)..1, E t) := by
  let B : Set ℝ := {t | y / 1024 < E t}
  have hOpen : IsOpen B := isOpen_lt continuous_const hContin
  have hIndicator : IntervalIntegrable (B.indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    ⟨intervalIntegrable_const.1.indicator hOpen.measurableSet,
      intervalIntegrable_const.2.indicator hOpen.measurableSet⟩
  refine ⟨hOpen, ?_⟩
  have hIntegral := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hIndicator.const_mul y)
    ((hContin.intervalIntegrable (μ := volume) (0 : ℝ) 1).const_mul 1024)
    (fun t _ => by
      by_cases ht : t ∈ B
      · rw [Set.indicator_of_mem ht, mul_one]
        have hThreshold : y / 1024 < E t := ht
        linarith
      · rw [Set.indicator_of_notMem ht, mul_zero]
        exact mul_nonneg (by norm_num) (hNonneg t))
  simpa only [intervalIntegral.integral_const_mul] using hIntegral

/-- Outside the envelope's exceptional set, a residual peak forces a peak
of the approximating complex value. -/
theorem spike_of_close_outside_envelope {A P Z : ℂ} {D E y : ℝ}
    (hClose : ‖A - P‖ ≤ D + Real.sqrt E)
    (hSlack : 32 * (D + ‖Z‖) ≤ Real.sqrt y)
    (hE : E ≤ y / 1024) (hPeak : y / 64 < ‖A - Z‖^2) :
    y / 256 < ‖P‖^2 := by
  by_cases hy : 0 ≤ y
  · by_contra! hP
    have hSqrtE : Real.sqrt E ≤ Real.sqrt y / 32 := by
      have h := Real.sqrt_le_sqrt hE
      have h32 : Real.sqrt 1024 = (32 : ℝ) :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
      rwa [Real.sqrt_div hy, h32] at h
    have hNormP : ‖P‖ ≤ Real.sqrt y / 16 := by
      have h := Real.le_sqrt_of_sq_le hP
      have h16 : Real.sqrt 256 = (16 : ℝ) :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
      rwa [Real.sqrt_div hy, h16] at h
    have hTriangle : ‖A - Z‖ ≤ ‖A - P‖ + ‖P‖ + ‖Z‖ := calc
      _ ≤ ‖A‖ + ‖Z‖ := norm_sub_le _ _
      _ ≤ (‖A - P‖ + ‖P‖) + ‖Z‖ :=
        add_le_add (by simpa using norm_add_le (A - P) P) le_rfl
    have hBound : ‖A - Z‖ ≤ Real.sqrt y / 8 := by
      linarith only [hClose, hSlack, hSqrtE, hNormP, hTriangle]
    have hSquare := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    rw [div_pow, Real.sq_sqrt hy] at hSquare
    norm_num at hSquare
    exact (not_lt_of_ge hSquare) hPeak
  · exact (by linarith : y / 256 < 0).trans_le (sq_nonneg _)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.common_spike_exception
#print axioms Goldbach.PrivateResearch.spike_of_close_outside_envelope
