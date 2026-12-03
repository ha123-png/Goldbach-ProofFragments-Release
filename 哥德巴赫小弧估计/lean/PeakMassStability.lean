module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith.Frontend

public section

open MeasureTheory Set

namespace Goldbach.PrivateResearch

/-- A spectral superlevel set in a fixed frequency mask. -/
@[expose] def peakRegion (D : Set ℝ) (F : ℝ → ℂ) (y : ℝ) : Set ℝ :=
  D ∩ {t | y < ‖F t‖ ^ 2}

private theorem masked_intervalIntegrable {D : Set ℝ} (hD : MeasurableSet D)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (D.indicator f) volume 0 1 := by
  have hi := hf.intervalIntegrable (μ := volume) (0 : ℝ) 1
  exact ⟨hi.1.indicator hD, hi.2.indicator hD⟩

/-- A perturbed spectrum retains the original superlevel mass at one quarter
of the height, with a loss controlled by the integrated squared perturbation.
Both superlevel sets must use the same frequency mask. -/
theorem peak_mass_compare (D : Set ℝ) (hD : MeasurableSet D)
    (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    {y : ℝ} (hy : 0 ≤ y) :
    y * (∫ t in (0 : ℝ)..1, (peakRegion D F y).indicator (fun _ => (1 : ℝ)) t) ≤
    y * (∫ t in (0 : ℝ)..1, (peakRegion D G (y / 4)).indicator (fun _ => (1 : ℝ)) t) +
      4 * (∫ t in (0 : ℝ)..1, D.indicator (fun t => ‖F t - G t‖ ^ 2) t) := by
  classical
  let A := peakRegion D F y
  let B := peakRegion D G (y / 4)
  let a := A.indicator (fun _ => (1 : ℝ))
  let b := B.indicator (fun _ => (1 : ℝ))
  let d := D.indicator (fun t => ‖F t - G t‖ ^ 2)
  have hA : MeasurableSet A :=
    hD.inter (isOpen_lt continuous_const (hF.norm.pow 2)).measurableSet
  have hB : MeasurableSet B :=
    hD.inter (isOpen_lt continuous_const (hG.norm.pow 2)).measurableSet
  have ha : IntervalIntegrable a volume 0 1 := masked_intervalIntegrable hA continuous_const
  have hb : IntervalIntegrable b volume 0 1 := masked_intervalIntegrable hB continuous_const
  have hd : IntervalIntegrable d volume 0 1 := masked_intervalIntegrable hD ((hF.sub hG).norm.pow 2)
  have hPoint (t : ℝ) : y * a t ≤ y * b t + 4 * d t := by
    have hbn : 0 ≤ b t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hdn : 0 ≤ d t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases htA : t ∈ A
    · rw [show a t = 1 from Set.indicator_of_mem htA _, mul_one]
      by_cases htB : t ∈ B
      · rw [show b t = 1 from Set.indicator_of_mem htB _, mul_one]
        linarith only [hdn]
      · have htD : t ∈ D := htA.1
        have hFy : y < ‖F t‖ ^ 2 := htA.2
        have hGy : ‖G t‖ ^ 2 ≤ y / 4 := le_of_not_gt fun h => htB ⟨htD, h⟩
        have hTri : ‖F t‖ ≤ ‖F t - G t‖ + ‖G t‖ := by
          simpa only [sub_add_cancel] using (norm_add_le (F t - G t) (G t))
        have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
        rw [show b t = 0 from Set.indicator_of_notMem htB _, mul_zero, zero_add,
          show d t = ‖F t - G t‖ ^ 2 from Set.indicator_of_mem htD _]
        nlinarith only [hFy, hGy, hSq, sq_nonneg (‖F t - G t‖ - ‖G t‖)]
    · rw [show a t = 0 from Set.indicator_of_notMem htA _, mul_zero]
      exact add_nonneg (mul_nonneg hy hbn) (mul_nonneg (by norm_num) hdn)
  have hIntegral := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (ha.const_mul y) ((hb.const_mul y).add (hd.const_mul 4)) (fun t _ => hPoint t)
  rw [intervalIntegral.integral_add (hb.const_mul y) (hd.const_mul 4)] at hIntegral
  simpa only [intervalIntegral.integral_const_mul] using hIntegral

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.peak_mass_compare
