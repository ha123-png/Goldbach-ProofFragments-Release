import RelativeRowMoment

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch.RelativeRowMoment

private theorem equallySpacedRowMean_periodic {m : ℕ} (hm : 0 < m) {V : ℝ → ℝ}
    (hV : Function.Periodic V 1) :
    Function.Periodic (rowMean m (fun i => (i : ℝ) / m) V) (1 / (m : ℝ)) := by
  intro t
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let g (i : ℕ) := V (t + (i : ℝ) / ((r + 1 : ℕ) : ℝ))
  have hstep (i : ℕ) :
      V (t + 1 / ((r + 1 : ℕ) : ℝ) + (i : ℝ) / ((r + 1 : ℕ) : ℝ)) = g (i + 1) := by
    unfold g
    congr 1
    push_cast
    ring
  have hlast : g (r + 1) = g 0 := by
    unfold g
    rw [Nat.cast_zero, zero_div, add_zero, div_self (by positivity)]
    exact hV t
  unfold rowMean finiteMean
  simp_rw [hstep]
  congr 1
  change (∑ i ∈ range (r + 1), g (i + 1)) = ∑ i ∈ range (r + 1), g i
  rw [sum_range_succ (fun i => g (i + 1)), sum_range_succ' g, hlast]

private theorem equallySpacedRowMean_measurable (m : ℕ) {V : ℝ → ℝ} (hV : Measurable V) :
    Measurable (rowMean m (fun i => (i : ℝ) / m) V) :=
  (measurable_sum _ fun _i _ => hV.comp (measurable_id.add measurable_const)).div_const _

/-- One coherent interval provides a lower bound for the relative moment over
the entire period. The denominator bound is on the same rows as the interval. -/
theorem integral_relativeRowMoment_ge_of_local_height {m : ℕ} (hm : 0 < m)
    {V : ℝ → ℝ} {C A R a w : ℝ}
    (hV : Measurable V) (hPer : Function.Periodic V 1)
    (h₀ : ∀ t, 0 ≤ V t) (hC : ∀ t, V t ≤ C)
    (hA₀ : 0 < A) (hR₀ : 0 < R) (hw₀ : 0 ≤ w) (hw : w ≤ 1 / (m : ℝ))
    (hA : ∀ t ∈ Set.Icc a (a + w), A ≤ V t)
    (hR : ∀ t ∈ Set.Icc a (a + w), rowMean m (fun i => (i : ℝ) / m) V t ≤ R) :
    w * A^2 / R ≤
      ∫ t in (0 : ℝ)..1, rowRelativeMoment m (fun i => (i : ℝ) / m) V t := by
  let s (i : ℕ) : ℝ := (i : ℝ) / m
  let D := rowMean m s V
  let N := rowMean m s (fun t => V t ^ 2)
  let B := rowRelativeMoment m s V
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hD₀ (t : ℝ) : 0 ≤ D t :=
    div_nonneg (sum_nonneg fun _ _ => h₀ _) hmR.le
  have hN₀ (t : ℝ) : 0 ≤ N t :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hmR.le
  have hB₀ (t : ℝ) : 0 ≤ B t := div_nonneg (hN₀ t) (hD₀ t)
  have hBound (t : ℝ) : B t ≤ C := by
    change N t / D t ≤ C
    by_cases hz : D t = 0
    · rw [hz, div_zero]
      exact (h₀ t).trans (hC t)
    · apply (div_le_iff₀ ((hD₀ t).lt_of_ne (Ne.symm hz))).mpr
      unfold N D rowMean finiteMean
      rw [← mul_div_assoc, mul_sum]
      apply div_le_div_of_nonneg_right _ hmR.le
      exact sum_le_sum fun i _ => by
        change V (t + s i) ^ 2 ≤ C * V (t + s i)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hC (t + s i)) (h₀ (t + s i))
  have hBm : Measurable B :=
    (equallySpacedRowMean_measurable m (hV.pow_const (2 : ℕ))).div
      (equallySpacedRowMean_measurable m hV)
  have hInt (x y : ℝ) : IntervalIntegrable B volume x y := by
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Ι x y)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono Set.uIoc_subset_uIcc).trans_lt measure_Icc_lt_top⟩
    exact (integrable_const C).mono' hBm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (Real.norm_of_nonneg (hB₀ t)).symm ▸ hBound t)
  have hVp : Function.Periodic (fun t => V t ^ 2) 1 := fun t =>
    congrArg (fun v : ℝ => v ^ 2) (hPer t)
  have hBP : Function.Periodic B (1 / (m : ℝ)) :=
    (equallySpacedRowMean_periodic hm hVp).div (equallySpacedRowMean_periodic hm hPer)
  have hZero : (0 : ℕ) ∈ range m := mem_range.mpr hm
  have hOneTerm {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) (t : ℝ) :
      F t / (m : ℝ) ≤ rowMean m s F t := by
    unfold rowMean finiteMean
    apply div_le_div_of_nonneg_right _ hmR.le
    simpa only [s, Nat.cast_zero, zero_div, add_zero] using
      (single_le_sum (f := fun i => F (t + s i)) (fun i _ => hF _) hZero)
  have hLocal (t : ℝ) (ht : t ∈ Set.Icc a (a + w)) : A^2 / ((m : ℝ) * R) ≤ B t := by
    have hd : 0 < D t :=
      (div_pos (hA₀.trans_le (hA t ht)) hmR).trans_le (hOneTerm h₀ t)
    have hn : A^2 / (m : ℝ) ≤ N t :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hA₀.le (hA t ht) 2) hmR.le).trans
        (hOneTerm (fun x => sq_nonneg (V x)) t)
    rw [← div_div]
    exact div_le_div₀ (hN₀ t) hn hd (hR t ht)
  have hAint : (A^2 / ((m : ℝ) * R)) * w ≤ ∫ t in a..a+w, B t := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right hw₀)
      (intervalIntegrable_const (c := A^2 / ((m : ℝ) * R))) (hInt a (a + w)) hLocal
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm] using h
  have hMono : (∫ t in a..a+w, B t) ≤ ∫ t in a..a+1/(m:ℝ), B t :=
    intervalIntegral.integral_mono_interval le_rfl (le_add_of_nonneg_right hw₀)
      (add_le_add_right hw a) (Filter.Eventually.of_forall hB₀) (hInt ..)
  have hPeriods : (∫ t in (0 : ℝ)..1, B t) =
      (m : ℝ) * ∫ t in a..a+1/(m:ℝ), B t := by
    have h := hBP.intervalIntegral_add_zsmul_eq (m : ℤ) 0 hInt
    have ht : (0 : ℝ) + (m : ℤ) • (1 / (m : ℝ)) = 1 := by
      rw [zero_add, zsmul_eq_mul, Int.cast_natCast]
      exact mul_div_cancel₀ 1 hmR.ne'
    rw [ht, zsmul_eq_mul, Int.cast_natCast] at h
    change _ = _ at h ⊢
    rw [h, ← hBP.intervalIntegral_add_eq 0 a, zero_add]
  change _ ≤ ∫ t in (0 : ℝ)..1, B t
  rw [hPeriods]
  calc
    _ = (m : ℝ) * (A^2 / ((m : ℝ) * R) * w) := by
      field_simp [hmR.ne', hR₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hAint.trans hMono) hmR.le

end Goldbach.PrivateResearch.RelativeRowMoment

#print axioms Goldbach.PrivateResearch.RelativeRowMoment.integral_relativeRowMoment_ge_of_local_height
