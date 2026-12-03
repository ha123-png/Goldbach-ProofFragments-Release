import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch.RelativeRowMoment

noncomputable def finiteMean (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range m, f i) / (m : ℝ)

private theorem finiteMean_nonneg {m : ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finiteMean m f :=
  div_nonneg (sum_nonneg (fun i _ => hf i)) (Nat.cast_nonneg m)

private theorem finiteMean_le_const {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ i, f i ≤ C) : finiteMean m f ≤ C := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply (div_le_iff₀ hmR).2
  calc
    (∑ i ∈ range m, f i) ≤ ∑ _i ∈ range m, C := sum_le_sum (fun i _ => hf i)
    _ = C * (m : ℝ) := by simp [mul_comm]

private theorem squareMean_le {m : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hfC : ∀ i, f i ≤ C) :
    finiteMean m (fun i => f i ^ 2) ≤ C * finiteMean m f := by
  unfold finiteMean
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  exact sum_le_sum (fun i _ => by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hfC i) (hf₀ i))

/-- The relative second moment of nonnegative row entries. Real division sets it to zero on a zero row. -/
noncomputable def finiteRelativeMoment (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  finiteMean m (fun i => f i ^ 2) / finiteMean m f

private theorem finiteRelativeMoment_nonneg {m : ℕ} {f : ℕ → ℝ} (hf₀ : ∀ i, 0 ≤ f i) :
    0 ≤ finiteRelativeMoment m f :=
  div_nonneg (finiteMean_nonneg (fun i => sq_nonneg (f i))) (finiteMean_nonneg hf₀)

private theorem finiteRelativeMoment_le {m : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hfC : ∀ i, f i ≤ C) : finiteRelativeMoment m f ≤ C := by
  unfold finiteRelativeMoment
  by_cases hzero : finiteMean m f = 0
  · rw [hzero, div_zero]
    exact (hf₀ 0).trans (hfC 0)
  · exact (div_le_iff₀ (lt_of_le_of_ne (finiteMean_nonneg hf₀) (Ne.symm hzero))).2
      (squareMean_le hf₀ hfC)

private theorem mean_mul_relativeMoment {m : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hfC : ∀ i, f i ≤ C) :
    finiteMean m f * finiteRelativeMoment m f = finiteMean m (fun i => f i ^ 2) := by
  unfold finiteRelativeMoment
  by_cases hzero : finiteMean m f = 0
  · have hsq₀ : finiteMean m (fun i => f i ^ 2) = 0 :=
      le_antisymm (by simpa only [hzero, mul_zero] using squareMean_le (m := m) hf₀ hfC)
        (finiteMean_nonneg (fun i => sq_nonneg (f i)))
    simp only [hzero, hsq₀, zero_mul]
  · field_simp

/-- The captured mean on one finite row is controlled by its selected fraction and its relative moment. -/
theorem finite_row_cauchy {m : ℕ} {f : ℕ → ℝ} {C δ : ℝ} (keep : ℕ → Prop)
    [DecidablePred keep] (hf₀ : ∀ i, 0 ≤ f i) (hfC : ∀ i, f i ≤ C) (hδ : 0 ≤ δ)
    (hkeep : finiteMean m (fun i => if keep i then (1 : ℝ) else 0) ≤ δ) :
    finiteMean m (fun i => if keep i then f i else 0) ≤
      Real.sqrt δ * (Real.sqrt (finiteMean m f) * Real.sqrt (finiteRelativeMoment m f)) := by
  let I (i : ℕ) : ℝ := if keep i then 1 else 0
  have hsel (i : ℕ) : I i * f i = if keep i then f i else 0 := by
    by_cases h : keep i <;> simp [I, h]
  have hselSq (i : ℕ) : I i ^ 2 = I i := by
    by_cases h : keep i <;> simp [I, h]
  have hfin := sum_mul_sq_le_sq_mul_sq (range m) I f
  simp only [hsel, hselSq] at hfin
  have hnorm : finiteMean m (fun i => if keep i then f i else 0) ^ 2 ≤
      finiteMean m I * finiteMean m (fun i => f i ^ 2) := by
    unfold finiteMean
    rw [div_pow, div_mul_div_comm, pow_two (m : ℝ)]
    exact div_le_div_of_nonneg_right hfin (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m))
  have hsq : finiteMean m (fun i => if keep i then f i else 0) ^ 2 ≤
      δ * (finiteMean m f * finiteRelativeMoment m f) := by
    rw [mean_mul_relativeMoment hf₀ hfC]
    exact hnorm.trans (mul_le_mul_of_nonneg_right hkeep
      (finiteMean_nonneg (fun i => sq_nonneg (f i))))
  calc
    _ ≤ Real.sqrt (δ * (finiteMean m f * finiteRelativeMoment m f)) :=
      Real.le_sqrt_of_sq_le hsq
    _ = _ := by rw [Real.sqrt_mul hδ, Real.sqrt_mul (finiteMean_nonneg hf₀)]

noncomputable def rowMean (m : ℕ) (shift : ℕ → ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  finiteMean m (fun i => V (t + shift i))

noncomputable def rowRelativeMoment (m : ℕ) (shift : ℕ → ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  finiteRelativeMoment m (fun i => V (t + shift i))

private theorem rowMean_measurable (m : ℕ) (shift : ℕ → ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) : Measurable (rowMean m shift f) := by
  unfold rowMean finiteMean
  exact (Finset.measurable_sum _ (fun i _ => hf.comp
    (measurable_id.add measurable_const))).div_const (m : ℝ)

private theorem integrableOn_unit_of_bounds {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f)
    (h₀ : ∀ t, 0 ≤ f t) (hC : ∀ t, f t ≤ C) :
    IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume := by
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => (Real.norm_of_nonneg (h₀ t)).symm ▸ hC t))

private theorem integral_rowMean {m : ℕ} (hm : 0 < m) (shift : ℕ → ℝ)
    {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f) (hp : Function.Periodic f 1)
    (h₀ : ∀ t, 0 ≤ f t) (hC : ∀ t, f t ≤ C) :
    (∫ t in (0 : ℝ)..1, rowMean m shift f t) = ∫ t in (0 : ℝ)..1, f t := by
  have hInt (i : ℕ) : IntervalIntegrable (fun t => f (t + shift i)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrableOn_unit_of_bounds (hf.comp (measurable_id.add measurable_const))
        (fun t => h₀ (t + shift i)) (fun t => hC (t + shift i)))
  have hShift (i : ℕ) : (∫ t in (0 : ℝ)..1, f (t + shift i)) = ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1 : ℝ) (shift i)] using hp.intervalIntegral_add_eq (shift i) 0
  simp only [rowMean, finiteMean, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hInt i)]
  simp_rw [hShift]
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

/-- Two Cauchy–Schwarz inequalities for a bounded nonnegative spectrum on one period.

With equally spaced shifts i / m, rowMean is the usual dyadic shift mean.
The hypothesis on the periodic indicator expresses a uniform fraction of selected points per row. -/
theorem periodic_relative_row_moment {m : ℕ} (hm : 0 < m) (shift : ℕ → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hSP : Function.Periodic (S.indicator (fun _ : ℝ => (1 : ℝ))) 1)
    {V : ℝ → ℝ} {C δ : ℝ} (hV : Measurable V) (hVP : Function.Periodic V 1)
    (hV₀ : ∀ t, 0 ≤ V t) (hVC : ∀ t, V t ≤ C) (hδ : 0 ≤ δ)
    (hSelect : ∀ t, rowMean m shift (S.indicator (fun _ => (1 : ℝ))) t ≤ δ) :
    (∫ t in (0 : ℝ)..1, S.indicator V t) ≤
      Real.sqrt δ * (Real.sqrt (∫ t in (0 : ℝ)..1, V t) *
        Real.sqrt (∫ t in (0 : ℝ)..1, rowRelativeMoment m shift V t)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let A := rowMean m shift V
  let B := rowRelativeMoment m shift V
  let G := S.indicator V
  let F := rowMean m shift G
  have hC : 0 ≤ C := (hV₀ 0).trans (hVC 0)
  have hA₀ (t : ℝ) : 0 ≤ A t := finiteMean_nonneg (fun i => hV₀ (t + shift i))
  have hAC (t : ℝ) : A t ≤ C := finiteMean_le_const hm (fun i => hVC (t + shift i))
  have hB₀ (t : ℝ) : 0 ≤ B t := finiteRelativeMoment_nonneg (fun i => hV₀ (t + shift i))
  have hBC (t : ℝ) : B t ≤ C :=
    finiteRelativeMoment_le (fun i => hV₀ (t + shift i)) (fun i => hVC (t + shift i))
  have hAm : Measurable A := rowMean_measurable _ _ hV
  have hBm : Measurable B :=
    (rowMean_measurable m shift (hV.pow_const (2 : ℕ))).div hAm
  have hGm : Measurable G := hV.indicator hS
  have hG₀ (t : ℝ) : 0 ≤ G t := by
    by_cases ht : t ∈ S <;> simp [G, ht, hV₀]
  have hGC (t : ℝ) : G t ≤ C := by
    by_cases ht : t ∈ S <;> simp [G, ht, hVC, hC]
  have hGP : Function.Periodic G 1 := by
    have heq (t : ℝ) : G t = (S.indicator (fun _ => (1 : ℝ))) t * V t := by
      by_cases ht : t ∈ S <;> simp [G, ht]
    intro t
    rw [heq, heq, hSP, hVP]
  have hFint : Integrable F μ := integrableOn_unit_of_bounds (rowMean_measurable _ _ hGm)
    (fun t => finiteMean_nonneg (fun i => hG₀ (t + shift i)))
    (fun t => finiteMean_le_const hm (fun i => hGC (t + shift i)))
  let f (t : ℝ) := Real.sqrt (A t)
  let g (t : ℝ) := Real.sqrt (B t)
  have hfm : Measurable f := Real.continuous_sqrt.measurable.comp hAm
  have hgm : Measurable g := Real.continuous_sqrt.measurable.comp hBm
  have hf₀ (t : ℝ) : 0 ≤ f t := Real.sqrt_nonneg _
  have hg₀ (t : ℝ) : 0 ≤ g t := Real.sqrt_nonneg _
  have hfC (t : ℝ) : f t ≤ Real.sqrt C := Real.sqrt_le_sqrt (hAC t)
  have hgC (t : ℝ) : g t ≤ Real.sqrt C := Real.sqrt_le_sqrt (hBC t)
  have hfLp : MemLp f (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hfm.aestronglyMeasurable (Real.sqrt C)
      (Filter.Eventually.of_forall (fun t => (Real.norm_of_nonneg (hf₀ t)).symm ▸ hfC t))
  have hgLp : MemLp g (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hgm.aestronglyMeasurable (Real.sqrt C)
      (Filter.Eventually.of_forall (fun t => (Real.norm_of_nonneg (hg₀ t)).symm ▸ hgC t))
  have hfgInt : Integrable (fun t => f t * g t) μ :=
    integrableOn_unit_of_bounds (hfm.mul hgm) (fun t => mul_nonneg (hf₀ t) (hg₀ t))
      (C := C) (fun t => by
        simpa only [← pow_two, Real.sq_sqrt hC] using
          mul_le_mul (hfC t) (hgC t) (hg₀ t) (Real.sqrt_nonneg C))
  have hPoint (t : ℝ) : F t ≤ Real.sqrt δ * (f t * g t) := by
    have h := finite_row_cauchy (fun i => t + shift i ∈ S)
      (fun i => hV₀ (t + shift i)) (fun i => hVC (t + shift i)) hδ
      (by simpa only [rowMean, Set.indicator_apply] using hSelect t)
    simpa only [F, G, A, B, f, g, rowMean, rowRelativeMoment, Set.indicator_apply] using h
  have hComp : (∫ t, F t ∂μ) ≤ Real.sqrt δ * ∫ t, f t * g t ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hFint (hfgInt.const_mul _) hPoint
  have hHolder : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hPowF (t : ℝ) : f t ^ (2 : ℝ) = A t := by
    rw [Real.rpow_two]
    exact Real.sq_sqrt (hA₀ t)
  have hPowG (t : ℝ) : g t ^ (2 : ℝ) = B t := by
    rw [Real.rpow_two]
    exact Real.sq_sqrt (hB₀ t)
  have hCS : (∫ t, f t * g t ∂μ) ≤
      Real.sqrt (∫ t, A t ∂μ) * Real.sqrt (∫ t, B t ∂μ) := by
    simpa only [hPowF, hPowG, ← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hHolder
        (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall hg₀) hfLp hgLp
  have hAvgF : (∫ t, F t ∂μ) = ∫ t, G t ∂μ := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      integral_rowMean hm shift hGm hGP hG₀ hGC
  have hAvgA : (∫ t, A t ∂μ) = ∫ t, V t ∂μ := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      integral_rowMean hm shift hV hVP hV₀ hVC
  rw [hAvgF] at hComp
  rw [hAvgA] at hCS
  simpa only [intervalIntegral.integral_of_le zero_le_one, μ, G, B] using
    hComp.trans (mul_le_mul_of_nonneg_left hCS (Real.sqrt_nonneg δ))

end Goldbach.PrivateResearch.RelativeRowMoment

#print axioms Goldbach.PrivateResearch.RelativeRowMoment.periodic_relative_row_moment

