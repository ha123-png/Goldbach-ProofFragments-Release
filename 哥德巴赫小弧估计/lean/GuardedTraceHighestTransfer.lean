import DyadicOrbitIntegral
import DyadicPrefixTailSplit

open Filter Finset MeasureTheory
open scoped Interval Topology

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

private theorem integral_shiftMean_high_le {m : ℕ} (hm : 0 < m) {E : Set ℝ}
    (hE : MeasurableSet E)
    (hStep : Function.Periodic (fun t : ℝ => t ∈ E) (1 / (m : ℝ)))
    {V : ℝ → ℝ} (hV : Continuous V) (hPeriod : Function.Periodic V 1) (X : ℝ) :
    (∫ t in (0 : ℝ)..1, (E ∩ {u | 2 * X ^ 2 < shiftMean m V u}).indicator (shiftMean m V) t) ≤
      2 * ∫ t in (0 : ℝ)..1, (E ∩ {u | X ^ 2 < V u}).indicator V t := by
  let W (t : ℝ) : ℝ := max (V t - X ^ 2) 0
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hW : Continuous W := (hV.sub continuous_const).max continuous_const
  have hWPer : Function.Periodic W 1 := fun t => by dsimp [W]; rw [hPeriod t]
  have hMean : Continuous (shiftMean m V) := by unfold shiftMean; fun_prop
  have hWMean : Continuous (shiftMean m W) := by unfold shiftMean; fun_prop
  have hPos (t : ℝ) : 0 ≤ shiftMean m W t :=
    div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) hmR.le
  have hMeanBound (t : ℝ) : shiftMean m V t ≤ shiftMean m W t + X ^ 2 := by
    calc
      _ ≤ (∑ a ∈ range m, (W (t + (a : ℝ) / m) + X ^ 2)) / (m : ℝ) := by
        unfold shiftMean
        apply div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) hmR.le
        have h := le_max_left (V (t + (a : ℝ) / m) - X ^ 2) 0
        change V (t + (a : ℝ) / m) ≤ max (V (t + (a : ℝ) / m) - X ^ 2) 0 + X ^ 2
        linarith only [h]
      _ = _ := by
        rw [sum_add_distrib, add_div, sum_const, card_range, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hmR.ne'] <;> rfl
  have hInt {f : ℝ → ℝ} (hf : Continuous f) {A : Set ℝ} (hA : MeasurableSet A) :
      IntervalIntegrable (A.indicator f) volume 0 1 := by
    have h := hf.intervalIntegrable (μ := volume) 0 1
    exact ⟨h.1.indicator hA, h.2.indicator hA⟩
  have hHigh : MeasurableSet {u | 2 * X ^ 2 < shiftMean m V u} :=
    measurableSet_lt measurable_const hMean.measurable
  have hPeak : MeasurableSet {u | X ^ 2 < V u} := measurableSet_lt measurable_const hV.measurable
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 2 * E.indicator (shiftMean m W) t := by
      apply intervalIntegral.integral_mono_on zero_le_one (hInt hMean (hE.inter hHigh))
        ((hInt hWMean hE).const_mul 2)
      intro t _
      by_cases ht : t ∈ E
      · rw [Set.indicator_of_mem ht]
        by_cases h : 2 * X ^ 2 < shiftMean m V t
        · rw [Set.indicator_of_mem (show t ∈ E ∩ {u | 2 * X ^ 2 < shiftMean m V u} from ⟨ht, h⟩)]
          linarith only [hMeanBound t, h]
        · have hOutside : t ∉ E ∩ {u | 2 * X ^ 2 < shiftMean m V u} := fun hu => h hu.2
          rw [Set.indicator_of_notMem hOutside]
          exact mul_nonneg (by norm_num) (hPos t)
      · have hOutside : t ∉ E ∩ {u | 2 * X ^ 2 < shiftMean m V u} := fun hu => ht hu.1
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hOutside, mul_zero]
    _ = 2 * ∫ t in (0 : ℝ)..1, E.indicator W t := by
      rw [intervalIntegral.integral_const_mul, ← integral_indicator_shiftMean hm hE hStep hW hWPer]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
        (hInt hW hE) (hInt hV (hE.inter hPeak)) ?_) (by norm_num)
      intro t _
      by_cases ht : t ∈ E
      · rw [Set.indicator_of_mem ht]
        by_cases h : X ^ 2 < V t
        · rw [Set.indicator_of_mem (show t ∈ E ∩ {u | X ^ 2 < V u} from ⟨ht, h⟩)]
          exact max_le (sub_le_self _ (sq_nonneg X)) ((sq_nonneg X).trans h.le)
        · have hOutside : t ∉ E ∩ {u | X ^ 2 < V u} := fun hu => h hu.2
          rw [Set.indicator_of_notMem hOutside]
          exact max_le (sub_nonpos.mpr (le_of_not_gt h)) le_rfl
      · have hOutside : t ∉ E ∩ {u | X ^ 2 < V u} := fun hu => ht hu.1
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hOutside]

/-- The high part of the shallow trace is paid by the high part of the actual
frozen spectrum on the same periodic set. -/
theorem integral_frozenPrimeTrace_high_le {E : Set ℝ} (hE : MeasurableSet E) (n j : ℕ)
    (hStep : Function.Periodic (fun t : ℝ => t ∈ E) (1 / ((2 ^ (j + 1) : ℕ) : ℝ)))
    (X : ℝ) :
    (∫ t in (0 : ℝ)..1, (E ∩ {u | 2 * X ^ 2 < frozenPrimeTrace n j u}).indicator
      (frozenPrimeTrace n j) t) ≤
      2 * ∫ t in (0 : ℝ)..1, (E ∩ {u | X ^ 2 < ‖frozenPrimeSpectrum n u‖ ^ 2}).indicator
        (fun u => ‖frozenPrimeSpectrum n u‖ ^ 2) t := by
  have hV : Continuous (fun u => ‖frozenPrimeSpectrum n u‖ ^ 2) := by
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  have hPeriod : Function.Periodic (fun u => ‖frozenPrimeSpectrum n u‖ ^ 2) 1 := by
    intro t
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    apply sum_congr rfl
    intro p _
    congr 1
    have hPhase : (((2 * Real.pi * ((p : ℝ) * (t + 1)) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((p : ℝ) * t) : ℝ) : ℂ) * Complex.I) +
          (p : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hPhase, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  exact integral_shiftMean_high_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hE hStep hV hPeriod X

/-- The transfer on the late packet with the guard at the same dyadic depth. -/
theorem integral_guardedLate_frozenPrimeTrace_high_le {B : Set ℝ} (hB : MeasurableSet B)
    (n j : ℕ) (X : ℝ) :
    let E := dyadicOrbitAvoid j B ∩ latePacketSet (length n) j
    (∫ t in (0 : ℝ)..1, (E ∩ {u | 2 * X ^ 2 < frozenPrimeTrace n j u}).indicator
      (frozenPrimeTrace n j) t) ≤
      2 * ∫ t in (0 : ℝ)..1, (E ∩ {u | X ^ 2 < ‖frozenPrimeSpectrum n u‖ ^ 2}).indicator
        (fun u => ‖frozenPrimeSpectrum n u‖ ^ 2) t := by
  dsimp only
  apply integral_frozenPrimeTrace_high_le
    ((dyadicOrbitAvoid_measurable j hB).inter (latePacketSet_measurable (length n) j))
  intro t
  apply propext
  push_cast
  exact (dyadicOrbitAvoid_step j B t).and (latePacketSet_step (length n) j t)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integral_frozenPrimeTrace_high_le
#print axioms Goldbach.PrivateResearch.integral_guardedLate_frozenPrimeTrace_high_le
