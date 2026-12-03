import DyadicPrimeEnergyProjection

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

/-- A measurable mask invariant under the row step can be imposed before or
after averaging. The integral of the resulting average over a unit period
equals the original masked integral. -/
theorem integral_indicator_shiftMean {m : ℕ} (hm : 0 < m)
    {E : Set ℝ} (hE : MeasurableSet E)
    (hStep : Function.Periodic (fun t : ℝ => t ∈ E) (1 / (m : ℝ)))
    {W : ℝ → ℝ} (hW : Continuous W) (hPeriod : Function.Periodic W 1) :
    (∫ t in (0 : ℝ)..1, E.indicator W t) =
      ∫ t in (0 : ℝ)..1, E.indicator (shiftMean m W) t := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hMem (a : ℕ) (t : ℝ) : t + (a : ℝ) / (m : ℝ) ∈ E ↔ t ∈ E := by
    apply Iff.of_eq
    simpa only [mul_one_div] using (hStep.nat_mul a) t
  have hTranslate (a : ℕ) :
      (fun t => E.indicator W (t + (a : ℝ) / (m : ℝ))) =
        E.indicator (fun t => W (t + (a : ℝ) / (m : ℝ))) := by
    funext t
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ((hMem a t).mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (fun ha => ht ((hMem a t).mp ha)), Set.indicator_of_notMem ht]
  have hMaskedPeriod : Function.Periodic (E.indicator W) 1 := by
    intro t
    have h := congrFun (hTranslate m) t
    rw [div_self hmR] at h
    rw [h]
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hPeriod]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  have hCommute : E.indicator (shiftMean m W) = shiftMean m (E.indicator W) := by
    funext t
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht, shiftMean, shiftMean]
      congr 1
      exact sum_congr rfl (fun a _ => by rw [congrFun (hTranslate a) t, Set.indicator_of_mem ht])
    · rw [Set.indicator_of_notMem ht, shiftMean,
        sum_eq_zero (fun a _ => by rw [congrFun (hTranslate a) t, Set.indicator_of_notMem ht]),
        zero_div]
  have hInt (a : ℕ) :
      IntervalIntegrable (fun t => E.indicator W (t + (a : ℝ) / (m : ℝ))) volume 0 1 := by
    rw [hTranslate]
    have h := (hW.comp (continuous_id.add continuous_const :
      Continuous (fun t : ℝ => t + (a : ℝ) / (m : ℝ)))).intervalIntegrable (μ := volume) 0 1
    exact ⟨h.1.indicator hE, h.2.indicator hE⟩
  have hIntegral (a : ℕ) :
      (∫ t in (0 : ℝ)..1, E.indicator W (t + (a : ℝ) / (m : ℝ))) =
        ∫ t in (0 : ℝ)..1, E.indicator W t := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1 : ℝ) ((a : ℝ) / (m : ℝ))] using
      hMaskedPeriod.intervalIntegral_add_eq ((a : ℝ) / (m : ℝ)) 0
  rw [hCommute]
  simp only [shiftMean, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum (fun a _ => hInt a)]
  simp_rw [hIntegral]
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hmR]

private theorem continuous_frozenEnergy (n : ℕ) :
    Continuous (fun t => ‖frozenPrimeSpectrum n t‖ ^ 2) := by
  simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
  fun_prop

-- The phase computation is the unit-period argument in DyadicPrimeEnergyProjection.
private theorem periodic_frozenEnergy (n : ℕ) :
    Function.Periodic (fun t => ‖frozenPrimeSpectrum n t‖ ^ 2) 1 := by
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

/-- The true frozen energy and its dyadic projection have the same integral over
a full period after restricting both to a mask invariant under the dyadic step. -/
theorem integral_indicator_frozenPrimeTrace {E : Set ℝ} (hE : MeasurableSet E) (n j : ℕ)
    (hStep : Function.Periodic (fun t : ℝ => t ∈ E) (1 / ((2 ^ (j + 1) : ℕ) : ℝ))) :
    (∫ t in (0 : ℝ)..1, E.indicator (fun u => ‖frozenPrimeSpectrum n u‖ ^ 2) t) =
      ∫ t in (0 : ℝ)..1, E.indicator (frozenPrimeTrace n j) t :=
  integral_indicator_shiftMean (pow_pos (by decide : 0 < (2 : ℕ)) _) hE hStep
    (continuous_frozenEnergy n) (periodic_frozenEnergy n)

/-- Any subset of the periodic mask inside the unit interval inherits its
projection budget. The subset itself may cut across the finite rows. -/
theorem integral_frozenPrimeEnergy_le_periodicTrace {D E : Set ℝ} (hE : MeasurableSet E)
    (hD : D ⊆ Set.Ioc (0 : ℝ) 1 ∩ E) (n j : ℕ)
    (hStep : Function.Periodic (fun t : ℝ => t ∈ E) (1 / ((2 ^ (j + 1) : ℕ) : ℝ))) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, E.indicator (frozenPrimeTrace n j) t := by
  calc
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1 ∩ E, ‖frozenPrimeSpectrum n t‖ ^ 2 :=
      setIntegral_mono_set
        ((continuous_frozenEnergy n).continuousOn.integrableOn_Icc.mono_set
          (fun _ ht => Set.Ioc_subset_Icc_self ht.1))
        (Filter.Eventually.of_forall (fun t => sq_nonneg ‖frozenPrimeSpectrum n t‖))
        (Filter.Eventually.of_forall (fun _ ht => hD ht))
    _ = ∫ t in (0 : ℝ)..1, E.indicator (fun u => ‖frozenPrimeSpectrum n u‖ ^ 2) t := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hE]
    _ = _ := integral_indicator_frozenPrimeTrace hE n j hStep

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integral_indicator_frozenPrimeTrace
#print axioms Goldbach.PrivateResearch.integral_frozenPrimeEnergy_le_periodicTrace
