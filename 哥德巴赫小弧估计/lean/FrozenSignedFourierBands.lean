import FrozenUnconditionalArcBudget
import FrozenPrimeCrossResidueFourier

open Filter Finset MeasureTheory
namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

/-- Exactly the positive differences visible at the shallow projection but
discarded by the full-depth projection. -/
def intermediatePrimeDifferences (n j k : ℕ) : Finset ℤ :=
  frozenPrimeCrossFrequencies n k \ frozenPrimeCrossFrequencies n j

theorem mem_intermediatePrimeDifferences {n j k : ℕ} {h : ℤ} :
    h ∈ intermediatePrimeDifferences n j k ↔
    1 ≤ h ∧ h ≤ n ∧ 2^(j+1) ∣ h.toNat ∧ ¬ 2^(k+1) ∣ h.toNat := by
  simp only [intermediatePrimeDifferences, frozenPrimeCrossFrequencies,
    Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem integral_trace_difference_fourier {H : Set ℝ} (hH : H ⊆ Set.Icc 0 1)
    (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (∫ t in H, frozenPrimeTrace n j t - frozenPrimeTrace n k t) =
      2 * ∑ h ∈ intermediatePrimeDifferences n j k,
        frozenPrimeDifferenceWeight n h * (maskFourierCoeff H h).re := by
  have hSub : frozenPrimeCrossFrequencies n j ⊆ frozenPrimeCrossFrequencies n k := by
    intro h hh
    obtain ⟨hI,hj⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hI,fun hk => hj ((pow_dvd_pow 2 (Nat.add_le_add_right hjk 1)).trans hk)⟩
  have hFun (t : ℝ) : frozenPrimeTrace n j t - frozenPrimeTrace n k t =
      frozenPrimeCrossResidue n k t - frozenPrimeCrossResidue n j t := by
    linarith only [frozenPrimeEnergy_eq_crossResidue_add_trace n j t,
      frozenPrimeEnergy_eq_crossResidue_add_trace n k t]
  have hi (a : ℕ) : IntegrableOn (frozenPrimeCrossResidue n a) H := by
    have hc : Continuous (frozenPrimeCrossResidue n a) := by
      unfold frozenPrimeCrossResidue
      apply continuous_finsetSum
      intro p _
      apply continuous_finsetSum
      intro q _
      split <;> fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set hH
  simp_rw [hFun]
  rw [integral_sub (hi k) (hi j), integral_frozenPrimeCrossResidue_eq_fourier hH,
    integral_frozenPrimeCrossResidue_eq_fourier hH]
  let f (h : ℤ) := frozenPrimeDifferenceWeight n h * (maskFourierCoeff H h).re
  have h := Finset.sum_sdiff (f := f) hSub
  change 2*(∑ h ∈ frozenPrimeCrossFrequencies n k, f h) -
    2*(∑ h ∈ frozenPrimeCrossFrequencies n j, f h) =
    2*(∑ h ∈ frozenPrimeCrossFrequencies n k \ frozenPrimeCrossFrequencies n j, f h)
  linarith only [h]

/-- The original frozen energy is bounded by two finite sums over disjoint
frequency classes. Each sum uses the Fourier coefficients of its own mask. -/
theorem eventually_unconditional_frozen_signed_fourier {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let k := length n
      let D := Set.Ioc (0:ℝ) 1 ∩ primeRowMask n
      let G := dyadicOrbitAvoid j (smallOrbitBase n)
      let E := (D ∩ G) ∩ earlyPacketSet j
      let T := Set.Ioc (0:ℝ) 1 ∩ (G ∩ latePacketSet k j)
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
        2*(∑ h ∈ frozenPrimeCrossFrequencies n j, frozenPrimeDifferenceWeight n h * (maskFourierCoeff E h).re) +
        2*(∑ h ∈ intermediatePrimeDifferences n j k, frozenPrimeDifferenceWeight n h * (maskFourierCoeff T h).re) +
        ε*n := by
  filter_upwards [eventually_unconditional_frozen_two_signed_bands hε,
    eventually_shallowPacketDepth_le] with n hBound hjk
  let j := shallowPacketDepth n
  let k := length n
  let D := Set.Ioc (0:ℝ) 1 ∩ primeRowMask n
  let G := dyadicOrbitAvoid j (smallOrbitBase n)
  let E := (D ∩ G) ∩ earlyPacketSet j
  let T := Set.Ioc (0:ℝ) 1 ∩ (G ∩ latePacketSet k j)
  have hE : E ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1.1
  have hT : T ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1
  have hm := (dyadicOrbitAvoid_measurable j (smallOrbitBase_measurable n)).inter (latePacketSet_measurable k j)
  change (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ (∫ t in E, frozenPrimeCrossResidue n j t) +
    (∫ t in (0:ℝ)..1, (G ∩ latePacketSet k j).indicator
      (fun x => frozenPrimeTrace n j x-frozenPrimeTrace n k x) t) + ε*n at hBound
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hm,
    integral_frozenPrimeCrossResidue_eq_fourier hE,
    integral_trace_difference_fourier hT n hjk] at hBound
  exact hBound

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integral_trace_difference_fourier
#print axioms Goldbach.PrivateResearch.eventually_unconditional_frozen_signed_fourier
