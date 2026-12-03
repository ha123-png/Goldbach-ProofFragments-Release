import FrozenIntermediateFourierBands
import WideSmallRationalShell

open Filter Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)
open UnconditionalSmallDenominatorTail (frozenWideShell measurable_frozenWideShell
  eventually_frozenWideShell_energy)

/-- On the early signed sum the whole small-rational shell is chargeable.
    The late term keeps the original height cutoffs on the trace. -/
noncomputable def frozenWideShellFourierSum (n : ℕ) : ℝ :=
  let j := shallowPacketDepth n
  let k := length n
  2 * (∑ h ∈ frozenPrimeCrossFrequencies n j,
    frozenPrimeDifferenceWeight n h *
      (maskFourierCoeff (frozenIntermediateEarlyMask n \ frozenWideShell n) h).re) +
  2 * (∑ h ∈ intermediatePrimeDifferences n j k,
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff (frozenIntermediateLateMask n) h).re)

theorem eventually_frozenMask_le_wideShellFourier {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1,
        (FrozenFarey.mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
      frozenWideShellFourierSum n + ε * n := by
  filter_upwards [eventually_frozenMask_le_intermediateFourier (half_pos hε),
    eventually_frozenWideShell_energy (half_pos hε)] with n hF hB
  have hEI := frozenIntermediateEarlyMask_subset_Icc n
  have hBI : frozenWideShell n ⊆ Set.Icc 0 1 := Set.inter_subset_left
  have hTrim := integral_frozenPrimeCrossResidue_le_trim (frozenIntermediateEarlyMask_measurable n)
    (measurable_frozenWideShell n) hEI hBI n (shallowPacketDepth n)
  rw [integral_frozenPrimeCrossResidue_eq_fourier hEI,
    integral_frozenPrimeCrossResidue_eq_fourier (Set.sdiff_subset.trans hEI)] at hTrim
  have hEq (t : ℝ) : frozenCubePrimeLogSeries n t = frozenPrimeSpectrum n t := by
    rw [frozenPrimeSpectrum_eq_frozen, residualPolynomial_eq_sum, frozenCubePrimeLogSeries_eq_sum]
    rfl
  simp_rw [hEq] at hB
  let early (E : Set ℝ) := 2 * ∑ h ∈ frozenPrimeCrossFrequencies n (shallowPacketDepth n),
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff E h).re
  let late := 2 * ∑ h ∈ intermediatePrimeDifferences n (shallowPacketDepth n) (length n),
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff (frozenIntermediateLateMask n) h).re
  let E := frozenIntermediateEarlyMask n
  let B := frozenWideShell n
  let cost := ∫ t in B, ‖frozenPrimeSpectrum n t‖^2
  change early E ≤ early (E \ B) + cost at hTrim
  change cost ≤ (ε / 2) * n at hB
  change _ ≤ early E + late + (ε / 2) * n at hF
  change _ ≤ early (E \ B) + late + ε * n
  linarith only [hF, hTrim, hB]

theorem frozenTargetOfWideShellFourierMargin {δ : ℝ} (hδ : 0 < δ)
    (hRem : ∀ᶠ n : ℕ in atTop, Even n → (∃ m : ℕ, n = 6*m) →
      frozenWideShellFourierSum n ≤ (n : ℝ) / 2304 - δ*n) : FrozenFarey.leasedStatement := by
  apply FrozenFarey.frozenTargetOfMaskEnergy
  filter_upwards [eventually_frozenMask_le_wideShellFourier hδ, hRem] with n hF hR
  intro he hm
  linarith only [hF, hR he hm]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozenMask_le_wideShellFourier
#print axioms Goldbach.PrivateResearch.frozenTargetOfWideShellFourierMargin
