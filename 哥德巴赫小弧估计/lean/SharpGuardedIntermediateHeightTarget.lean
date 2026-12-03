import SharpGuardedFareyCore
import FrozenIntermediateHeightTarget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open GoldbachBeaumontParameters (denominatorCutoff)
open UnconditionalSmallDenominatorTail
  (dirichletPrefixSet eventually_highestFrozenPrimePeaks_in_prefix)

/-- Intermediate heights in the strict half-high, prefix-separated center family. -/
noncomputable def sharpGuardedIntermediateNumerators (n q : ℕ) : Finset ℕ :=
  intermediatePeakNumeratorsWithin n q (sharpGuardedNumerators n q)

private theorem sharpGuardedCenters_sum (n : ℕ) (F : ℕ × ℕ → ℝ) :
    (∑ z ∈ sharpGuardedCenters n, F z) =
      ∑ q ∈ longDenominators n, ∑ a ∈ sharpGuardedNumerators n q, F (q,a) := by
  classical
  unfold sharpGuardedCenters sharpGuardedNumerators
  simp only [sum_filter, selectedCenters_sum]

set_option maxRecDepth 2048 in
theorem eventually_sharpGuardedCore_energy_le_intermediate_selected {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in sharpGuardedCore n, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
        staticPrimitiveSelectedEnergy n (longDenominators n) (sharpGuardedIntermediateNumerators n) +
          ε * (n : ℝ) := by
  classical
  filter_upwards [eventually_sharpGuardedCore_cover, eventually_highestFrozenPrimePeaks_in_prefix,
    eventually_lowPoints_energy_le_intermediate_center_sum hε] with n hCover hTop hCells
  let Z := sharpGuardedCenters n
  let A := sharpGuardedNumerators n
  let F (z : ℕ × ℕ) := if z.2 ∈ sharpGuardedIntermediateNumerators n z.1 then
    staticDirichletWidth n z.1 * ‖frozenCubePrimeLogSeries n ((z.2 : ℝ) / z.1)‖ ^ 2 else 0
  have hZ : Z ⊆ selectedCenters n := by
    unfold Z sharpGuardedCenters
    exact filter_subset _ _
  have hA (z : ℕ × ℕ) (hz : z ∈ Z) : z.2 ∈ A z.1 := by
    rcases z with ⟨q,a⟩
    exact (mem_sharpGuardedCenters.mp hz).2
  have hI : sharpGuardedCore n ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro t ht
    exact ht.1.1.1.1
  have hLow (t : ℝ) (ht : t ∈ sharpGuardedCore n) :
      ‖frozenCubePrimeLogSeries n t‖ ^ 2 ≤ highestPrimeSquareHeight n := by
    have hOut : t ∉ dirichletPrefixSet n (denominatorCutoff n) := ht.1.2
    have hNorm : ‖frozenCubePrimeLogSeries n t‖ ≤ (n : ℝ) / (Real.log n)^100 :=
      le_of_not_gt (fun h => hOut (hTop t (Set.Ioc_subset_Icc_self (hI ht)) h))
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hEnergy := hCells Z hZ A hA (sharpGuardedCore n) (measurable_sharpGuardedCore n)
    hI hLow hCover
  have hSum : (∑ z ∈ Z, F z) =
      staticPrimitiveSelectedEnergy n (longDenominators n) (sharpGuardedIntermediateNumerators n) := by
    rw [sharpGuardedCenters_sum, staticPrimitiveSelectedEnergy]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    simp only [F, ← sum_filter]
    apply sum_congr
    · ext a
      constructor
      · exact fun ha => (mem_filter.mp ha).2
      · exact fun ha => mem_filter.mpr
          ⟨((mem_intermediatePeakNumeratorsWithin n q a (A q)).mp ha).1,ha⟩
    · intro a _
      rfl
  change (∫ t in sharpGuardedCore n, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
    (∑ z ∈ Z, F z) + ε * n at hEnergy
  rw [hSum] at hEnergy
  exact hEnergy

/-- The frozen integral reduces to a signed high-conductor sum over centers
that are strictly half-high, separated from the short prefix, and intermediate in height. -/
theorem eventually_mask_energy_le_sharpGuardedIntermediate_highConductor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticLongHighConductorRemainder n (sharpGuardedIntermediateNumerators n) + ε * (n : ℝ) := by
  classical
  let e := ε / 3
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventually_mask_energy_le_sharpGuardedCore he,
    eventually_sharpGuardedCore_energy_le_intermediate_selected he,
    eventually_selectedEnergy_le_highConductor he] with n hCore hCenter hSigned
  have hSubset (q : ℕ) :
      sharpGuardedIntermediateNumerators n q ⊆ selectedNumerators n q := by
    intro a ha
    have hGuarded := ((mem_intermediatePeakNumeratorsWithin n q a (sharpGuardedNumerators n q)).mp ha).1
    exact (mem_filter.mp hGuarded).1
  have hBound := hSigned (sharpGuardedIntermediateNumerators n) (fun q _ => hSubset q)
  have hEN : 3 * (e * (n : ℝ)) = ε * n := by dsimp only [e]; ring
  linarith only [hCore, hCenter, hBound, hEN]

/-- A fixed linear margin for the remaining signed sum implies the leased statement. -/
theorem frozenTargetOfSharpGuardedIntermediateHighConductorMargin {c : ℝ} (hc : c < 1 / 2304)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6 * k) →
      staticLongHighConductorRemainder n (sharpGuardedIntermediateNumerators n) ≤ c * (n : ℝ)) :
    leasedStatement := by
  let ε : ℝ := 1 / 2304 - c
  have hε : 0 < ε := sub_pos.mpr hc
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_sharpGuardedIntermediate_highConductor hε, hRows]
    with n hEnergy hSigned
  intro he h6
  have hEq : c * (n : ℝ) + ε * n = n / 2304 := by dsimp only [ε]; ring
  linarith only [hEnergy, hSigned he h6, hEq]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_sharpGuardedIntermediate_highConductor
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfSharpGuardedIntermediateHighConductorMargin
