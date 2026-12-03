import SharpGuardedIntermediateHeightTarget
import SharpHalfPacketMeasure

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The sharp center-height threshold is \(n^{1.13005}\). -/
noncomputable def higherPeakCenterHeight (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 + sharpHalfPacketExponent)

noncomputable def sharpGuardedHigherPeakNumerators (n q : ℕ) : Finset ℕ := by
  classical
  exact (sharpGuardedIntermediateNumerators n q).filter (fun a : ℕ =>
    higherPeakCenterHeight n < ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2)

private noncomputable def discardedGuardedNumerators (n q : ℕ) : Finset ℕ := by
  classical
  exact (sharpGuardedIntermediateNumerators n q).filter (fun a : ℕ =>
    ¬ higherPeakCenterHeight n < ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2)

private theorem intermediateCenterLower_le_higherPeakCenterHeight {n : ℕ} (hn : 1 ≤ n) :
    intermediateCenterLower n ≤ higherPeakCenterHeight n := by
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hL : (1 : ℝ) ≤ 1 + Real.log n := by linarith only [Real.log_natCast_nonneg n]
  have hL3 : (1 : ℝ) ≤ (1 + Real.log n) ^ 3 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 3
  unfold intermediateCenterLower higherPeakCenterHeight
  exact (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) hL3).trans
    (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [sharpHalfPacketExponent]))

/-- The lower endpoint is strict and the upper endpoint is inclusive. -/
theorem mem_sharpGuardedHigherPeakNumerators {n q a : ℕ} (hn : 1 ≤ n) :
    a ∈ sharpGuardedHigherPeakNumerators n q ↔
      a ∈ sharpGuardedNumerators n q ∧
      higherPeakCenterHeight n < ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 ∧
      ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 ≤ 2 * highestPrimeSquareHeight n := by
  classical
  let S := sharpGuardedNumerators n q
  have hMem := mem_intermediatePeakNumeratorsWithin n q a S
  constructor
  · intro ha
    obtain ⟨hOld,hLower⟩ := mem_filter.mp ha
    obtain ⟨hS,_,hUpper⟩ := hMem.mp hOld
    exact ⟨hS,hLower,hUpper⟩
  · rintro ⟨hS,hLower,hUpper⟩
    exact mem_filter.mpr ⟨hMem.mpr
      ⟨hS,(intermediateCenterLower_le_higherPeakCenterHeight hn).trans_lt hLower,hUpper⟩,hLower⟩

private theorem sharpGuardedIntermediateNumerators_subset_selected (n q : ℕ) :
    sharpGuardedIntermediateNumerators n q ⊆ selectedNumerators n q := by
  classical
  intro a ha
  have hS := ((mem_intermediatePeakNumeratorsWithin n q a (sharpGuardedNumerators n q)).mp ha).1
  exact (mem_filter.mp hS).1

private theorem sharpGuardedIntermediateSelectedEnergy_eq_split (n : ℕ) :
    staticPrimitiveSelectedEnergy n (longDenominators n) (sharpGuardedIntermediateNumerators n) =
      staticPrimitiveSelectedEnergy n (longDenominators n) (sharpGuardedHigherPeakNumerators n) +
        staticPrimitiveSelectedEnergy n (longDenominators n) (discardedGuardedNumerators n) := by
  classical
  unfold staticPrimitiveSelectedEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [← mul_add]
  congr 1
  exact (sum_filter_add_sum_filter_not (sharpGuardedIntermediateNumerators n q)
    (fun a : ℕ => higherPeakCenterHeight n < ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2)
    (fun a : ℕ => ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2)).symm

/-- The full frozen integral is bounded by the high-conductor remainder on
the guarded centers strictly above \(n^{1.13005}\), with linear error. -/
theorem eventually_mask_energy_le_sharpGuardedHigherPeak_highConductor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticLongHighConductorRemainder n (sharpGuardedHigherPeakNumerators n) + ε * (n : ℝ) := by
  classical
  let e := ε / 4
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventually_mask_energy_le_sharpGuardedCore he,
    eventually_sharpGuardedCore_energy_le_intermediate_selected he,
    eventually_static_center_energy_below_sharp_height_le he,
    eventually_selectedEnergy_le_highConductor he] with n hCore hCenter hDiscard hSigned
  have hLow := hDiscard (discardedGuardedNumerators n)
    (fun q _ => (filter_subset _ _).trans (sharpGuardedIntermediateNumerators_subset_selected n q))
    (by
      intro q _ a ha
      exact le_of_not_gt (mem_filter.mp ha).2)
  have hHigh := hSigned (sharpGuardedHigherPeakNumerators n)
    (fun q _ => (filter_subset _ _).trans (sharpGuardedIntermediateNumerators_subset_selected n q))
  rw [sharpGuardedIntermediateSelectedEnergy_eq_split] at hCenter
  have hEN : 4 * (e * (n : ℝ)) = ε * n := by dsimp only [e]; ring
  linarith only [hCore, hCenter, hLow, hHigh, hEN]

/-- A fixed linear margin for the sharpened high-conductor remainder
implies the literal leased statement. -/
theorem frozenTargetOfSharpGuardedHigherPeakHighConductorMargin {c : ℝ} (hc : c < 1 / 2304)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6 * k) →
      staticLongHighConductorRemainder n (sharpGuardedHigherPeakNumerators n) ≤ c * (n : ℝ)) :
    leasedStatement := by
  let ε : ℝ := 1 / 2304 - c
  have hε : 0 < ε := sub_pos.mpr hc
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_sharpGuardedHigherPeak_highConductor hε, hRows]
    with n hEnergy hSigned
  intro he h6
  have hEq : c * (n : ℝ) + ε * n = n / 2304 := by dsimp only [ε]; ring
  linarith only [hEnergy, hSigned he h6, hEq]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.mem_sharpGuardedHigherPeakNumerators
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_sharpGuardedHigherPeak_highConductor
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfSharpGuardedHigherPeakHighConductorMargin
