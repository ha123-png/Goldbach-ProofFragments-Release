import FrozenStaticMediumFarey
import SharpGuardedHigherPeakTarget

/-! The guarded reduction uses the theorem in SharpGuardedHigherPeakTarget together
with the static Farey estimates in FrozenStaticMediumFarey. REPRODUCTION.md lists
the exact module dependencies and the historical inputs needed to compile them. -/

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

/-- The true retained-prime spectra in the two reductions are identical. -/
theorem frozenCubePrimeLogSeries_eq_frozenPrimeSpectrum (n : ℕ) (t : ℝ) :
    frozenCubePrimeLogSeries n t = frozenPrimeSpectrum n t := by
  rw [frozenCubePrimeLogSeries_eq_retained]
  rfl

/-- The exact height and short rational approximation that pay a guarded
long center through the medium Farey budget. -/
def guardedStaticMediumCondition (n q a : ℕ) : Prop :=
  ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 ≤ (n : ℝ) ^ (146 / 125 : ℝ) ∧
    ∃ s ∈ Icc 1 ⌊(n : ℝ) ^ (23 / 50 : ℝ)⌋₊, ∃ b ≤ s, b.Coprime s ∧
      |(a : ℝ) / q - (b : ℝ) / s| ≤ 1 / ((s : ℝ) * Real.sqrt n)

noncomputable def guardedStaticMediumPaidNumerators (n q : ℕ) : Finset ℕ := by
  classical
  exact (sharpGuardedHigherPeakNumerators n q).filter (guardedStaticMediumCondition n q)

noncomputable def guardedStaticMediumResidualNumerators (n q : ℕ) : Finset ℕ := by
  classical
  exact (sharpGuardedHigherPeakNumerators n q).filter (fun a => ¬ guardedStaticMediumCondition n q a)

theorem mem_guardedStaticMediumPaidNumerators {n q a : ℕ} :
    a ∈ guardedStaticMediumPaidNumerators n q ↔
      a ∈ sharpGuardedHigherPeakNumerators n q ∧ guardedStaticMediumCondition n q a := by
  classical
  exact mem_filter

theorem mem_guardedStaticMediumResidualNumerators {n q a : ℕ} :
    a ∈ guardedStaticMediumResidualNumerators n q ↔
      a ∈ sharpGuardedHigherPeakNumerators n q ∧ ¬ guardedStaticMediumCondition n q a := by
  classical
  exact mem_filter

private theorem higherPeak_subset_guarded {n q : ℕ} (hn : 1 ≤ n) :
    sharpGuardedHigherPeakNumerators n q ⊆ sharpGuardedNumerators n q :=
  fun _ ha => ((mem_sharpGuardedHigherPeakNumerators hn).mp ha).1

private theorem higherPeak_subset_selected {n q : ℕ} (hn : 1 ≤ n) :
    sharpGuardedHigherPeakNumerators n q ⊆ selectedNumerators n q := by
  classical
  intro a ha
  exact (mem_filter.mp (higherPeak_subset_guarded hn ha)).1

theorem guardedStaticMediumSelectedEnergy_eq_split (n : ℕ) :
    staticPrimitiveSelectedEnergy n (longDenominators n) (sharpGuardedHigherPeakNumerators n) =
      staticPrimitiveSelectedEnergy n (longDenominators n) (guardedStaticMediumPaidNumerators n) +
        staticPrimitiveSelectedEnergy n (longDenominators n) (guardedStaticMediumResidualNumerators n) := by
  classical
  unfold staticPrimitiveSelectedEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [← mul_add]
  congr 1
  exact (sum_filter_add_sum_filter_not (sharpGuardedHigherPeakNumerators n q)
    (guardedStaticMediumCondition n q) (fun a : ℕ => ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2)).symm

theorem eventually_guardedStaticMediumPaidSelectedEnergy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      staticPrimitiveSelectedEnergy n (longDenominators n) (guardedStaticMediumPaidNumerators n) ≤
        ε * (n : ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_frozenStaticMediumFarey_le hε] with n hn hBudget
  let A := guardedStaticMediumPaidNumerators n
  have hMember (q a : ℕ) (ha : a ∈ A q) : guardedStaticMediumCondition n q a :=
    (mem_guardedStaticMediumPaidNumerators.mp ha).2
  have hHalf (q : ℕ) (_ : q ∈ longDenominators n) (a : ℕ) (ha : a ∈ A q) :
      (length n : ℝ) / 2 < packet (length n) ((a : ℝ) / q) := by
    have hGuard := higherPeak_subset_guarded hn (mem_guardedStaticMediumPaidNumerators.mp ha).1
    exact (mem_filter.mp hGuard).2.1
  have hHeight (q : ℕ) (_ : q ∈ longDenominators n) (a : ℕ) (ha : a ∈ A q) :
      ‖frozenPrimeSpectrum n ((a : ℝ) / q)‖ ^ 2 ≤ (n : ℝ) ^ (146 / 125 : ℝ) := by
    rw [← frozenCubePrimeLogSeries_eq_frozenPrimeSpectrum]
    exact (hMember q a ha).1
  have hPhysical (q : ℕ) (_ : q ∈ longDenominators n) (a : ℕ) (ha : a ∈ A q) :
      ∃ s ∈ Icc 1 ⌊(n : ℝ) ^ (23 / 50 : ℝ)⌋₊, ∃ b ≤ s, b.Coprime s ∧
        |(a : ℝ) / q - (b : ℝ) / s| ≤ 1 / ((s : ℝ) * Real.sqrt n) := (hMember q a ha).2
  have h := hBudget (longDenominators n) A (Subset.rfl) hHalf hHeight hPhysical
  simpa only [A, staticPrimitiveSelectedEnergy, staticDirichletWidth,
    frozenCubePrimeLogSeries_eq_frozenPrimeSpectrum] using h

private theorem long_highConductor_le_selected_of_short {n : ℕ} (A : ℕ → Finset ℕ) {B : ℝ}
    (hA : ∀ q ∈ longDenominators n, A q ⊆ reducedNumerators q)
    (hShort : |staticLongShortConductorEnergy n A| ≤ B) :
    staticLongHighConductorRemainder n A ≤ staticPrimitiveSelectedEnergy n (longDenominators n) A + B := by
  have hq (q : ℕ) (hq : q ∈ longDenominators n) : 0 < q :=
    (Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1
  have hExact := staticPrimitiveSelectedEnergy_eq_signedPairs_add_mean (n := n)
    (longDenominators n) A hq hA
  have hMean : 0 ≤ staticPrimitiveMeanEnergy n (longDenominators n) A := by
    unfold staticPrimitiveMeanEnergy staticPrimitiveRatio staticDirichletWidth
    positivity
  have hNeg := (neg_le_abs (staticLongShortConductorEnergy n A)).trans hShort
  unfold staticLongHighConductorRemainder
  linarith only [hExact, hMean, hNeg]

/-- The frozen integral depends only on the high-conductor covariance of
guarded higher centers outside the paid height and proximity conditions. -/
theorem eventually_mask_energy_le_guardedStaticMediumResidual_highConductor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticLongHighConductorRemainder n (guardedStaticMediumResidualNumerators n) + ε * (n : ℝ) := by
  classical
  let e := ε / 4
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_mask_energy_le_sharpGuardedHigherPeak_highConductor he,
    eventually_staticLongShortConductorEnergy_abs_le he,
    eventually_guardedStaticMediumPaidSelectedEnergy_le he,
    eventually_selectedEnergy_le_highConductor he] with n hn hIntegral hShort hPaid hSelected
  let A := sharpGuardedHigherPeakNumerators n
  let R := guardedStaticMediumResidualNumerators n
  have hSelect (q : ℕ) : A q ⊆ selectedNumerators n q := higherPeak_subset_selected hn
  have hReduced (q : ℕ) (_ : q ∈ longDenominators n) : A q ⊆ reducedNumerators q :=
    (hSelect q).trans (filter_subset _ _)
  have hPacket (q : ℕ) (_ : q ∈ longDenominators n) (a : ℕ) (ha : a ∈ A q) :
      (length n : ℝ) / 2 - 1 < packet (length n) ((a : ℝ) / q) :=
    (mem_filter.mp (hSelect q ha)).2.1
  have hLog : 1 ≤ (1 + Real.log (n : ℝ)) ^ 2 := by
    nlinarith only [Real.log_natCast_nonneg n, sq_nonneg (Real.log (n : ℝ))]
  have hShortLinear : |staticLongShortConductorEnergy n A| ≤ e * (n : ℝ) :=
    (hShort A hPacket).trans (div_le_self (mul_nonneg he.le (Nat.cast_nonneg _)) hLog)
  have hFull := long_highConductor_le_selected_of_short A hReduced hShortLinear
  have hResidual := hSelected R (fun q _ a ha => hSelect q (mem_guardedStaticMediumResidualNumerators.mp ha).1)
  have hSplit := guardedStaticMediumSelectedEnergy_eq_split n
  have hFour : 4 * (e * (n : ℝ)) = ε * (n : ℝ) := by dsimp only [e]; ring
  linarith only [hIntegral, hFull, hSplit, hPaid, hResidual, hFour]

/-- A fixed margin for the residual covariance proves the literal leased statement. -/
theorem frozenTargetOfGuardedStaticMediumResidualHighConductorMargin {c : ℝ} (hc : c < 1 / 2304)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6 * k) →
      staticLongHighConductorRemainder n (guardedStaticMediumResidualNumerators n) ≤ c * (n : ℝ)) :
    leasedStatement := by
  let ε : ℝ := 1 / 2304 - c
  have hε : 0 < ε := sub_pos.mpr hc
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_guardedStaticMediumResidual_highConductor hε, hRows]
    with n hEnergy hResidual
  intro he h6
  have hEq : c * (n : ℝ) + ε * n = n / 2304 := by dsimp only [ε]; ring
  linarith only [hEnergy, hResidual he h6, hEq]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenCubePrimeLogSeries_eq_frozenPrimeSpectrum
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_guardedStaticMediumPaidSelectedEnergy_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_guardedStaticMediumResidual_highConductor
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfGuardedStaticMediumResidualHighConductorMargin
