import FrozenBothTrimmedFourier
import GuardedLatePrimeHighestBudget
import UnconditionalHighestPrimePeaks
import FrozenFareyTarget
import SharpHalfPacketMeasure

open Filter Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)
open UnconditionalSmallDenominatorTail (eventually_highestFrozenPrimePeaks_energy_le frozenQ)

noncomputable def frozenIntermediateHeight (n : ℕ) : ℝ :=
  (n : ℝ) / (Real.log n) ^ (100 : ℕ)

noncomputable def earlyTrimmedFourierMask (n : ℕ) : Set ℝ :=
  let j := shallowPacketDepth n
  let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
  let G := dyadicOrbitAvoid j (smallOrbitBase n)
  ((D ∩ G) ∩ earlyPacketSet j) \ frozenMediumStandardFarey n (23 / 50) (73 / 125)

noncomputable def lateTrimmedFourierMask (n : ℕ) : Set ℝ :=
  let j := shallowPacketDepth n
  let G := dyadicOrbitAvoid j (smallOrbitBase n)
  (Set.Ioc (0 : ℝ) 1 ∩ (G ∩ latePacketSet (length n) j)) \ lateTracePaid n j

theorem earlyTrimmedFourierMask_measurable (n : ℕ) : MeasurableSet (earlyTrimmedFourierMask n) := by
  let j := shallowPacketDepth n
  have hD : MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n) :=
    measurableSet_Ioc.inter (measurable_primeRowMask n)
  have hG := dyadicOrbitAvoid_measurable j (smallOrbitBase_measurable n)
  exact ((hD.inter hG).inter (earlyPacketSet_measurable j)).diff
    (frozenMediumStandardFarey_measurable n (23 / 50) (73 / 125))

theorem earlyTrimmedFourierMask_subset_frozen (n : ℕ) :
    earlyTrimmedFourierMask n ⊆ Set.Ioc 0 1 ∩ primeRowMask n :=
  fun _ ht => ht.1.1.1

theorem earlyTrimmedFourierMask_subset_Icc (n : ℕ) : earlyTrimmedFourierMask n ⊆ Set.Icc 0 1 :=
  fun _ ht => Set.Ioc_subset_Icc_self (earlyTrimmedFourierMask_subset_frozen n ht).1

theorem lateTrimmedFourierMask_measurable (n : ℕ) : MeasurableSet (lateTrimmedFourierMask n) := by
  let j := shallowPacketDepth n
  have hG := dyadicOrbitAvoid_measurable j (smallOrbitBase_measurable n)
  exact (measurableSet_Ioc.inter (hG.inter (latePacketSet_measurable (length n) j))).diff
    (lateTracePaid_measurable n j)

theorem lateTrimmedFourierMask_subset_Icc (n : ℕ) : lateTrimmedFourierMask n ⊆ Set.Icc 0 1 :=
  fun _ ht => Set.Ioc_subset_Icc_self ht.1.1

/-- The early cross-residue set between the sharp half-packet and highest peak cutoffs. -/
noncomputable def frozenIntermediateEarlyMask (n : ℕ) : Set ℝ :=
  earlyTrimmedFourierMask n ∩
    {t | (n : ℝ) ^ (1 + FrozenFarey.sharpHalfPacketExponent) < ‖frozenPrimeSpectrum n t‖ ^ 2 ∧
      ‖frozenPrimeSpectrum n t‖ ≤ frozenIntermediateHeight n}

/-- The late trace set restricted to shallow trace at most twice the square cutoff. -/
noncomputable def frozenIntermediateLateMask (n : ℕ) : Set ℝ :=
  lateTrimmedFourierMask n ∩
    {t | frozenPrimeTrace n (shallowPacketDepth n) t ≤ 2 * frozenIntermediateHeight n ^ 2}

private theorem continuous_frozenSpectrum_norm (n : ℕ) :
    Continuous (fun t : ℝ => ‖frozenPrimeSpectrum n t‖) := by
  simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
  fun_prop

theorem frozenIntermediateEarlyMask_measurable (n : ℕ) : MeasurableSet (frozenIntermediateEarlyMask n) :=
  (earlyTrimmedFourierMask_measurable n).inter
    ((measurableSet_lt measurable_const ((continuous_frozenSpectrum_norm n).pow 2).measurable).inter
      (measurableSet_le (continuous_frozenSpectrum_norm n).measurable measurable_const))

theorem frozenIntermediateEarlyMask_subset_Icc (n : ℕ) :
    frozenIntermediateEarlyMask n ⊆ Set.Icc 0 1 :=
  Set.inter_subset_left.trans (earlyTrimmedFourierMask_subset_Icc n)

theorem frozenIntermediateLateMask_measurable (n : ℕ) : MeasurableSet (frozenIntermediateLateMask n) :=
  (lateTrimmedFourierMask_measurable n).inter
    (measurableSet_le (frozenTrace_continuous_on_line n (shallowPacketDepth n)).measurable measurable_const)

theorem frozenIntermediateLateMask_subset_Icc (n : ℕ) : frozenIntermediateLateMask n ⊆ Set.Icc 0 1 :=
  Set.inter_subset_left.trans (lateTrimmedFourierMask_subset_Icc n)

/-- The two signed sums on their respective intermediate-height sets. -/
noncomputable def frozenIntermediateFourierSum (n : ℕ) : ℝ :=
  let j := shallowPacketDepth n
  let k := length n
  2 * (∑ h ∈ frozenPrimeCrossFrequencies n j,
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff (frozenIntermediateEarlyMask n) h).re) +
  2 * (∑ h ∈ intermediatePrimeDifferences n j k,
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff (frozenIntermediateLateMask n) h).re)

private theorem cubeSeries_eq_frozenSpectrum (n : ℕ) (t : ℝ) :
    frozenCubePrimeLogSeries n t = frozenPrimeSpectrum n t := by
  rw [frozenPrimeSpectrum_eq_frozen, residualPolynomial_eq_sum, frozenCubePrimeLogSeries_eq_sum]
  rfl

/- The literal mask and leased statement follow ongoing/rationalgrid/FrozenFareyTarget.lean
   (source SHA-256 ae05dd816d7f9c1b0c1f888d32a202e8d41d114866e09d808c3dd2875674d397). -/
private theorem primeRowMask_eq_frozenFareyMask (n : ℕ) : primeRowMask n = FrozenFarey.mask n := by
  simp only [primeRowMask, FrozenFarey.mask, FrozenFarey.cutoff, primeRowArc,
    FrozenFarey.exclusion, cubeSeries_eq_frozenSpectrum]

/- The early-high bound uses UnconditionalHighestPrimePeaks.lean
   (source SHA-256 86f5fecbba0f95e30cbc31481151ed1ce7f0261fb8f3d07517c0be82d81b22ad).
   It applies outside the enlarged cap and at strictly half-high values of the full packet.
   The early-low bound uses SharpHalfPacketMeasure.lean from the same direction
   (source SHA-256 30c165f0f2379bdac0de67654e21bc277490cd8c0a8aeb952d127ffbb3c8312f)
   with relaxation zero. -/
theorem eventually_bothTrimmed_le_intermediateFourier {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, frozenBothTrimmedFourierSum n ≤ frozenIntermediateFourierSum n + ε * n := by
  let e := ε / 3
  have he : 0 < e := div_pos hε (by norm_num)
  filter_upwards [eventually_shallowPacketDepth_le, eventually_highestFrozenPrimePeaks_energy_le he,
    FrozenFarey.eventually_relaxedHalfPacket_energy_below_sharp_height_le 0 he,
    eventually_guardedLate_highestFrozenPrimeTrace_energy_le he] with n hj hEarly hLow hLate
  let j := shallowPacketDepth n
  let k := length n
  let X := frozenIntermediateHeight n
  let Y := (n : ℝ) ^ (1 + FrozenFarey.sharpHalfPacketExponent)
  let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
  let G := dyadicOrbitAvoid j (smallOrbitBase n)
  let E := earlyTrimmedFourierMask n
  let T := lateTrimmedFourierMask n
  let H : Set ℝ := E ∩ {t | X < ‖frozenPrimeSpectrum n t‖}
  let S : Set ℝ := E ∩ {t | ‖frozenPrimeSpectrum n t‖ ^ 2 ≤ Y}
  let L := G ∩ latePacketSet k j
  let Q : Set ℝ := {t | 2 * X ^ 2 < frozenPrimeTrace n j t}
  let M := Set.Ioc (0 : ℝ) 1 ∩ (L ∩ Q)
  have hG : MeasurableSet G := dyadicOrbitAvoid_measurable j (smallOrbitBase_measurable n)
  have hE : MeasurableSet E := earlyTrimmedFourierMask_measurable n
  have hL : MeasurableSet L := hG.inter (latePacketSet_measurable k j)
  have hT : MeasurableSet T := lateTrimmedFourierMask_measurable n
  have hV := continuous_frozenSpectrum_norm n
  have hH : MeasurableSet H := hE.inter (measurableSet_lt measurable_const hV.measurable)
  have hS : MeasurableSet S := hE.inter (measurableSet_le (hV.pow 2).measurable measurable_const)
  have hQ : MeasurableSet Q :=
    measurableSet_lt measurable_const (frozenTrace_continuous_on_line n j).measurable
  have hM : MeasurableSet M := measurableSet_Ioc.inter (hL.inter hQ)
  have hED : E ⊆ D := earlyTrimmedFourierMask_subset_frozen n
  have hEI : E ⊆ Set.Icc 0 1 := earlyTrimmedFourierMask_subset_Icc n
  have hTI : T ⊆ Set.Icc 0 1 := lateTrimmedFourierMask_subset_Icc n
  have hHI : H ⊆ Set.Icc 0 1 := Set.inter_subset_left.trans hEI
  have hSI : S ⊆ Set.Icc 0 1 := Set.inter_subset_left.trans hEI
  have hMI : M ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1
  have hEHighI : E \ H ⊆ Set.Icc 0 1 := Set.sdiff_subset.trans hEI
  have hCap : ∀ t ∈ H, t ∉ GoldbachGRHArcs.cap n (frozenQ n ^ 2) (frozenQ n ^ 2) := by
    intro t ht
    simpa only [GoldbachGRHArcs.cap, GoldbachFourthGeometry.wide, primeRowArc, frozenQ, Nat.cast_pow]
      using (hED ht.1).2.1.2
  have hPacket : ∀ t ∈ E, (length n : ℝ) / 2 < packet (length n) t := by
    intro t ht
    have hLen : 0 < (length n : ℝ) := by
      exact_mod_cast (show 0 < length n by unfold length; omega)
    have hHalf := (lt_div_iff₀ hLen).mp (hED ht).2.1.1.2
    linarith only [hHalf]
  have hPeaks : ∀ t ∈ H, (n : ℝ) / (Real.log n) ^ (100 : ℕ) < ‖frozenCubePrimeLogSeries n t‖ := by
    intro t ht
    rw [cubeSeries_eq_frozenSpectrum]
    exact ht.2
  have hEarlyPay : (∫ t in H, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤ e * n := by
    simpa only [cubeSeries_eq_frozenSpectrum] using
      hEarly H hH hHI hCap (fun t ht => hPacket t ht.1) hPeaks
  have hLowPacket : S ⊆ relaxedHalfPacketWindow (length n) 0 := by
    intro t ht
    refine ⟨(hED ht.1).1, ?_⟩
    change (length n : ℝ) / 2 - 0 < packet (length n) t
    simpa only [sub_zero] using hPacket t ht.1
  have hLowPeaks : ∀ t ∈ S, ‖frozenCubePrimeLogSeries n t‖ ^ 2 ≤ Y := by
    intro t ht
    rw [cubeSeries_eq_frozenSpectrum]
    exact ht.2
  have hLowPay : (∫ t in S, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤ e * n := by
    simpa only [cubeSeries_eq_frozenSpectrum] using hLow S hS hLowPacket hLowPeaks
  change (∫ t in (0 : ℝ)..1, (L ∩ Q).indicator (frozenPrimeTrace n j) t) ≤ e * n at hLate
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (hL.inter hQ)] at hLate
  change (∫ t in M, frozenPrimeTrace n j t) ≤ e * n at hLate
  have hEEq : (E \ H) \ S = frozenIntermediateEarlyMask n := by
    ext t
    change ((t ∈ E ∧ t ∉ H) ∧ t ∉ S) ↔
      t ∈ E ∧ Y < ‖frozenPrimeSpectrum n t‖ ^ 2 ∧ ‖frozenPrimeSpectrum n t‖ ≤ X
    constructor
    · intro ht
      exact ⟨ht.1.1, lt_of_not_ge (fun hp => ht.2 ⟨ht.1.1, hp⟩),
        le_of_not_gt (fun hp => ht.1.2 ⟨ht.1.1, hp⟩)⟩
    · intro ht
      exact ⟨⟨ht.1, fun hh => (not_lt_of_ge ht.2.2) hh.2⟩,
        fun hs => (not_le_of_gt ht.2.1) hs.2⟩
  have hTEq : T \ M = frozenIntermediateLateMask n := by
    ext t
    change (t ∈ T ∧ t ∉ M) ↔ t ∈ T ∧ frozenPrimeTrace n j t ≤ 2 * X ^ 2
    constructor
    · intro ht
      refine ⟨ht.1, le_of_not_gt ?_⟩
      intro hp
      exact ht.2 ⟨ht.1.1.1, ht.1.1.2, hp⟩
    · intro ht
      exact ⟨ht.1, fun hp => (not_lt_of_ge ht.2) hp.2.2⟩
  have hCross := integral_frozenPrimeCrossResidue_le_trim hE hH hEI hHI n j
  rw [integral_frozenPrimeCrossResidue_eq_fourier hEI,
    integral_frozenPrimeCrossResidue_eq_fourier hEHighI] at hCross
  have hCrossLow := integral_frozenPrimeCrossResidue_le_trim (hE.diff hH) hS hEHighI hSI n j
  rw [integral_frozenPrimeCrossResidue_eq_fourier hEHighI,
    integral_frozenPrimeCrossResidue_eq_fourier (Set.sdiff_subset.trans hEHighI), hEEq] at hCrossLow
  have hTrace := integral_trace_difference_le_trim hT hM hTI hMI n j k
  rw [integral_trace_difference_fourier hTI n hj,
    integral_trace_difference_fourier (Set.sdiff_subset.trans hTI) n hj, hTEq] at hTrace
  change
    2 * (∑ h ∈ intermediatePrimeDifferences n j k,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff T h).re) ≤
    2 * (∑ h ∈ intermediatePrimeDifferences n j k,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff (frozenIntermediateLateMask n) h).re) +
      (∫ t in M, frozenPrimeTrace n j t) at hTrace
  have hErrors : 3 * (e * (n : ℝ)) = ε * n := by
    dsimp only [e]
    ring
  change
    2 * (∑ h ∈ frozenPrimeCrossFrequencies n j,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff E h).re) +
    2 * (∑ h ∈ intermediatePrimeDifferences n j k,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff T h).re) ≤
    2 * (∑ h ∈ frozenPrimeCrossFrequencies n j,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff (frozenIntermediateEarlyMask n) h).re) +
    2 * (∑ h ∈ intermediatePrimeDifferences n j k,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff (frozenIntermediateLateMask n) h).re) + ε * n
  linarith only [hCross, hCrossLow, hTrace, hEarlyPay, hLowPay, hLate, hErrors]

/-- The literal frozen integral up to an arbitrarily small linear error. -/
theorem eventually_frozenMask_le_intermediateFourier {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1,
        (FrozenFarey.mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
      frozenIntermediateFourierSum n + ε * n := by
  filter_upwards [eventually_frozenMask_le_bothTrimmed (half_pos hε),
    eventually_bothTrimmed_le_intermediateFourier (half_pos hε)] with n hBoth hMiddle
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (FrozenFarey.measurable_mask n),
    ← primeRowMask_eq_frozenFareyMask]
  simp_rw [cubeSeries_eq_frozenSpectrum]
  linarith only [hBoth, hMiddle]

/-- A fixed linear saving for the remaining signed sums implies the leased statement. -/
theorem frozenTargetOfIntermediateFourierMargin {δ : ℝ} (hδ : 0 < δ)
    (hRem : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6 * k) →
      frozenIntermediateFourierSum n ≤ (n : ℝ) / 2304 - δ * n) : FrozenFarey.leasedStatement := by
  apply FrozenFarey.frozenTargetOfMaskEnergy
  filter_upwards [eventually_frozenMask_le_intermediateFourier hδ, hRem] with n hMiddle hRow
  intro he h6
  linarith only [hMiddle, hRow he h6]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_bothTrimmed_le_intermediateFourier
#print axioms Goldbach.PrivateResearch.eventually_frozenMask_le_intermediateFourier
#print axioms Goldbach.PrivateResearch.frozenTargetOfIntermediateFourierMargin
