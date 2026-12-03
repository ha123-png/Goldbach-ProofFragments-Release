import FrozenSignedFourierBands
import FrozenMediumStandardFarey

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

/-- Removing a region from the signed cross-residue integral costs at most
its full spectral energy. -/
theorem integral_frozenPrimeCrossResidue_le_trim {E B : Set ℝ}
    (hE : MeasurableSet E) (hB : MeasurableSet B)
    (hEI : E ⊆ Set.Icc 0 1) (hBI : B ⊆ Set.Icc 0 1) (n j : ℕ) :
    (∫ t in E, frozenPrimeCrossResidue n j t) ≤
      (∫ t in E \ B, frozenPrimeCrossResidue n j t) +
      (∫ t in B, ‖frozenPrimeSpectrum n t‖^2) := by
  let C := frozenPrimeCrossResidue n j
  let W (t : ℝ) := ‖frozenPrimeSpectrum n t‖^2
  have hc : Continuous C := by
    change Continuous (frozenPrimeCrossResidue n j)
    unfold frozenPrimeCrossResidue
    apply continuous_finsetSum
    intro p _
    apply continuous_finsetSum
    intro q _
    split <;> fun_prop
  have hw : Continuous W := by
    dsimp [W]
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  have hpoint (t : ℝ) : C t ≤ W t := by
    change frozenPrimeCrossResidue n j t ≤ ‖frozenPrimeSpectrum n t‖^2
    have hTrace : 0 ≤ frozenPrimeTrace n j t := by
      unfold frozenPrimeTrace shiftMean
      exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    linarith only [frozenPrimeEnergy_eq_crossResidue_add_trace n j t, hTrace]
  have hiC : IntegrableOn C E := hc.continuousOn.integrableOn_Icc.mono_set hEI
  have hiW : IntegrableOn W B := hw.continuousOn.integrableOn_Icc.mono_set hBI
  have hSplit := setIntegral_sdiff (hE.inter hB) hiC (Set.inter_subset_left : E ∩ B ⊆ E)
  have hEq : E \ (E ∩ B) = E \ B := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [hEq] at hSplit
  have hRemoved : (∫ t in E ∩ B, C t) ≤ ∫ t in B, W t := calc
    _ ≤ ∫ t in E ∩ B, W t :=
      setIntegral_mono_on (hiC.mono_set Set.inter_subset_left)
        (hiW.mono_set Set.inter_subset_right) (hE.inter hB) (fun t _ => hpoint t)
    _ ≤ _ := setIntegral_mono_set hiW (Eventually.of_forall fun t => sq_nonneg ‖frozenPrimeSpectrum n t‖)
      (Eventually.of_forall fun _ ht => ht.2)
  change (∫ t in E, C t) ≤ (∫ t in E \ B, C t) + (∫ t in B, W t)
  linarith only [hSplit, hRemoved]

/-- The signed sums remaining after charging the medium-height standard arcs
to the true spectral energy. -/
noncomputable def frozenTrimmedSignedFourierSum (n : ℕ) : ℝ :=
  let j := shallowPacketDepth n
  let k := length n
  let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
  let G := dyadicOrbitAvoid j (smallOrbitBase n)
  let B := frozenMediumStandardFarey n (23 / 50) (73 / 125)
  let E := ((D ∩ G) ∩ earlyPacketSet j) \ B
  let T := Set.Ioc (0 : ℝ) 1 ∩ (G ∩ latePacketSet k j)
  2 * (∑ h ∈ frozenPrimeCrossFrequencies n j,
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff E h).re) +
  2 * (∑ h ∈ intermediatePrimeDifferences n j k,
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff T h).re)

theorem eventually_unconditional_frozen_trimmed_signed_fourier {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n, ‖frozenPrimeSpectrum n t‖^2) ≤
        frozenTrimmedSignedFourierSum n + ε * (n : ℝ) := by
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_unconditional_frozen_signed_fourier he,
    eventually_frozenMediumStandardFarey (u := 23 / 50) (σ := 73 / 125)
      he (by norm_num) (by norm_num)] with n hBands hBudget
  let j := shallowPacketDepth n
  let k := length n
  let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
  let G := dyadicOrbitAvoid j (smallOrbitBase n)
  let E := (D ∩ G) ∩ earlyPacketSet j
  let B := frozenMediumStandardFarey n (23 / 50) (73 / 125)
  let T := Set.Ioc (0 : ℝ) 1 ∩ (G ∩ latePacketSet k j)
  have hEm : MeasurableSet E :=
    ((measurableSet_Ioc.inter (measurable_primeRowMask n)).inter
      (dyadicOrbitAvoid_measurable j (smallOrbitBase_measurable n))).inter
      (earlyPacketSet_measurable j)
  have hEi : E ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1.1
  have hBi : B ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1.1
  have hTrim := integral_frozenPrimeCrossResidue_le_trim hEm
    (frozenMediumStandardFarey_measurable n (23 / 50) (73 / 125)) hEi hBi n j
  rw [integral_frozenPrimeCrossResidue_eq_fourier hEi,
    integral_frozenPrimeCrossResidue_eq_fourier (Set.sdiff_subset.trans hEi)] at hTrim
  change (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
    2 * (∑ h ∈ frozenPrimeCrossFrequencies n j,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff E h).re) +
    2 * (∑ h ∈ intermediatePrimeDifferences n j k,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff T h).re) + (ε / 2) * (n : ℝ) at hBands
  change (∫ t in B, ‖frozenPrimeSpectrum n t‖^2) ≤ (ε / 2) * (n : ℝ) at hBudget
  change (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
    2 * (∑ h ∈ frozenPrimeCrossFrequencies n j,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff (E \ B) h).re) +
    2 * (∑ h ∈ intermediatePrimeDifferences n j k,
      frozenPrimeDifferenceWeight n h * (maskFourierCoeff T h).re) + ε * (n : ℝ)
  linarith only [hBands, hTrim, hBudget]

/-- A fixed linear margin for the two remaining signed sums implies the
literal leased statement. -/
theorem frozenTargetOfTrimmedSignedFourier {δ : ℝ} (hδ : 0 < δ)
    (hRem : ∀ᶠ n : ℕ in atTop, Even n → (∃ m : ℕ, n = 6 * m) →
      frozenTrimmedSignedFourierSum n ≤ (n : ℝ) / 2304 - δ * (n : ℝ)) :
  (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
   have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I);
   have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5);
   have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
   have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)};
   have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ);
   have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8;
   have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ));
   have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9);
   have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11};
   have x11 : ℕ → (ℕ → Prop) → Set ℝ := fun (x11 : ℕ) (x12 : ℕ → Prop) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x4 x11 ^ (2 : ℕ) ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ x12 x14 ∧ |x13 - ↑x15 / ↑x14| ≤ ↑(x4 x11) ^ (2 : ℕ) / (↑x14 * ↑x11)};
   have x12 : ℕ → ℝ → ℝ := fun (x12 : ℕ) (x13 : ℝ) => ‖x3 x12 (x7 x12) x13‖ ^ (2 : ℕ);
   have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑x13 * ((1 : ℝ) + Real.log ↑x13) ^ (4 : ℕ);
   have x14 : Set ℝ → (ℝ → ℝ) → ℝ := fun (x14 : Set ℝ) (x15 : ℝ → ℝ) => intervalIntegral (x14.indicator x15) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∃ (x15 : ℕ), ∀ x16 ≥ x15, Even x16 → (∃ (x19 : ℕ), x16 = (6 : ℕ) * x19) → x14 ((x10 x16 \ x11 x16 fun (x20 : ℕ) => True) ∩ {x20 : ℝ | x13 x16 < x12 x16 x20}) (x12 x16) ≤ ↑x16 / (2304 : ℝ)) := by
  have hReady : ∀ᶠ n : ℕ in atTop, Even n → (∃ m : ℕ, n = 6 * m) →
      (∫ t in Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n, ‖frozenPrimeSpectrum n t‖^2) ≤
        (n : ℝ) / 2304 := by
    filter_upwards [eventually_unconditional_frozen_trimmed_signed_fourier hδ, hRem] with n hn h
    intro he hm
    linarith only [hn, h he hm]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hReady
  refine ⟨N, ?_⟩
  intro n hn he hm
  have h := hN n hn he hm
  rw [← setIntegral_indicator (measurable_primeRowMask n),
    ← intervalIntegral.integral_of_le zero_le_one] at h
  simp only [primeRowMask, primeRowArc, length, ImprovedPacketTail.packet,
    frozenPrimeSpectrum_eq_frozen, residualPolynomial_eq_sum] at h
  dsimp only
  simpa only [true_and] using h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integral_frozenPrimeCrossResidue_le_trim
#print axioms Goldbach.PrivateResearch.eventually_unconditional_frozen_trimmed_signed_fourier
#print axioms Goldbach.PrivateResearch.frozenTargetOfTrimmedSignedFourier

