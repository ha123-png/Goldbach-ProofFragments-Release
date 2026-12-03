import StaticLongConductorBudget
import UnconditionalHighestPrimePeaks

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)
open UnconditionalSmallDenominatorTail (frozenQ eventually_highestFrozenPrimePeaks_energy_le)

private noncomputable def energy (n : ℕ) (t : ℝ) : ℝ :=
  ‖frozenCubePrimeLogSeries n t‖ ^ 2

noncomputable def intermediateCenterLower (n : ℕ) : ℝ :=
  (n : ℝ) ^ (28 / 25 : ℝ) / (1 + Real.log n) ^ 3

noncomputable def highestPrimeSquareHeight (n : ℕ) : ℝ :=
  ((n : ℝ) / (Real.log n) ^ 100) ^ 2

/-- Retain intermediate center heights in a given numerator family. -/
noncomputable def intermediatePeakNumeratorsWithin (n q : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact (S.filter (fun a : ℕ => intermediateCenterLower n < energy n ((a : ℝ) / q))).filter
    (fun a : ℕ => energy n ((a : ℝ) / q) ≤ 2 * highestPrimeSquareHeight n)

theorem mem_intermediatePeakNumeratorsWithin (n q a : ℕ) (S : Finset ℕ) :
    a ∈ intermediatePeakNumeratorsWithin n q S ↔
      a ∈ S ∧
      intermediateCenterLower n < ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 ∧
      ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 ≤ 2 * highestPrimeSquareHeight n := by
  classical
  constructor
  · intro h
    obtain ⟨hLower,hUpper⟩ := mem_filter.mp h
    obtain ⟨hSelected,hStrict⟩ := mem_filter.mp hLower
    exact ⟨hSelected,hStrict,hUpper⟩
  · rintro ⟨hSelected,hStrict,hUpper⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hSelected,hStrict⟩,hUpper⟩

/-- Use the original static geometric selection and retain only the
intermediate center heights. -/
noncomputable def staticIntermediatePeakNumerators (n q : ℕ) : Finset ℕ :=
  intermediatePeakNumeratorsWithin n q (selectedNumerators n q)

private theorem mem_intermediate (n q a : ℕ) :
    a ∈ staticIntermediatePeakNumerators n q ↔
      a ∈ selectedNumerators n q ∧
      intermediateCenterLower n < energy n ((a : ℝ) / q) ∧
      energy n ((a : ℝ) / q) ≤ 2 * highestPrimeSquareHeight n :=
  mem_intermediatePeakNumeratorsWithin n q a (selectedNumerators n q)

private theorem continuous_energy (n : ℕ) : Continuous (energy n) := by
  unfold energy frozenCubePrimeLogSeries fullPrimeLogSeries cubePrefixPrimeLogSeries primeSeriesPhase
  fun_prop

private theorem selected_center_valid (n : ℕ) (z : ℕ × ℕ) (hz : z ∈ selectedCenters n) :
    n / enlargedCutoff n < z.1 ∧ z.1 ≤ n ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
  classical
  rcases z with ⟨q,a⟩
  obtain ⟨hq,ha⟩ := mem_selectedCenters.mp hz
  have hr := (mem_filter.mp (mem_filter.mp ha).1)
  exact ⟨(mem_Ioc.mp hq).1, (mem_Ioc.mp hq).2, (mem_range.mp hr.1).le, hr.2⟩

private theorem log_square_error_le_linear {e : ℝ} (he : 0 ≤ e) (n : ℕ) :
    e * (n : ℝ) / (1 + Real.log n) ^ 2 ≤ e * n := by
  apply div_le_self (mul_nonneg he (Nat.cast_nonneg n))
  nlinarith only [Real.log_natCast_nonneg n, sq_nonneg (Real.log n)]

private theorem eventually_low_center_cost_le {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) ^ (-(3 / 25) : ℝ) * intermediateCenterLower n ≤ e * n := by
  have hLarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (2 / e)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLarge] with n hn hLog
  let L := 1 + Real.log (n : ℝ)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hLarge' : 2 ≤ e * L := by
    change 2 / e ≤ Real.log (n : ℝ) at hLog
    have h := (div_le_iff₀ he).mp hLog
    dsimp [L]
    linarith only [h, he]
  have hCube : L ≤ L ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 3)
  calc
    _ = 2 * ((n : ℝ) ^ (-(3 / 25) : ℝ) * (n : ℝ) ^ (28 / 25 : ℝ)) / L ^ 3 := by
      dsimp only [L, intermediateCenterLower]
      ring
    _ = 2 * (n : ℝ) / L ^ 3 := by
      rw [← Real.rpow_add hn0]
      norm_num
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < L ^ 3)).mpr (by
      have h2 := hLarge'.trans (mul_le_mul_of_nonneg_left hCube he.le)
      calc
        _ ≤ (e * L ^ 3) * n := mul_le_mul_of_nonneg_right h2 hn0.le
        _ = e * n * L ^ 3 := by ring)

set_option maxRecDepth 2048 in
private theorem low_point_cell_le {n : ℕ} (z : ℕ × ℕ) (S : Finset ℕ) (E : Set ℝ)
    (hE : MeasurableSet E) (hLow : ∀ t ∈ E, energy n t ≤ highestPrimeSquareHeight n)
    (hA : z.2 ∈ S) :
    (∫ t in (Set.Ioc (0 : ℝ) 1 ∩ dirichletCell n z), E.indicator (energy n) t) ≤
      (if z.2 ∈ intermediatePeakNumeratorsWithin n z.1 S then
        staticDirichletWidth n z.1 * energy n ((z.2 : ℝ) / z.1) else 0) +
      staticDirichletWidth n z.1 * intermediateCenterLower n +
      ∫ t in dirichletCell n z, |energy n t - energy n ((z.2 : ℝ) / z.1)| := by
  classical
  rcases z with ⟨q,a⟩
  let c := (a : ℝ) / q
  let X := dirichletCell n (q,a)
  let Y := (Set.Ioc (0 : ℝ) 1 ∩ X) ∩ E
  let R := ∫ t in X, |energy n t - energy n c|
  have hW : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
  have hB : 0 ≤ intermediateCenterLower n := by unfold intermediateCenterLower; positivity
  have hY : MeasurableSet Y := (measurableSet_Ioc.inter (measurable_dirichletCell _ _)).inter hE
  have hYX : Y ⊆ X := fun _ ht => ht.1.2
  have hX : X = Set.Icc (c - 1 / (((n : ℝ) + 1) * (q : ℝ)))
      (c + 1 / (((n : ℝ) + 1) * (q : ℝ))) := by
    ext t
    change |t - c| ≤ _ ↔ _ ≤ t ∧ t ≤ _
    rw [abs_le]
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith only [hl,hr]
  have hInt : IntegrableOn (energy n) X volume := by
    rw [hX]
    exact (continuous_energy n).integrableOn_Icc
  have hVarInt : IntegrableOn (fun t => |energy n t - energy n c|) X volume := by
    rw [hX]
    exact ((continuous_energy n).sub continuous_const).abs.integrableOn_Icc
  have hVar : ∫ t in Y, energy n t ≤ staticDirichletWidth n q * energy n c + R := by
    apply (setIntegral_mono_set hInt (Eventually.of_forall (fun t => sq_nonneg
      ‖frozenCubePrimeLogSeries n t‖)) (Eventually.of_forall hYX)).trans
    exact dirichletCell_integralEnergy_le_center_add_variation n q a
  rw [setIntegral_indicator hE]
  change (∫ t in Y, energy n t) ≤
    (if a ∈ intermediatePeakNumeratorsWithin n q S then
      staticDirichletWidth n q * energy n c else 0) +
    staticDirichletWidth n q * intermediateCenterLower n + R
  by_cases hTop : energy n c ≤ 2 * highestPrimeSquareHeight n
  · by_cases hBottom : intermediateCenterLower n < energy n c
    · rw [ite_eq_left ((mem_intermediatePeakNumeratorsWithin n q a S).mpr ⟨hA,hBottom,hTop⟩)]
      linarith only [hVar, mul_nonneg hW hB]
    · have hNo : a ∉ intermediatePeakNumeratorsWithin n q S :=
        fun h => hBottom ((mem_intermediatePeakNumeratorsWithin n q a S).mp h).2.1
      rw [ite_eq_right hNo, zero_add]
      exact hVar.trans (add_le_add (mul_le_mul_of_nonneg_left (le_of_not_gt hBottom) hW) le_rfl)
  · have hNo : a ∉ intermediatePeakNumeratorsWithin n q S :=
      fun h => hTop ((mem_intermediatePeakNumeratorsWithin n q a S).mp h).2.2
    rw [ite_eq_right hNo, zero_add]
    have hOnlyVar : ∫ t in Y, energy n t ≤ R := by
      calc
        _ ≤ ∫ t in Y, |energy n t - energy n c| := by
          apply setIntegral_mono_on (hInt.mono_set hYX) (hVarInt.mono_set hYX) hY
          intro t ht
          have hle := hLow t ht.2
          linarith only [hle, lt_of_not_ge hTop, neg_abs_le (energy n t - energy n c)]
        _ ≤ _ := setIntegral_mono_set hVarInt (Eventually.of_forall (fun _ => abs_nonneg _))
          (Eventually.of_forall hYX)
    linarith only [hOnlyVar, mul_nonneg hW hB]

set_option maxRecDepth 2048 in
/-- A covered region below the actual spectrum cap pays only intermediate
center heights and an arbitrarily small linear error. -/
theorem eventually_lowPoints_energy_le_intermediate_center_sum {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Z : Finset (ℕ × ℕ), Z ⊆ selectedCenters n →
      ∀ A : ℕ → Finset ℕ, (∀ z ∈ Z, z.2 ∈ A z.1) →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioc 0 1 →
      (∀ t ∈ E, ‖frozenCubePrimeLogSeries n t‖ ^ 2 ≤ highestPrimeSquareHeight n) →
      (∀ t ∈ E, ∃ z ∈ Z, t ∈ dirichletCell n z) →
      (∫ t in E, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
        (∑ z ∈ Z, if z.2 ∈ intermediatePeakNumeratorsWithin n z.1 (A z.1) then
          staticDirichletWidth n z.1 * ‖frozenCubePrimeLogSeries n ((z.2 : ℝ) / z.1)‖ ^ 2 else 0) +
        ε * (n : ℝ) := by
  classical
  let e := ε / 2
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventually_frozen_large_dirichlet_centers_variation_le he,
    eventually_selectedCenters_total_width_le, eventually_low_center_cost_le he]
    with n hVar hWidth hLowCost
  intro Z hZ A hA E hE hEI hLow hCover
  let R (z : ℕ × ℕ) := ∫ t in dirichletCell n z, |energy n t - energy n ((z.2 : ℝ) / z.1)|
  have hI : IntegrableOn (energy n) (Set.Ioc (0 : ℝ) 1) volume :=
    ((continuous_energy n).intervalIntegrable 0 1).1
  have hTotalWidth : (∑ z ∈ Z, staticDirichletWidth n z.1) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hZ (fun z _ _ => by unfold staticDirichletWidth; positivity)).trans
      hWidth
  have hVolume : (∑ z ∈ Z, staticDirichletWidth n z.1 * intermediateCenterLower n) ≤ e * n := by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right hTotalWidth (by unfold intermediateCenterLower; positivity)).trans
      hLowCost
  have hVariation : (∑ z ∈ Z, R z) ≤ e * n :=
    (hVar Z (fun z hz => selected_center_valid n z (hZ hz))).trans (log_square_error_le_linear he.le n)
  have hCells := covered_integral_le_dirichletCells n Z hE hEI (fun _ => sq_nonneg _) hI hCover
  have hSum := hCells.trans (sum_le_sum (fun z hz => low_point_cell_le z (A z.1) E hE hLow (hA z hz)))
  simp only [sum_add_distrib] at hSum
  change (∫ t in E, energy n t) ≤
    (∑ z ∈ Z, if z.2 ∈ intermediatePeakNumeratorsWithin n z.1 (A z.1) then
      staticDirichletWidth n z.1 * energy n ((z.2 : ℝ) / z.1) else 0) +
    (∑ z ∈ Z, staticDirichletWidth n z.1 * intermediateCenterLower n) + ∑ z ∈ Z, R z at hSum
  change (∫ t in E, energy n t) ≤
    (∑ z ∈ Z, if z.2 ∈ intermediatePeakNumeratorsWithin n z.1 (A z.1) then
      staticDirichletWidth n z.1 * energy n ((z.2 : ℝ) / z.1) else 0) + ε * (n : ℝ)
  have hEN : 2 * (e * (n : ℝ)) = ε * n := by dsimp only [e]; ring
  exact hSum.trans (by linarith only [hVolume, hVariation, hEN])

set_option maxRecDepth 2048 in
private theorem eventually_mask_energy_le_intermediate_selected {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (energy n) t) ≤
        staticPrimitiveSelectedEnergy n (longDenominators n) (staticIntermediatePeakNumerators n) +
          ε * (n : ℝ) := by
  classical
  let e := ε / 3
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventually_long_uncovered_energy_le he, eventually_longCovered_has_selected_center,
    eventually_highestFrozenPrimePeaks_energy_le he,
    eventually_lowPoints_energy_le_intermediate_center_sum he] with n hUncovered hCover hHigh hCells
  let D := Set.Ioc (0 : ℝ) 1 ∩ mask n
  let W := longCovered n
  let E := W ∩ {t : ℝ | energy n t ≤ highestPrimeSquareHeight n}
  let H := D ∩ {t : ℝ | highestPrimeSquareHeight n < energy n t}
  let Z := selectedCenters n
  let C (z : ℕ × ℕ) := if z.2 ∈ staticIntermediatePeakNumerators n z.1 then
    staticDirichletWidth n z.1 * energy n ((z.2 : ℝ) / z.1) else 0
  have hD : MeasurableSet D := measurableSet_Ioc.inter (measurable_mask n)
  have hW : MeasurableSet W := hD.inter (measurable_reducedRowCover ..)
  have hE : MeasurableSet E := hW.inter (isClosed_le (continuous_energy n) continuous_const).measurableSet
  have hH : MeasurableSet H := hD.inter (isOpen_lt continuous_const (continuous_energy n)).measurableSet
  have hWD : W ⊆ D := Set.inter_subset_left
  have hEI : E ⊆ Set.Ioc 0 1 :=
    Set.inter_subset_left.trans (hWD.trans Set.inter_subset_left)
  have hI : IntegrableOn (energy n) (Set.Ioc (0 : ℝ) 1) volume :=
    ((continuous_energy n).intervalIntegrable 0 1).1
  have hDH : H ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1
  have hCap : ∀ t ∈ H, t ∉ GoldbachGRHArcs.cap n (frozenQ n ^ 2) (frozenQ n ^ 2) := by
    intro t ht
    simpa only [GoldbachGRHArcs.cap, GoldbachFourthGeometry.wide, exclusion, frozenQ,
      cutoff, Nat.cast_pow] using ht.1.2.1.2
  have hPacket : ∀ t ∈ H, (length n : ℝ) / 2 < packet (length n) t := by
    intro t ht
    have hlen : 0 < (length n : ℝ) := by
      exact_mod_cast (show 0 < length n by unfold length; omega)
    have hh := (lt_div_iff₀ hlen).mp ht.1.2.1.1.2
    linarith only [hh]
  have hPeak : ∀ t ∈ H, (n : ℝ) / (Real.log n)^100 < ‖frozenCubePrimeLogSeries n t‖ := by
    intro t ht
    exact lt_of_not_ge (fun h => (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 2)) ht.2)
  have hUpper : (∫ t in W \ E, energy n t) ≤ e * n := by
    apply (setIntegral_mono_set ((continuous_energy n).integrableOn_Icc.mono_set hDH)
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall ?_)).trans
      (hHigh H hH hDH hCap hPacket hPeak)
    intro t ht
    change t ∈ D ∧ highestPrimeSquareHeight n < energy n t
    exact ⟨hWD ht.1, lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)⟩
  have hMiddle : (∫ t in D \ W, energy n t) ≤ e * n :=
    hUncovered.trans (log_square_error_le_linear he.le n)
  have hSumC : (∑ z ∈ Z, C z) =
      staticPrimitiveSelectedEnergy n (longDenominators n) (staticIntermediatePeakNumerators n) := by
    rw [selectedCenters_sum, staticPrimitiveSelectedEnergy]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    simp only [C, ← sum_filter]
    apply sum_congr
    · ext a
      constructor
      · exact fun ha => (mem_filter.mp ha).2
      · exact fun ha => mem_filter.mpr ⟨((mem_intermediate n q a).mp ha).1,ha⟩
    · intro a _
      rfl
  have hIn (z : ℕ × ℕ) (hz : z ∈ Z) : z.2 ∈ selectedNumerators n z.1 := by
    rcases z with ⟨q,a⟩
    exact (mem_selectedCenters.mp hz).2
  have hInside := hCells Z Subset.rfl (selectedNumerators n) hIn E hE hEI
    (fun _ ht => ht.2) (fun t ht => hCover t ht.1)
  change (∫ t in E, energy n t) ≤ (∑ z ∈ Z, C z) + e * n at hInside
  rw [hSumC] at hInside
  have hSplitD := setIntegral_sdiff hW (hI.mono_set (show D ⊆ Set.Ioc 0 1 from Set.inter_subset_left)) hWD
  have hSplitW := setIntegral_sdiff hE (hI.mono_set (hWD.trans
    (show D ⊆ Set.Ioc 0 1 from Set.inter_subset_left))) (show E ⊆ W from Set.inter_subset_left)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurable_mask n)]
  change (∫ t in D, energy n t) ≤ _
  have hEN : 3 * (e * (n : ℝ)) = ε * n := by dsimp only [e]; ring
  linarith only [hSplitD, hSplitW, hMiddle, hUpper, hInside, hEN]

/-- The high-conductor covariance controls any subfamily of the original
static selection with an arbitrarily small linear error. -/
theorem eventually_selectedEnergy_le_highConductor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ longDenominators n, A q ⊆ selectedNumerators n q) →
      staticPrimitiveSelectedEnergy n (longDenominators n) A ≤
        staticLongHighConductorRemainder n A + ε * (n : ℝ) := by
  classical
  let e := ε / 2
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventually_long_staticPrimitiveSelectedEnergy_le_signedPairs_add he,
    eventually_selectedNumerators_density, eventually_staticLongShortConductorEnergy_abs_le he]
    with n hPairs hDensity hShort
  intro A hSubset
  have hRatio (q : ℕ) (hq : q ∈ longDenominators n) :
      staticPrimitiveRatio q (A q) ≤ (n : ℝ) ^ (-(7 / 100) : ℝ) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hSubset q hq))) (Nat.cast_nonneg _)).trans
      (hDensity q hq)
  have hP := hPairs A (fun q hq => (hSubset q hq).trans (filter_subset ..)) hRatio
  have hS := hShort A (by
    intro q hq a ha
    exact (mem_filter.mp (hSubset q hq ha)).2.1)
  have hSL := (le_abs_self _).trans (hS.trans (log_square_error_le_linear he.le n))
  unfold staticLongHighConductorRemainder
  have hErr := log_square_error_le_linear he.le n
  have hEN : 2 * (e * (n : ℝ)) = ε * n := by dsimp only [e]; ring
  linarith only [hP, hSL, hErr, hEN]

/-- After paying the actual highest peaks, only the signed high-conductor
energy at intermediate static centers remains. -/
theorem eventually_mask_energy_le_intermediate_highConductor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticLongHighConductorRemainder n (staticIntermediatePeakNumerators n) + ε * (n : ℝ) := by
  filter_upwards [eventually_mask_energy_le_intermediate_selected (half_pos hε),
    eventually_selectedEnergy_le_highConductor (half_pos hε)] with n hSelect hSigned
  have hBound := hSigned (staticIntermediatePeakNumerators n)
    (fun q _ _ ha => ((mem_intermediate n q _).mp ha).1)
  change (∫ t in (0 : ℝ)..1, (mask n).indicator (energy n) t) ≤ _
  linarith only [hSelect, hBound]

/-- A fixed linear margin for the intermediate signed sum implies the leased statement. -/
theorem frozenTargetOfIntermediateHighConductorMargin {c : ℝ} (hc : c < 1 / 2304)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6 * k) →
      staticLongHighConductorRemainder n (staticIntermediatePeakNumerators n) ≤ c * (n : ℝ)) :
    leasedStatement := by
  let ε : ℝ := 1 / 2304 - c
  have hε : 0 < ε := sub_pos.mpr hc
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_intermediate_highConductor hε, hRows]
    with n hEnergy hSigned
  intro he h6
  have hEq : c * (n : ℝ) + ε * n = n / 2304 := by dsimp only [ε]; ring
  linarith only [hEnergy, hSigned he h6, hEq]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_lowPoints_energy_le_intermediate_center_sum
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_selectedEnergy_le_highConductor
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_intermediate_highConductor
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfIntermediateHighConductorMargin
