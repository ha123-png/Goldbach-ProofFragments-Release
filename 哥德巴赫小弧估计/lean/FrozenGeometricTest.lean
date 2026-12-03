import SharpHalfPacketMeasure
import WideSmallRationalShell

open Filter MeasureTheory
open scoped Interval Topology

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)
open UnconditionalSmallDenominatorTail (frozenWideShell measurable_frozenWideShell
  eventually_frozenWideShell_energy)

/-- The strict half-height packet on the unit interval outside both frozen
rational exclusions. -/
noncomputable def frozenGeometricTest (n : ℕ) : Set ℝ :=
  Set.Ioc 0 1 ∩
    ({t | t ∉ exclusion n (cutoff n) (cutoff n) ∧ (1 / 2 : ℝ) <
        packet (length n) t / (length n : ℝ)} \
      exclusion n ((cutoff n) ^ 2) ((cutoff n : ℝ) ^ 2))

theorem measurable_frozenGeometricTest (n : ℕ) : MeasurableSet (frozenGeometricTest n) := by
  have hSmall : MeasurableSet (exclusion n (cutoff n) (cutoff n)) :=
    GoldbachGRHArcs.measurable_cap n (cutoff n) (cutoff n)
  have hLarge : MeasurableSet (exclusion n ((cutoff n) ^ 2) ((cutoff n : ℝ) ^ 2)) := by
    rw [← Nat.cast_pow]
    exact GoldbachGRHArcs.measurable_cap n ((cutoff n) ^ 2) ((cutoff n) ^ 2)
  have hPacket : Continuous (fun t => packet (length n) t / (length n : ℝ)) := by
    unfold packet
    fun_prop
  have hHalf : MeasurableSet {t : ℝ | (1 / 2 : ℝ) < packet (length n) t / (length n : ℝ)} :=
    (isOpen_lt continuous_const hPacket).measurableSet
  exact measurableSet_Ioc.inter ((hSmall.compl.inter hHalf).diff hLarge)

theorem frozenGeometricTest_subset_Ioc (n : ℕ) : frozenGeometricTest n ⊆ Set.Ioc 0 1 :=
  Set.inter_subset_left

theorem frozenGeometricTest_subset_Icc (n : ℕ) : frozenGeometricTest n ⊆ Set.Icc 0 1 :=
  (frozenGeometricTest_subset_Ioc n).trans Set.Ioc_subset_Icc_self

theorem frozenGeometricTest_half_packet {n : ℕ} {t : ℝ} (ht : t ∈ frozenGeometricTest n) :
    (length n : ℝ) / 2 < packet (length n) t := by
  have hp : 0 < (length n : ℝ) := by
    exact_mod_cast (show 0 < length n by unfold length; omega)
  have hNorm : (1 / 2 : ℝ) < packet (length n) t / (length n : ℝ) := ht.2.1.2
  have h := (lt_div_iff₀ hp).mp hNorm
  linarith only [h]

theorem eventually_frozenGeometricTest_measure_le :
    ∀ᶠ n : ℕ in atTop, volume.real (frozenGeometricTest n) ≤ (n : ℝ) ^ (-(1 / 10) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_relaxedHalfPacket_measure_sharp 0 (by norm_num : (0 : ℝ) < 1)] with n hn hPacket
  have hSub : frozenGeometricTest n ⊆ relaxedHalfPacketWindow (length n) 0 := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    change (length n : ℝ) / 2 - 0 < packet (length n) t
    simpa only [sub_zero] using frozenGeometricTest_half_packet ht
  have hFinite : volume (relaxedHalfPacketWindow (length n) 0) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left measure_Ioc_lt_top.ne
  calc
    _ ≤ volume.real (relaxedHalfPacketWindow (length n) 0) := measureReal_mono hSub hFinite
    _ ≤ (n : ℝ) ^ (-sharpHalfPacketExponent) := by simpa only [one_mul] using hPacket
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num [sharpHalfPacketExponent])

private theorem continuous_frozenGeometricEnergy (n : ℕ) :
    Continuous (fun t => ‖frozenCubePrimeLogSeries n t‖ ^ 2) := by
  simp_rw [frozenCubePrimeLogSeries_eq_sum]
  unfold primeSeriesPhase
  fun_prop

theorem frozenMask_eq_frozenGeometricTest_inter_height (n : ℕ) :
    Set.Ioc (0 : ℝ) 1 ∩ mask n = frozenGeometricTest n ∩
      {t | (n : ℝ) * (1 + Real.log n) ^ 4 < ‖frozenCubePrimeLogSeries n t‖ ^ 2} := by
  ext t
  simp only [frozenGeometricTest, mask, Set.mem_inter_iff]
  tauto

theorem frozen_maskEnergy_le_geometric (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
      ∫ t in frozenGeometricTest n, ‖frozenCubePrimeLogSeries n t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurable_mask n)]
  exact setIntegral_mono_set ((continuous_frozenGeometricEnergy n).integrableOn_Icc.mono_set
    (frozenGeometricTest_subset_Icc n)) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (fun _ ht => ⟨ht.1, ht.2.1⟩))

theorem frozen_geometricEnergy_le_mask_add_measure (n : ℕ) :
    (∫ t in frozenGeometricTest n, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) +
        ((n : ℝ) * (1 + Real.log n) ^ 4) * volume.real (frozenGeometricTest n) := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurable_mask n)]
  let S := Set.Ioc (0 : ℝ) 1 ∩ mask n
  let E := frozenGeometricTest n \ S
  let V (t : ℝ) := ‖frozenCubePrimeLogSeries n t‖ ^ 2
  let H : ℝ := (n : ℝ) * (1 + Real.log n) ^ 4
  have hSub : S ⊆ frozenGeometricTest n := by
    unfold S
    rw [frozenMask_eq_frozenGeometricTest_inter_height]
    exact Set.inter_subset_left
  have hS : MeasurableSet S := measurableSet_Ioc.inter (measurable_mask n)
  have hE : MeasurableSet E := (measurable_frozenGeometricTest n).diff hS
  have hI : IntegrableOn V (frozenGeometricTest n) volume :=
    (continuous_frozenGeometricEnergy n).integrableOn_Icc.mono_set (frozenGeometricTest_subset_Icc n)
  have hFinite : volume (frozenGeometricTest n) ≠ ⊤ :=
    measure_ne_top_of_subset (frozenGeometricTest_subset_Ioc n) measure_Ioc_lt_top.ne
  have hEfinite : volume E ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset hFinite
  have hLow (t : ℝ) (ht : t ∈ E) : V t ≤ H := by
    apply le_of_not_gt
    intro hh
    apply ht.2
    unfold S
    rw [frozenMask_eq_frozenGeometricTest_inter_height]
    exact ⟨ht.1, hh⟩
  have hDom : (∫ t in E, V t) ≤ ∫ _t in E, H :=
    setIntegral_mono_on (hI.mono_set Set.sdiff_subset) (integrableOn_const hEfinite) hE hLow
  have hSplit := setIntegral_sdiff hS hI hSub
  change (∫ t in E, V t) = (∫ t in frozenGeometricTest n, V t) - ∫ t in S, V t at hSplit
  change (∫ t in frozenGeometricTest n, V t) ≤ (∫ t in S, V t) + H * volume.real (frozenGeometricTest n)
  calc
    _ = (∫ t in S, V t) + ∫ t in E, V t := by linarith only [hSplit]
    _ ≤ (∫ t in S, V t) + ∫ _t in E, H := add_le_add le_rfl hDom
    _ = (∫ t in S, V t) + H * volume.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real E) H]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (measureReal_mono Set.sdiff_subset hFinite) (by dsimp only [H]; positivity))

theorem eventually_frozenGeometricTest_cutoff_error_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * (1 + Real.log n) ^ 4) * volume.real (frozenGeometricTest n) ≤ ε * (n : ℝ) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop 1
  have hSlow := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (show 0 < ε / 16 by positivity)
  filter_upwards [eventually_frozenGeometricTest_measure_le, eventually_ge_atTop (1 : ℕ),
    hLog, hc.eventually hSlow] with n hMeasure hn hLog hSmall
  let L := Real.log (n : ℝ)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : 1 ≤ L := hLog
  have hLower : 0 ≤ L := zero_le_one.trans hL
  have hFour : L ^ 4 ≤ (ε / 16) * (n : ℝ) ^ (1 / 10 : ℝ) := by
    change ‖Real.log (n : ℝ) ^ (4 : ℝ)‖ ≤ (ε / 16) * ‖(n : ℝ) ^ (1 / 10 : ℝ)‖ at hSmall
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hLower 4),
      Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _), L] using hSmall
  have hShift : (1 + L) ^ 4 ≤ ε * (n : ℝ) ^ (1 / 10 : ℝ) := by
    calc
      _ ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hL]) 4
      _ = 16 * L ^ 4 := by ring
      _ ≤ 16 * ((ε / 16) * (n : ℝ) ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hFour (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ((n : ℝ) * (1 + L) ^ 4) * (n : ℝ) ^ (-(1 / 10) : ℝ) :=
      mul_le_mul_of_nonneg_left hMeasure (by positivity)
    _ ≤ ((n : ℝ) * (ε * (n : ℝ) ^ (1 / 10 : ℝ))) * (n : ℝ) ^ (-(1 / 10) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hShift hn₀.le) (by positivity)
    _ = ε * (n : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (-(1 / 10) : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn₀, add_neg_cancel, Real.rpow_zero, mul_one]

theorem eventually_frozen_geometricEnergy_le_mask_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in frozenGeometricTest n, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
        (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) + ε * (n : ℝ) := by
  filter_upwards [eventually_frozenGeometricTest_cutoff_error_le hε] with n h
  exact (frozen_geometricEnergy_le_mask_add_measure n).trans (add_le_add le_rfl h)

/-- The geometric test after removing the paid wider rational shell. -/
noncomputable def frozenTrimmedGeometricTest (n : ℕ) : Set ℝ := frozenGeometricTest n \ frozenWideShell n

theorem measurable_frozenTrimmedGeometricTest (n : ℕ) : MeasurableSet (frozenTrimmedGeometricTest n) :=
  (measurable_frozenGeometricTest n).diff (measurable_frozenWideShell n)

theorem frozenTrimmedGeometricTest_subset_Icc (n : ℕ) : frozenTrimmedGeometricTest n ⊆ Set.Icc 0 1 :=
  Set.sdiff_subset.trans (frozenGeometricTest_subset_Icc n)

theorem frozenTrimmedGeometricTest_half_packet {n : ℕ} {t : ℝ} (ht : t ∈ frozenTrimmedGeometricTest n) :
    (length n : ℝ) / 2 < packet (length n) t := frozenGeometricTest_half_packet ht.1

theorem eventually_frozenTrimmedGeometricTest_measure_le :
    ∀ᶠ n : ℕ in atTop, volume.real (frozenTrimmedGeometricTest n) ≤ (n : ℝ) ^ (-(1 / 10) : ℝ) := by
  filter_upwards [eventually_frozenGeometricTest_measure_le] with n h
  exact (measureReal_mono Set.sdiff_subset
    (measure_ne_top_of_subset (frozenGeometricTest_subset_Ioc n) measure_Ioc_lt_top.ne)).trans h

theorem frozenTrimmedGeometricTest_not_mem_wide_cap {n : ℕ} {t : ℝ}
    (ht : t ∈ frozenTrimmedGeometricTest n) :
    let Q := cutoff n
    let H := 3 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ * (n.sqrt + 1) + 3 * Q
    t ∉ GoldbachGRHArcs.cap n Q H := by
  dsimp only
  intro hWide
  apply ht.2
  refine ⟨frozenGeometricTest_subset_Icc n ht.1, hWide, ?_⟩
  change t ∉ GoldbachGRHArcs.cap n ((cutoff n) ^ 2) ((cutoff n) ^ 2)
  intro hInner
  apply ht.1.2.2
  rw [← Nat.cast_pow]
  exact hInner

/-- The original test and the trimmed geometric test differ by sublinear
energy in either direction. -/
theorem eventually_frozenTrimmedGeometricTest_energy_compare {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let A := ∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t
      let B := ∫ t in frozenTrimmedGeometricTest n, ‖frozenCubePrimeLogSeries n t‖ ^ 2
      A ≤ B + ε * (n : ℝ) ∧ B ≤ A + ε * (n : ℝ) := by
  filter_upwards [eventually_frozen_geometricEnergy_le_mask_add hε,
    eventually_frozenWideShell_energy hε] with n hGeo hWide
  let V (t : ℝ) := ‖frozenCubePrimeLogSeries n t‖ ^ 2
  let D := frozenGeometricTest n
  let W := frozenWideShell n
  have hV := continuous_frozenGeometricEnergy n
  have hDInt : IntegrableOn V D volume := hV.integrableOn_Icc.mono_set (frozenGeometricTest_subset_Icc n)
  have hWInt : IntegrableOn V W volume := hV.integrableOn_Icc.mono_set
    (show W ⊆ Set.Icc 0 1 from Set.inter_subset_left)
  have hRemove : (∫ t in D ∩ W, V t) ≤ ∫ t in W, V t :=
    setIntegral_mono_set hWInt (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall Set.inter_subset_right)
  have hSet : D \ (D ∩ W) = frozenTrimmedGeometricTest n := by
    ext t
    change t ∈ D \ (D ∩ W) ↔ t ∈ D \ W
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hSplit := setIntegral_sdiff ((measurable_frozenGeometricTest n).inter (measurable_frozenWideShell n))
    hDInt (show D ∩ W ⊆ D from Set.inter_subset_left)
  rw [hSet] at hSplit
  have hLower := frozen_maskEnergy_le_geometric n
  refine ⟨?_, ?_⟩
  · linarith only [hLower, hSplit, hRemove, hWide]
  · exact (setIntegral_mono_set hDInt (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (show frozenTrimmedGeometricTest n ⊆ D from Set.sdiff_subset))).trans hGeo

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.measurable_frozenGeometricTest
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_frozenGeometricTest_measure_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozen_maskEnergy_le_geometric
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_frozen_geometricEnergy_le_mask_add
#print axioms Goldbach.PrivateResearch.FrozenFarey.measurable_frozenTrimmedGeometricTest
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTrimmedGeometricTest_not_mem_wide_cap
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_frozenTrimmedGeometricTest_energy_compare
