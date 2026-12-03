import FrozenTrimmedSignedFourier
import LateFareyTraceLayer
import LateFareyLayerScale

open Filter Finset MeasureTheory
namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

/-- The trace bound applies on actual late-packet frequencies. The omitted
initial block costs a fixed power of log n, absorbed by the power saving. -/
theorem eventually_lateTraceStandardLayer {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ t in lateTraceStandardLayer n (shallowPacketDepth n)
      (23/50) (73/125), frozenPrimeTrace n (shallowPacketDepth n) t) ≤ ε*n := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_shallowPacketDepth_le,
    eventually_lateFareyLayer_bound hε] with n hn hj he
  exact (lateTraceStandardLayer_finite hn hj (23/50) (73/125)).trans he

/-- The dilated late packet spends exactly the same fraction of a period
above its threshold as the undilated packet of length k-j. -/
noncomputable def latePacketVolumeBound (n j : ℕ) : ℝ :=
  2 * (3340081/4000000 : ℝ)^(length n-j)

theorem latePacketVolume_le (n j : ℕ) :
    volume.real (Set.Ioc (0 : ℝ) 1 ∩ latePacketSet (length n) j) ≤ latePacketVolumeBound n j := by
  let m := length n-j
  let H := {t : ℝ | (m : ℝ)/2 < ImprovedPacketTail.packet m t}
  let f := H.indicator (fun _ => (1 : ℝ))
  have hHm : MeasurableSet H := (isOpen_lt continuous_const (by unfold ImprovedPacketTail.packet; fun_prop)).measurableSet
  have hPer : Function.Periodic f 1 := by
    intro t
    have hp : ImprovedPacketTail.packet m (t+1) = ImprovedPacketTail.packet m t := by
      simpa only [Int.cast_one] using packet_add_int m t 1
    simp only [f,H,Set.indicator,Set.mem_ofPred_eq,hp]
  have hInt (a b : ℝ) : IntervalIntegrable f volume a b :=
    ⟨intervalIntegrable_const.1.indicator hHm, intervalIntegrable_const.2.indicator hHm⟩
  have hScale : (∫ t in (0:ℝ)..1, f ((2:ℝ)^j*t)) = ∫ t in (0:ℝ)..1, f t := by
    rw [intervalIntegral.integral_comp_mul_left f (by positivity : (2:ℝ)^j ≠ 0)]
    simp only [mul_zero,mul_one,smul_eq_mul]
    have h := hPer.intervalIntegral_add_zsmul_eq ((2^j:ℕ):ℤ) 0 hInt
    have hPower : (((2^j : ℕ) : ℤ) : ℝ) = (2:ℝ)^j := by
      rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    simp only [zero_add, zsmul_eq_mul, mul_one] at h
    rw [hPower] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2:ℝ)^j ≠ 0), one_mul]
  have hEq : (fun t => f ((2:ℝ)^j*t)) = (latePacketSet (length n) j).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases ht : t ∈ latePacketSet (length n) j
    · exact (Set.indicator_of_mem (show (2:ℝ)^j*t ∈ H from ht) _).trans
        (Set.indicator_of_mem ht (fun _ => (1:ℝ))).symm
    · exact (Set.indicator_of_notMem (show (2:ℝ)^j*t ∉ H from ht) _).trans
        (Set.indicator_of_notMem ht (fun _ => (1:ℝ))).symm
  rw [hEq, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator (latePacketSet_measurable _ _), setIntegral_const, smul_eq_mul, mul_one] at hScale
  rw [hScale]
  have hChar : f = fun t => if (m:ℝ)/2 < ImprovedPacketTail.packet m t then (1:ℝ) else 0 := by
    funext t
    by_cases ht : (m:ℝ)/2 < ImprovedPacketTail.packet m t
    · rw [ite_eq_left ht]
      exact Set.indicator_of_mem (show t ∈ H from ht) _
    · rw [ite_eq_right ht]
      exact Set.indicator_of_notMem (show t ∉ H from ht) _
  rw [hChar]
  exact ImprovedPacketTail.half_tail m

noncomputable def lateTraceGlobalLayer (n j : ℕ) : Set ℝ :=
  (Set.Ioc 0 1 ∩ latePacketSet (length n) j) ∩
    {t | frozenPrimeTrace n j t ≤ n / ((1 + Real.log n) * latePacketVolumeBound n j)}

private theorem lateTraceGlobalLayer_measurable (n j : ℕ) :
    MeasurableSet (lateTraceGlobalLayer n j) :=
  (measurableSet_Ioc.inter (latePacketSet_measurable _ _)).inter
    (isClosed_le (frozenTrace_continuous_on_line n j) continuous_const).measurableSet

theorem lateTraceGlobalLayer_energy_le (n j : ℕ) :
    (∫ t in lateTraceGlobalLayer n j, frozenPrimeTrace n j t) ≤ n / (1 + Real.log n) := by
  let B := lateTraceGlobalLayer n j
  let K := latePacketVolumeBound n j
  let L := 1 + Real.log (n : ℝ)
  let Y := (n : ℝ)/(L*K)
  have hK : 0 < K := by dsimp [K, latePacketVolumeBound]; positivity
  have hL : 0 < L := by dsimp only [L]; linarith only [Real.log_natCast_nonneg n]
  have hY : 0 ≤ Y := div_nonneg (Nat.cast_nonneg _) (mul_nonneg hL.le hK.le)
  have hI : B ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1
  have hf : volume (Set.Ioc (0:ℝ) 1 ∩ latePacketSet (length n) j) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono Set.inter_subset_left)
  have hm : volume.real B ≤ K :=
    (measureReal_mono (show B ⊆ Set.Ioc 0 1 ∩ latePacketSet (length n) j from Set.inter_subset_left) hf).trans
      (latePacketVolume_le n j)
  have hConst : IntegrableOn (fun _ : ℝ => Y) B :=
    continuous_const.continuousOn.integrableOn_Icc.mono_set hI
  calc
    _ ≤ ∫ _t in B, Y := setIntegral_mono_on
      ((frozenTrace_continuous_on_line n j).continuousOn.integrableOn_Icc.mono_set hI)
      hConst (lateTraceGlobalLayer_measurable n j) (fun _ ht => ht.2)
    _ = volume.real B * Y := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ K * Y := mul_le_mul_of_nonneg_right hm hY
    _ = _ := by change K * ((n:ℝ)/(L*K)) = n/L; field_simp

/-- The second sum discards low projected energy on the entire interval,
and a further intermediate range on actual standard arcs. -/
noncomputable def lateTracePaid (n j : ℕ) : Set ℝ :=
  lateTraceGlobalLayer n j ∪ lateTraceStandardLayer n j (23/50) (73/125)

theorem lateTracePaid_measurable (n j : ℕ) : MeasurableSet (lateTracePaid n j) :=
  (lateTraceGlobalLayer_measurable n j).union (lateTraceStandardLayer_measurable n j _ _)

private theorem lateTracePaid_sub (n j : ℕ) : lateTracePaid n j ⊆ Set.Icc 0 1 := by
  intro t ht
  rcases ht with ht | ht
  · exact Set.Ioc_subset_Icc_self ht.1.1
  · exact Set.Ioc_subset_Icc_self ht.1.1.1

theorem eventually_lateTracePaid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ t in lateTracePaid n (shallowPacketDepth n),
      frozenPrimeTrace n (shallowPacketDepth n) t) ≤ ε*n := by
  have he := half_pos hε
  have hGrow : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_lateTraceStandardLayer he,
    hGrow.eventually_ge_atTop (1/(ε/2))] with n hStd hLog
  let j := shallowPacketDepth n
  let B := lateTraceGlobalLayer n j
  let A := lateTraceStandardLayer n j (23/50) (73/125)
  have hu : IntegrableOn (frozenPrimeTrace n j) (B ∪ A) :=
    (frozenTrace_continuous_on_line n j).continuousOn.integrableOn_Icc.mono_set (lateTracePaid_sub n j)
  have hSplit := setIntegral_sdiff (s := B ∪ A) (t := A)
    (lateTraceStandardLayer_measurable n j _ _) hu Set.subset_union_right
  have hsmall : (B ∪ A) \ A ⊆ B := by intro t ht; exact ht.1.elim id (fun ha => False.elim (ht.2 ha))
  have hBi : B ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1
  have hRest : (∫ t in (B ∪ A) \ A, frozenPrimeTrace n j t) ≤ ∫ t in B, frozenPrimeTrace n j t :=
    setIntegral_mono_set ((frozenTrace_continuous_on_line n j).continuousOn.integrableOn_Icc.mono_set hBi)
      (Eventually.of_forall (frozenTrace_nonnegative n j)) (Eventually.of_forall fun _ ht => hsmall ht)
  have hL : 0 < 1 + Real.log (n:ℝ) := by linarith only [Real.log_natCast_nonneg n]
  have hn := (div_le_iff₀ he).mp hLog
  have hG : (∫ t in B, frozenPrimeTrace n j t) ≤ (ε/2)*n := by
    apply (lateTraceGlobalLayer_energy_le n j).trans
    apply (div_le_iff₀ hL).mpr
    have h := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [h]
  change (∫ t in A, frozenPrimeTrace n j t) ≤ (ε/2)*n at hStd
  change (∫ t in B ∪ A, frozenPrimeTrace n j t) ≤ ε*n
  linarith only [hSplit, hRest, hG, hStd]

theorem integral_trace_difference_le_trim {T B : Set ℝ} (hT : MeasurableSet T)
    (hB : MeasurableSet B) (hTI : T ⊆ Set.Icc 0 1) (hBI : B ⊆ Set.Icc 0 1)
    (n j k : ℕ) :
    (∫ t in T, frozenPrimeTrace n j t - frozenPrimeTrace n k t) ≤
      (∫ t in T \ B, frozenPrimeTrace n j t - frozenPrimeTrace n k t) +
      (∫ t in B, frozenPrimeTrace n j t) := by
  let f := fun t => frozenPrimeTrace n j t - frozenPrimeTrace n k t
  have hc : Continuous f := (frozenTrace_continuous_on_line n j).sub (frozenTrace_continuous_on_line n k)
  have hi : IntegrableOn f T := hc.continuousOn.integrableOn_Icc.mono_set hTI
  have hJ : IntegrableOn (frozenPrimeTrace n j) B :=
    (frozenTrace_continuous_on_line n j).continuousOn.integrableOn_Icc.mono_set hBI
  have hs := setIntegral_sdiff (hT.inter hB) hi (Set.inter_subset_left : T ∩ B ⊆ T)
  have hEq : T \ (T ∩ B) = T \ B := by ext t; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [hEq] at hs
  have hPay : (∫ t in T ∩ B, f t) ≤ ∫ t in B, frozenPrimeTrace n j t := calc
    _ ≤ ∫ t in T ∩ B, frozenPrimeTrace n j t := setIntegral_mono_on
      (hi.mono_set Set.inter_subset_left) (hJ.mono_set Set.inter_subset_right) (hT.inter hB)
      (fun t _ => sub_le_self _ (frozenTrace_nonnegative n k t))
    _ ≤ _ := setIntegral_mono_set hJ (Eventually.of_forall (frozenTrace_nonnegative n j))
      (Eventually.of_forall fun _ ht => ht.2)
  change (∫ t in T, f t) ≤ (∫ t in T \ B, f t) + _
  linarith only [hs, hPay]

/-- Each sum uses the Fourier coefficient of its own remaining measurable set. -/
noncomputable def frozenBothTrimmedFourierSum (n : ℕ) : ℝ :=
  let j := shallowPacketDepth n
  let k := length n
  let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
  let G := dyadicOrbitAvoid j (smallOrbitBase n)
  let E := ((D ∩ G) ∩ earlyPacketSet j) \ frozenMediumStandardFarey n (23/50) (73/125)
  let T := (Set.Ioc (0 : ℝ) 1 ∩ (G ∩ latePacketSet k j)) \ lateTracePaid n j
  2 * (∑ h ∈ frozenPrimeCrossFrequencies n j,
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff E h).re) +
  2 * (∑ h ∈ intermediatePrimeDifferences n j k,
    frozenPrimeDifferenceWeight n h * (maskFourierCoeff T h).re)

theorem eventually_trimmedSum_le_bothTrimmed {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, frozenTrimmedSignedFourierSum n ≤ frozenBothTrimmedFourierSum n + ε*n := by
  filter_upwards [eventually_lateTracePaid hε, eventually_shallowPacketDepth_le] with n hPay hj
  let j := shallowPacketDepth n
  let k := length n
  let G := dyadicOrbitAvoid j (smallOrbitBase n)
  let T := Set.Ioc (0 : ℝ) 1 ∩ (G ∩ latePacketSet k j)
  let B := lateTracePaid n j
  have hT : MeasurableSet T := measurableSet_Ioc.inter
    ((dyadicOrbitAvoid_measurable j (smallOrbitBase_measurable n)).inter (latePacketSet_measurable k j))
  have hTI : T ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1
  have hBI : B ⊆ Set.Icc 0 1 := lateTracePaid_sub n j
  have h := integral_trace_difference_le_trim hT (lateTracePaid_measurable n j) hTI hBI n j k
  rw [integral_trace_difference_fourier hTI n hj,
    integral_trace_difference_fourier (Set.sdiff_subset.trans hTI) n hj] at h
  change (∫ t in B, frozenPrimeTrace n j t) ≤ ε*n at hPay
  unfold frozenTrimmedSignedFourierSum frozenBothTrimmedFourierSum
  dsimp only
  linarith only [h,hPay]

theorem eventually_frozenMask_le_bothTrimmed {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ t in Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n, ‖frozenPrimeSpectrum n t‖^2)
      ≤ frozenBothTrimmedFourierSum n + ε*n := by
  filter_upwards [eventually_unconditional_frozen_trimmed_signed_fourier (half_pos hε),
    eventually_trimmedSum_le_bothTrimmed (half_pos hε)] with n h1 h2
  linarith only [h1,h2]

/-- A fixed saving for the doubly trimmed sum supplies the exact hypothesis
of frozenTargetOfTrimmedSignedFourier, with half the original margin. -/
theorem eventually_previous_margin_of_bothTrimmed {δ : ℝ} (hδ : 0 < δ)
    (hRem : ∀ᶠ n : ℕ in atTop, Even n → (∃ m : ℕ, n = 6*m) →
      frozenBothTrimmedFourierSum n ≤ (n : ℝ)/2304 - δ*n) :
    ∀ᶠ n : ℕ in atTop, Even n → (∃ m : ℕ, n = 6*m) →
      frozenTrimmedSignedFourierSum n ≤ (n : ℝ)/2304 - (δ/2)*n := by
  filter_upwards [hRem, eventually_trimmedSum_le_bothTrimmed (half_pos hδ)] with n hCut hBudget
  intro he hm
  linarith only [hCut he hm, hBudget]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozenMask_le_bothTrimmed
#print axioms Goldbach.PrivateResearch.eventually_previous_margin_of_bothTrimmed

