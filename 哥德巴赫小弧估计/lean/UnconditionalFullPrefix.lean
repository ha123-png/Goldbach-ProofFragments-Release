import UnconditionalDirichletPrefix
import UnconditionalSmallDenominatorTail

open Filter Finset MeasureTheory
open scoped Topology

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

open GoldbachGRHArcs GoldbachBeaumontParameters BeaumontLowScales
open ImprovedPacketTail (length packet)

private theorem frozenQ_tendsto : Tendsto frozenQ atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_ge_atTop (2^B : ℕ)] with n hn
  have h : B ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by omega)
  exact h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

private theorem eventually_full_prefix_parameters :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 2^49 ≤ frozenQ n ∧ frozenQ n ≤ denominatorCutoff n ∧
      frozenQ n ^ 2 ≤ n.sqrt + 1 ∧ denominatorCutoff n ≤ n.sqrt ∧
      0 ≤ packetRadius n ∧ packetRadius n ≤ (1/2 : ℝ) ∧
      ((n.sqrt + 1 : ℕ) : ℝ) / n ≤ packetRadius n ∧
      1 + Real.log (n : ℝ) ≤ (logScale n : ℝ) ∧
      4 * (logScale n : ℝ)^2 ≤ (n : ℝ)^(1/6 : ℝ) ∧
      totalSpectrumError n (denominatorCutoff n) (packetRadius n) ≤
        12288 * (n : ℝ) / (logScale n : ℝ)^4 := by
  filter_upwards [eventually_prefix_error, eventually_progression_power,
    eventually_logScale_power_le 8, eventually_logScale_power_le 2000,
    eventually_ge_atTop (100 : ℕ), frozenQ_tendsto.eventually_ge_atTop (2^49),
    logScale_tendsto.eventually_ge_atTop 32,
    eventually_mul_logScale_power_le_rpow 4 (by norm_num) 2 (1/6) (by norm_num)]
    with n hEP hProg hQpow hPpow hn hQ hg32 hCube
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hl : Nat.log 2 (n+2) ≤ logScale n := Nat.log_mono_right (by omega)
  have hQP : frozenQ n ≤ denominatorCutoff n :=
    (Nat.pow_le_pow_left hl 2).trans (Nat.pow_le_pow_right (logScale_pos n) (by decide : 2 ≤ 1000))
  have hQsqrt : frozenQ n ^ 2 ≤ n.sqrt + 1 := by
    have hsq : (frozenQ n ^ 2)^2 ≤ n := by
      unfold frozenQ
      simp only [← pow_mul]
      exact (Nat.pow_le_pow_left hl 8).trans hQpow
    exact (Nat.le_sqrt'.mpr hsq).trans (Nat.le_succ _)
  have hPsqrt : denominatorCutoff n ≤ n.sqrt := by
    apply Nat.le_sqrt'.mpr
    simpa only [denominatorCutoff, ← pow_mul] using hPpow
  have hProg1 : 1 ≤ progressionWindow n := by
    exact_mod_cast ((Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 17/36)).trans hProg)
  have hR : 4 ≤ approximationBound n := by
    have hdiv : 24 * progressionWindow n ≤ approximationBound n := Nat.mul_div_le _ _
    omega
  obtain ⟨hδ0, hδhalf, _⟩ := packetRadius_bounds hR
  have hWidth : ((n.sqrt + 1 : ℕ) : ℝ) / n ≤ packetRadius n := by
    have hR0 : 0 < (approximationBound n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRle : (approximationBound n : ℝ) ≤ window n := by
      exact_mod_cast (Nat.div_le_self (window n) (logScale n ^ 2000))
    calc
      _ ≤ 2 / (window n : ℝ) := rounded_height_div_le_two_div_sqrtFloor (by omega)
      _ ≤ _ := by
        unfold packetRadius
        linarith only [one_div_le_one_div_of_le hR0 hRle,
          show (2 : ℝ) / window n = 1 / window n + 1 / window n by ring]
  have hL : 1 + Real.log (n : ℝ) ≤ (logScale n : ℝ) := by
    have hmargin := natural_log_margin (by omega : 0 < n) hg32
    have hlarge : (n : ℝ) ≤ 64 * (scale n : ℝ) := by
      simp only [scale, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hn0]
    linarith only [hmargin, Real.log_le_log hn0 hlarge]
  refine ⟨hn1,hQ,hQP,hQsqrt,hPsqrt,hδ0,hδhalf,hWidth,hL,hCube,?_⟩
  have hE := hEP n (by unfold scale; omega) (by unfold scale; omega)
  calc
    _ ≤ 4096 * (scale n : ℝ) / (logScale n : ℝ)^4 := hE
    _ = _ := by simp only [scale, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- The whole exact Dirichlet prefix up to the Beaumont cutoff has eventually
arbitrarily small square energy on the half-high frozen outer mask. -/
theorem eventually_full_dirichletPrefix_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc 0 1 →
      (∀ t ∈ E, t ∉ cap n (frozenQ n ^ 2) (frozenQ n ^ 2)) →
      (∀ t ∈ E, (length n : ℝ)/2 < packet (length n) t) →
      dirichletPrefixEnergy n (denominatorCutoff n) E (frozenCubePrimeLogSeries n) ≤ ε * (n : ℝ) := by
  obtain ⟨C,D,hC,hD,hBudget⟩ := dirichletPrefix_full_energy_le
  let e := ε / 4
  have he : 0 < e := by unfold e; positivity
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).comp logScale_tendsto
  have hQLog := (tendsto_natCast_atTop_atTop (R := ℝ)).comp frozenQ_tendsto
  have hRoot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hDecay :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/24000)).comp hQLog
  filter_upwards [eventually_full_prefix_parameters,
    hLog.eventually_ge_atTop (max 1 (8*12288/e)),
    hQLog.eventually_ge_atTop (max 1 (4*D/e)),
    hRoot.eventually_ge_atTop (2/e),
    hDecay.eventually_lt_const (show 0 < e/(8*C) by positivity)]
    with n hParam hg hQGrow hRootN hDecayN
  intro E hE hEI hCut hHigh
  obtain ⟨hn,hQ,hQP,hQW,hPsqrt,hδ,hδhalf,hWidth,hL,hCube,hRes⟩ := hParam
  let Q := frozenQ n
  let g : ℝ := logScale n
  let u := (n : ℝ)^(1/3 : ℝ)
  let s := Real.sqrt (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hg1 : 1 ≤ g := (le_max_left _ _).trans hg
  have hq1 : (1 : ℝ) ≤ Q := (le_max_left _ _).trans hQGrow
  have hRaw := hBudget (by omega : 0 < n) hQ hQP (Nat.le_self_pow (by decide : 2 ≠ 0) Q)
    hQW (hPsqrt.trans (Nat.sqrt_le_self n)) hδ hδhalf hWidth E hE hCut hHigh
  have hFrozen := dirichletPrefix_frozen_energy_le_full_add_prefix hPsqrt E hEI
  have hModelEq : 4 * D * (n : ℝ) * Q / ((Q ^ 2 : ℕ) : ℝ) = 4 * D * n / Q := by
    push_cast
    field_simp [(zero_lt_one.trans_le hq1).ne']
  have hVarSmall : 8 * totalSpectrumError n (denominatorCutoff n) (packetRadius n) ≤ e * n := by
    apply (mul_le_mul_of_nonneg_left hRes (by norm_num : 0 ≤ (8:ℝ))).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hg1) 4)).mpr
    have hg4 : g ≤ g^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hg1 (by decide : 1 ≤ 4)
    have hScale : 8 * 12288 / e ≤ g := (le_max_right _ _).trans hg
    have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp (hScale.trans hg4)) hn0.le
    nlinarith only [hp]
  have hSmall : 4 * D * (n : ℝ) / Q ≤ e * n := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hq1)).mpr
    have hScale : 4 * D / e ≤ (Q : ℝ) := (le_max_right _ _).trans hQGrow
    have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hScale) hn0.le
    nlinarith only [hp]
  have hLarge : 4 * C * ((n : ℝ) + 1) * (Q : ℝ)^(-(1/24000):ℝ) ≤ e * n := by
    have hp : (Q : ℝ)^(-(1/24000):ℝ) ≤ e/(8*C) := hDecayN.le
    have hN : (n : ℝ) + 1 ≤ 2 * n := by linarith only [hn1]
    calc
      _ ≤ 4*C*(2*(n : ℝ))*(e/(8*C)) := by gcongr
      _ = _ := by field_simp [hC.ne']; ring
  have hPrefix : 4 * (u + 1) * (1 + Real.log (n : ℝ))^2 ≤ e * n := by
    have hU : 1 ≤ u := Real.one_le_rpow hn1 (by norm_num)
    have hLog0 : 0 ≤ 1 + Real.log (n : ℝ) := by
      linarith only [Real.log_natCast_nonneg n]
    have hs1 : 2/e ≤ s := by simpa only [s, Real.sqrt_eq_rpow, Function.comp_def] using hRootN
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    have hs2 : s^2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hsGrow := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hs1) hs0
    calc
      _ ≤ 8*u*g^2 := by
        have hg2 := pow_le_pow_left₀ hLog0 hL 2
        have hu2 : 4*(u+1) ≤ 8*u := by linarith only [hU]
        exact mul_le_mul hu2 hg2 (sq_nonneg _) (by positivity)
      _ = 2*u*(4*g^2) := by ring
      _ ≤ 2*u*(n : ℝ)^(1/6 : ℝ) :=
        mul_le_mul_of_nonneg_left hCube (by linarith only [hU])
      _ = 2*s := by
        rw [mul_assoc]
        unfold u s
        rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow]
        norm_num
      _ ≤ _ := by rw [← hs2]; nlinarith only [hsGrow]
  apply hFrozen.trans
  calc
    _ ≤ 2 * (4 * totalSpectrumError n (denominatorCutoff n) (packetRadius n) +
        2 * D * n * Q / ((Q ^ 2 : ℕ) : ℝ) +
        2 * C * ((n : ℝ) + 1) * (Q : ℝ)^(-(1/24000):ℝ)) +
        4 * (u + 1) * (1 + Real.log (n : ℝ))^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hRaw (by norm_num)) le_rfl
    _ = 8 * totalSpectrumError n (denominatorCutoff n) (packetRadius n) + 4*D*n/Q +
        4 * C * ((n : ℝ)+1) * (Q : ℝ)^(-(1/24000):ℝ) +
        4 * (u + 1) * (1 + Real.log (n : ℝ))^2 := by
      rw [← hModelEq]
      ring
    _ ≤ _ := by
      unfold e at *
      linarith only [hVarSmall,hSmall,hLarge,hPrefix]

/-- Frequencies covered by some exact reduced Dirichlet cell up to P. -/
noncomputable def dirichletPrefixSet (n P : ℕ) : Set ℝ :=
  ⋃ i ∈ centers P, dirichletCell n.sqrt i

theorem measurable_dirichletPrefixSet (n P : ℕ) : MeasurableSet (dirichletPrefixSet n P) := by
  unfold dirichletPrefixSet
  exact Finset.measurableSet_biUnion _ (fun i _ => measurable_dirichletCell _ i)

private theorem integral_inter_biUnion_le_sum {ι : Type*} (J : Finset ι) (A : ι → Set ℝ)
    (hA : ∀ i ∈ J, MeasurableSet (A i)) (E : Set ℝ) {f : ℝ → ℝ}
    (hfi : IntegrableOn f E volume) (hf : ∀ t, 0 ≤ f t) :
    (∫ t in E ∩ (⋃ i ∈ J, A i), f t) ≤ ∑ i ∈ J, ∫ t in E ∩ A i, f t := by
  classical
  let U := ⋃ i ∈ J, A i
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ hA
  have hInt (i : ι) (hi : i ∈ J) : IntegrableOn ((A i).indicator f) E volume :=
    hfi.indicator (hA i hi)
  have hPt (t : ℝ) : U.indicator f t ≤ ∑ i ∈ J, (A i).indicator f t := by
    by_cases ht : t ∈ U
    · obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp ht
      rw [Set.indicator_of_mem ht]
      calc
        _ = (A i).indicator f t := by rw [Set.indicator_of_mem hit]
        _ ≤ _ := single_le_sum (fun j _ => Set.indicator_nonneg (fun _ _ => hf _) _) hi
    · rw [Set.indicator_of_notMem ht]
      exact sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => hf _) _)
  change (∫ t in E ∩ U, f t) ≤ _
  rw [← setIntegral_indicator hU]
  calc
    _ ≤ ∫ t in E, ∑ i ∈ J, (A i).indicator f t :=
      integral_mono (hfi.indicator hU) (integrable_finsetSum J hInt) hPt
    _ = _ := by
      rw [integral_finsetSum J hInt]
      exact sum_congr rfl (fun i hi => setIntegral_indicator (hA i hi))

theorem dirichletPrefix_inter_energy_le_sum (n P : ℕ) (E : Set ℝ)
    (hEI : E ⊆ Set.Icc 0 1) :
    (∫ t in E ∩ dirichletPrefixSet n P, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
      dirichletPrefixEnergy n P E (frozenCubePrimeLogSeries n) := by
  let f (t : ℝ) := ‖frozenCubePrimeLogSeries n t‖ ^ 2
  have hf : Continuous f := by
    unfold f frozenCubePrimeLogSeries fullPrimeLogSeries cubePrefixPrimeLogSeries primeSeriesPhase
    fun_prop
  exact integral_inter_biUnion_le_sum (centers P) (dirichletCell n.sqrt)
    (fun i _ => measurable_dirichletCell _ i) E (hf.integrableOn_Icc.mono_set hEI)
    (fun _ => sq_nonneg _)

/-- Remove the entire prefix from the frozen half-high outer mask at cost
epsilon times n. The residual term retains precisely the uncovered mask. -/
theorem eventually_frozen_energy_le_fullPrefix_remainder {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc 0 1 →
      (∀ t ∈ E, t ∉ cap n (frozenQ n ^ 2) (frozenQ n ^ 2)) →
      (∀ t ∈ E, (length n : ℝ)/2 < packet (length n) t) →
      (∫ t in E, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤ ε * (n : ℝ) +
        ∫ t in E \ dirichletPrefixSet n (denominatorCutoff n), ‖frozenCubePrimeLogSeries n t‖ ^ 2 := by
  filter_upwards [eventually_full_dirichletPrefix_energy_le hε] with n hn
  intro E hE hEI hCut hHigh
  let A := E ∩ dirichletPrefixSet n (denominatorCutoff n)
  let B := E \ dirichletPrefixSet n (denominatorCutoff n)
  let f (t : ℝ) := ‖frozenCubePrimeLogSeries n t‖ ^ 2
  have hf : Continuous f := by
    unfold f frozenCubePrimeLogSeries fullPrimeLogSeries cubePrefixPrimeLogSeries primeSeriesPhase
    fun_prop
  have hfi : IntegrableOn f E volume := hf.integrableOn_Icc.mono_set hEI
  have hB : MeasurableSet B := hE.diff (measurable_dirichletPrefixSet _ _)
  have hDis : Disjoint A B := Set.disjoint_left.mpr (fun _ hA hB => hB.2 hA.2)
  have hUnion : A ∪ B = E := by
    ext t
    by_cases ht : t ∈ dirichletPrefixSet n (denominatorCutoff n) <;> simp [A,B,ht]
  have hAdd := setIntegral_union hDis hB
    (hfi.mono_set (show A ⊆ E from Set.inter_subset_left))
    (hfi.mono_set (show B ⊆ E from Set.sdiff_subset))
  rw [hUnion] at hAdd
  have hA := (dirichletPrefix_inter_energy_le_sum n (denominatorCutoff n) E hEI).trans
    (hn E hE hEI hCut hHigh)
  change (∫ t in E, f t) ≤ ε * (n : ℝ) + ∫ t in B, f t
  rw [hAdd]
  exact add_le_add hA le_rfl

/-- Outside the prefix, an exact Dirichlet approximant has denominator above P. -/
theorem exists_dirichlet_center_above_prefix {n P : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hOut : t ∉ dirichletPrefixSet n P) :
    ∃ q a : ℕ, P < q ∧ q ≤ n.sqrt ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ exactDirichletRadius n.sqrt q := by
  have hM : 0 < n.sqrt := Nat.le_sqrt'.mpr (by simpa using Nat.succ_le_of_lt hn)
  obtain ⟨⟨q,a⟩, hmem⟩ := dirichletArcCandidates_nonempty hM ht
  obtain ⟨hq,hqM,ha,hcop,hd⟩ := mem_dirichletArcCandidates.mp hmem
  have hP : P < q := by
    by_contra! hqP
    exact hOut (Set.mem_iUnion₂.mpr
      ⟨(q,a), mem_centers.mpr ⟨hq,hqP,ha,hcop⟩, hd⟩)
  exact ⟨q,a,hP,hqM,ha,hcop,hd⟩

private theorem interval_mask_eq_setIntegral {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc 0 1) (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, E.indicator f t) = ∫ t in E, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator hE, Set.inter_eq_right.mpr hEI]

/-- The prefix reduction in the interval-indicator form of the frozen task. -/
theorem eventually_frozen_interval_le_fullPrefix_remainder {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc 0 1 →
      (∀ t ∈ E, t ∉ cap n (frozenQ n ^ 2) (frozenQ n ^ 2)) →
      (∀ t ∈ E, (length n : ℝ)/2 < packet (length n) t) →
      (∫ t in (0 : ℝ)..1, E.indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        ε * (n : ℝ) + ∫ t in (0 : ℝ)..1,
          (E \ dirichletPrefixSet n (denominatorCutoff n)).indicator
            (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t := by
  filter_upwards [eventually_frozen_energy_le_fullPrefix_remainder hε] with n hn
  intro E hE hEI hCut hHigh
  rw [interval_mask_eq_setIntegral hE hEI,
    interval_mask_eq_setIntegral (hE.diff (measurable_dirichletPrefixSet _ _))
      (Set.sdiff_subset.trans hEI)]
  exact hn E hE hEI hCut hHigh

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_full_dirichletPrefix_energy_le
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_frozen_energy_le_fullPrefix_remainder
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_frozen_interval_le_fullPrefix_remainder
