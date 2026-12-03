import FrozenMediumStandardFarey

open Filter Finset MeasureTheory
open scoped Topology

namespace Goldbach.PrivateResearch

/-- Standard Farey arcs in the indicated height layer, with both endpoint
representatives allowed. -/
noncomputable def frozenMediumStandardFareyWithEndpoints (n : ℕ) (u σ : ℝ) : Set ℝ :=
  ((Set.Ioc 0 1 ∩ primeRowMask n) ∩ {t | ‖frozenPrimeSpectrum n t‖ ≤ (n : ℝ) ^ σ}) ∩
    ⋃ q ∈ Icc 1 ⌊(n : ℝ) ^ u⌋₊, ⋃ a ∈ (Icc 0 q).filter (fun a => a.Coprime q),
      orbitArc q a (1 / ((q : ℝ) * Real.sqrt n))

private theorem continuous_frozenMediumSpectrum_norm (n : ℕ) :
    Continuous (fun t => ‖frozenPrimeSpectrum n t‖) := by
  simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
  fun_prop

theorem measurable_frozenMediumStandardFareyWithEndpoints (n : ℕ) (u σ : ℝ) :
    MeasurableSet (frozenMediumStandardFareyWithEndpoints n u σ) :=
  ((measurableSet_Ioc.inter (measurable_primeRowMask n)).inter
    (isClosed_le (continuous_frozenMediumSpectrum_norm n) continuous_const).measurableSet).inter
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc)

/-- The full right endpoint arc costs at most its length times the height cap. -/
theorem frozenMediumFareyRightEndpoint_energy_le (n : ℕ) (σ : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) (hArc : E ⊆ orbitArc 1 1 (1 / Real.sqrt n))
    (hCap : ∀ t ∈ E, ‖frozenPrimeSpectrum n t‖ ≤ (n : ℝ) ^ σ) :
    (∫ t in E, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
      2 * ((n : ℝ) ^ σ) ^ 2 / Real.sqrt n := by
  let r : ℝ := 1 / Real.sqrt n
  let B : ℝ := ((n : ℝ) ^ σ) ^ 2
  have hArc' : E ⊆ Set.Icc (1 - r) (1 + r) := by
    simpa [orbitArc, r] using hArc
  have hBound : ∀ t ∈ E, ‖frozenPrimeSpectrum n t‖ ^ 2 ≤ B :=
    fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hCap t ht) 2
  have hConstant : IntegrableOn (fun _ : ℝ => B) (Set.Icc (1 - r) (1 + r)) :=
    continuous_const.integrableOn_Icc
  have hEnergy : IntegrableOn (fun t => ‖frozenPrimeSpectrum n t‖ ^ 2) E :=
    (((continuous_frozenMediumSpectrum_norm n).pow 2).integrableOn_Icc).mono_set hArc'
  have hOrdered : 1 - r ≤ 1 + r := by
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    linarith only [hr]
  calc
    _ ≤ ∫ _t in E, B := setIntegral_mono_on hEnergy (hConstant.mono_set hArc') hE hBound
    _ ≤ ∫ _t in Set.Icc (1 - r) (1 + r), B :=
      setIntegral_mono_set hConstant (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall hArc')
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hOrdered]
      dsimp only [r, B]
      ring

/-- Allowing `a = q` adds only the cost of the arc centered at `1/1`. -/
theorem frozenMediumStandardFareyWithEndpoints_energy_le (n : ℕ) (u σ : ℝ) :
    (∫ t in frozenMediumStandardFareyWithEndpoints n u σ, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
      (∫ t in frozenMediumStandardFarey n u σ, ‖frozenPrimeSpectrum n t‖ ^ 2) +
      2 * ((n : ℝ) ^ σ) ^ 2 / Real.sqrt n := by
  let D := frozenMediumStandardFareyWithEndpoints n u σ
  let J := orbitArc 1 1 (1 / Real.sqrt n)
  let D₀ := frozenMediumStandardFarey n u σ
  have hI : D ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1.1
  have hI₀ : D₀ ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1.1
  have hJ : MeasurableSet J := measurableSet_Icc
  have hD : MeasurableSet D := measurable_frozenMediumStandardFareyWithEndpoints n u σ
  have hF : IntegrableOn (fun t => ‖frozenPrimeSpectrum n t‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_frozenMediumSpectrum_norm n).pow 2).integrableOn_Icc
  have hOld : D \ J ⊆ D₀ := by
    intro t ht
    have hNew := ht.1.2
    simp only [Set.mem_iUnion, exists_prop] at hNew
    obtain ⟨q, hq, a, ha, htArc⟩ := hNew
    obtain ⟨haRange, haCoprime⟩ := mem_filter.mp ha
    have haq : a ≤ q := (mem_Icc.mp haRange).2
    have hlt : a < q := by
      by_contra! h
      have heq : a = q := le_antisymm haq h
      have hself : q.Coprime q := by simpa only [heq] using haCoprime
      have hone : q = 1 := by simpa only [Nat.Coprime, Nat.gcd_self] using hself
      have haone : a = 1 := heq.trans hone
      exact ht.2 (by simpa only [J, hone, haone, Nat.cast_one, one_mul] using htArc)
    exact ⟨ht.1.1, Set.mem_iUnion₂.mpr ⟨q, hq, Set.mem_iUnion₂.mpr
      ⟨a, mem_filter.mpr ⟨mem_range.mpr hlt, haCoprime⟩, htArc⟩⟩⟩
  have hEndpoint := frozenMediumFareyRightEndpoint_energy_le n σ (hD.inter hJ)
    (show D ∩ J ⊆ J from Set.inter_subset_right) (fun _ ht => ht.1.1.2)
  have hMain : (∫ t in D \ J, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
      ∫ t in D₀, ‖frozenPrimeSpectrum n t‖ ^ 2 :=
    setIntegral_mono_set (hF.mono_set hI₀) (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hOld)
  have hSplit := integral_inter_add_sdiff hJ (hF.mono_set hI)
  change (∫ t in D, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤ _
  linarith only [hSplit, hEndpoint, hMain]

private theorem frozenMediumFarey_endpoint_power {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    2 * ((n : ℝ) ^ σ) ^ 2 / Real.sqrt n = 2 * (n : ℝ) ^ (2 * σ - 1 / 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [pow_two, ← Real.rpow_add hnR, Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hnR,
    show σ + σ = 2 * σ by ring]

/-- For all sufficiently large `n`, allowing both endpoints preserves the
linear budget throughout the standard Farey height layer. -/
theorem eventually_frozenMediumStandardFareyWithEndpoints {u σ ε : ℝ} (hε : 0 < ε)
    (hSmall : 2 * σ + 1 / 2 < 7 / 4) (hLarge : 2 * σ + u + 1 / 2 < 213 / 100) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in frozenMediumStandardFareyWithEndpoints n u σ, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
        ε * (n : ℝ) := by
  let e := 2 * σ - 3 / 2
  have he : e < 0 := by dsimp only [e]; linarith only [hSmall]
  have hReal : Tendsto (fun x : ℝ => x ^ e) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr he)
  have hLimit : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ e) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hReal.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_frozenMediumStandardFarey (half_pos hε) hSmall hLarge,
    hLimit.eventually_lt_const (half_pos hε)] with n hn hOld hnSmall
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hEndpoint : 2 * ((n : ℝ) ^ σ) ^ 2 / Real.sqrt n ≤ ε / 2 * (n : ℝ) := by
    rw [frozenMediumFarey_endpoint_power hn σ, show 2 * σ - 1 / 2 = e + 1 by dsimp only [e]; ring,
      Real.rpow_add_one hnR.ne', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnSmall.le hnR.le
  have hSum := frozenMediumStandardFareyWithEndpoints_energy_le n u σ
  linarith only [hSum, hOld, hEndpoint]

/-- The explicit `n^0.998` bound includes both Farey endpoints. -/
theorem frozenMediumStandardFareyWithEndpoints_concrete {n : ℕ} (hn : 4 ≤ n) :
    (∫ t in frozenMediumStandardFareyWithEndpoints n (23 / 50) (73 / 125),
      ‖frozenPrimeSpectrum n t‖ ^ 2) ≤ (4 + 8 * Real.exp (109 / 5)) * (n : ℝ) ^ (499 / 500 : ℝ) := by
  have hN : 1 ≤ n := by omega
  have hBound := frozenMediumStandardFarey_concrete hn
  have hEndpoint : 2 * ((n : ℝ) ^ (73 / 125 : ℝ)) ^ 2 / Real.sqrt n ≤
      2 * (n : ℝ) ^ (499 / 500 : ℝ) := by
    rw [frozenMediumFarey_endpoint_power hN]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (by norm_num)) (by norm_num)
  have hSum := frozenMediumStandardFareyWithEndpoints_energy_le n (23 / 50) (73 / 125)
  linarith only [hSum, hBound, hEndpoint]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenMediumFareyRightEndpoint_energy_le
#print axioms Goldbach.PrivateResearch.frozenMediumStandardFareyWithEndpoints_concrete
#print axioms Goldbach.PrivateResearch.eventually_frozenMediumStandardFareyWithEndpoints
