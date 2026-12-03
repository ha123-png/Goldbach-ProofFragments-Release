import ReducedPrimeEnergyTransport
import ReducedOfficialRadius

open Filter Finset MeasureTheory
open scoped Topology

namespace Goldbach.PrivateResearch


theorem eventually_nearRootRationalModel_le_up_to_n :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ n →
      ∀ β : ℝ, ‖nearRootRationalModel n q β‖ ≤ (n : ℝ) ^ (53 / 100 : ℝ) := by
  obtain ⟨K, _, hDivisors⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 1000) (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hK := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp hNat).eventually_ge_atTop K
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp hNat).eventually_ge_atTop 2
  have hLog := eventually_logScale_le_rpow (ε := 1 / 1000) (a := 1) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hK, hLarge, hLog] with n hn hKN hLargeN hLogN
  intro q hqlo hqhi β
  let S := (n : ℝ) ^ (1 / 1000 : ℝ)
  let L := 1 + Real.log (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hL : 0 < L := by dsimp only [L]; linarith [Real.log_nonneg hnR]
  have hLS : L ≤ S := by simpa only [one_mul] using hLogN
  have hqR : 0 < (q : ℝ) := (div_pos (Real.sqrt_pos.mpr hn₀) (pow_pos hL 8)).trans_le hqlo
  have hq : 0 < q := Nat.cast_pos.mp hqR
  have hqn : (q : ℝ) ≤ n := hqhi
  have hTau : (q.divisors.card : ℝ) ≤ S ^ 2 := by
    change K ≤ S at hKN
    calc
      _ ≤ K * (q : ℝ) ^ (1 / 1000 : ℝ) := hDivisors q hq.ne'
      _ ≤ S * S := mul_le_mul hKN (Real.rpow_le_rpow hqR.le hqn (by norm_num))
        (by positivity) (by positivity)
      _ = _ := (pow_two S).symm
  have hnq : (n : ℝ) / (q : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 8 := by
    apply (div_le_iff₀ hqR).mpr
    calc
      (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [← pow_two, Real.sq_sqrt hn₀.le]
      _ ≤ Real.sqrt (n : ℝ) * ((q : ℝ) * L ^ 8) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hL 8)).mp hqlo) (by positivity)
      _ = _ := by ring
  have hn1q : ((n : ℝ) + 1) / (q : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) * L ^ 8) := by
    calc
      _ ≤ (2 * (n : ℝ)) / (q : ℝ) := div_le_div_of_nonneg_right (by linarith only [hnR]) hqR.le
      _ = 2 * ((n : ℝ) / (q : ℝ)) := by rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hnq (by norm_num)
  calc
    _ ≤ ((n : ℝ) + 1) / (q : ℝ) * (q.divisors.card : ℝ) := norm_nearRootRationalModel_le n hq β
    _ ≤ (2 * (Real.sqrt (n : ℝ) * L ^ 8)) * S ^ 2 :=
      mul_le_mul hn1q hTau (Nat.cast_nonneg _) (by positivity)
    _ ≤ (2 * (Real.sqrt (n : ℝ) * S ^ 8)) * S ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLS 8) (by positivity))
          (by norm_num)) (by positivity)
    _ = 2 * (Real.sqrt (n : ℝ) * S ^ 10) := by ring
    _ = 2 * (n : ℝ) ^ (51 / 100 : ℝ) := by
      dsimp only [S]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
      norm_num
    _ ≤ (n : ℝ) ^ (1 / 50 : ℝ) * (n : ℝ) ^ (51 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right hLargeN (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

theorem eventually_nearRoot_all_reduced_models_small_up_to_n :
    ∀ᶠ n : ℕ in atTop, ∀ (a s : ℕ) (t : ℝ),
      0 < s → Real.sqrt n/(1+Real.log n)^8 ≤ (s:ℝ) → (s:ℝ) ≤ Real.sqrt n →
      a.Coprime s → |t-(a:ℝ)/s| ≤ 1/((s:ℝ)*Real.sqrt n) →
      ∀ (r : ℕ) (b : ℤ), 0 < r → (r:ℝ) ≤ n →
        ‖nearRootRationalModel n r (t-(b:ℝ)/r)‖ ≤ (n:ℝ)^(53/100:ℝ) := by
  obtain ⟨C,_,hTau⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (ε:=1/100) (by norm_num)
  have hC := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [eventually_nearRootRationalModel_le_up_to_n,eventually_ge_atTop (1:ℕ),hC,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with n hNear hn hCn hLog a s t hs hLo hHi ha ht r b hr hrHi
  by_cases hLarge : Real.sqrt n/(1+Real.log n)^8 ≤ (r:ℝ)
  · exact hNear r hLarge hrHi _
  have hSmall := lt_of_not_ge hLarge
  have hrs : r < s := Nat.cast_lt.mp (hSmall.trans_le hLo)
  have hL : 2 ≤ (1+Real.log n)^8 := by
    have hx : (2:ℝ) ≤ 1+Real.log n := by linarith only [show 1 ≤ Real.log n from hLog]
    exact (by norm_num : (2:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) hx 8)
  have hH : 2*(r:ℝ) ≤ Real.sqrt n := (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg r)).trans
    ((mul_comm _ _).le.trans ((lt_div_iff₀ (by linarith only [hL])).mp hSmall).le)
  have hN : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 := zero_lt_one.trans_le hN
  have hrn : (r:ℝ) ≤ n := hrHi
  have hDiv : (r.divisors.card:ℝ) ≤ (n:ℝ)^(1/50:ℝ)*(n:ℝ)^(1/100:ℝ) :=
    (hTau r hr.ne').trans (mul_le_mul (show C ≤ (n:ℝ)^(1/50:ℝ) from hCn)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrn (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc
    _ ≤ (s:ℝ)*r.divisors.card := norm_cross_small_denominator_model_le hs hr ha hrs hH ht
    _ ≤ Real.sqrt n*((n:ℝ)^(1/50:ℝ)*(n:ℝ)^(1/100:ℝ)) :=
      mul_le_mul hHi hDiv (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_add hn0,← Real.rpow_add hn0]; norm_num

theorem eventually_cross_denominator_prime_peak_up_to_n :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ), (n:ℝ)^(1+2601/20000:ℝ) ≤ y →
      HasNearRootResidualPeaks n y D → ∀ t ∈ D, ∀ (r : ℕ) (b : ℤ),
      0 < r → (r:ℝ) ≤ n →
      y/1024 < ‖fullPrimeLogSeries n t - nearRootRationalModel n r (t-(b:ℝ)/r)‖^2 := by
  filter_upwards [eventually_nearRoot_all_reduced_models_small_up_to_n,eventually_nearRoot_oddPrime_peak,
    eventually_nearRoot_error_slack,eventually_ge_atTop (2:ℕ)] with
    n hModels hOdd hSlack hn y D hy hPeaks t ht r b hr hHi
  obtain ⟨a,s,hs,hslo,hshi,ha,hArc,hPeak⟩ := hPeaks t ht
  have hop := hOdd y hy s hslo hshi t (t-(a:ℝ)/s) hPeak
  let Z := nearRootRationalModel n r (t-(b:ℝ)/r)
  have hz : ‖Z‖ ≤ (n:ℝ)^(53/100:ℝ) := hModels a s t hs hslo hshi ha hArc r b hr hHi
  have hlog := norm_fullPrimeLogSeries_sub_oddPrimeLogSeries hn t
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have ht0 := Real.rpow_nonneg (Nat.cast_nonneg n) (281/500:ℝ)
  have ht1 := Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 14/25)
  have hTwo : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans_eq (by norm_num)
  have hTri : ‖oddPrimeLogSeries n t‖ ≤ Real.log 2 + ‖Z‖ + ‖fullPrimeLogSeries n t - Z‖ := calc
    _ = ‖(oddPrimeLogSeries n t - fullPrimeLogSeries n t) + Z + (fullPrimeLogSeries n t-Z)‖ := by congr 1; ring
    _ ≤ (‖oddPrimeLogSeries n t - fullPrimeLogSeries n t‖+‖Z‖) + ‖fullPrimeLogSeries n t - Z‖ :=
      (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ = _ := by rw [norm_sub_rev,hlog]
  have hy0 := (Real.rpow_nonneg (Nat.cast_nonneg n) (1+2601/20000:ℝ)).trans hy
  by_contra! h
  have hp := Real.le_sqrt_of_sq_le h
  rw [Real.sqrt_div hy0,show Real.sqrt 1024=32 from
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at hp
  change ‖fullPrimeLogSeries n t - Z‖ ≤ Real.sqrt y/32 at hp
  have ho : ‖oddPrimeLogSeries n t‖ ≤ Real.sqrt y/16 := by
    linarith only [hTri,hz,hTwo,hp,hSlack y hy,ht0,ht1]
  have ho2 := pow_le_pow_left₀ (norm_nonneg _) ho 2
  rw [div_pow,Real.sq_sqrt hy0] at ho2
  norm_num at ho2
  exact (not_lt_of_ge ho2) hop

theorem eventually_step_peak_mass_le_reduced_prime_energy_up_to_n :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D E : Set ℝ), (n:ℝ)^(1+2601/20000:ℝ) ≤ y →
      HasNearRootResidualPeaks n y D → E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
      ∀ (d : ℕ) (H : ℝ), 0 < d → (d:ℝ) ≤ n → 0 < H →
      (∀ t ∈ E, ∃ z : ℕ, z ≤ d ∧ |(d:ℝ)*t-(z:ℝ)| ≤ 1/(8*H)) →
      y*volume.real E ≤ 1024 * ∑ i ∈ reducedStepCenters d, reducedPrimeCellEnergy n d H i := by
  filter_upwards [eventually_cross_denominator_prime_peak_up_to_n,eventually_ge_atTop (1:ℕ)] with n hPeak hn
  intro y D E hy hD hED hEm hEI d H hd hdR hH hReturns
  let T := reducedStepCenters d
  let S (i : (q : ℕ) × ℕ) := E ∩ reducedStepCell n d H i
  have hC : E ⊆ ⋃ i ∈ T, S i := by
    intro t ht
    obtain ⟨z,hz,hr⟩ := hReturns t ht
    obtain ⟨i,hi,hit⟩ := exists_reducedStepCell hn hd hH hz hr
    exact Set.mem_iUnion₂.mpr ⟨i,hi,ht,hit⟩
  have hFinite (i : (q : ℕ) × ℕ) : volume (S i) ≠ ⊤ :=
    ((measure_mono (Set.inter_subset_left.trans hEI)).trans_lt measure_Icc_lt_top).ne
  have hVol : volume.real E ≤ ∑ i ∈ T, volume.real (S i) := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun i _ => hFinite i)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hFinite i)
      ((measure_mono hC).trans (measure_biUnion_finset_le _ _))
  have hEach (i : (q : ℕ) × ℕ) (hi : i ∈ T) : y/1024 * volume.real (S i) ≤ reducedPrimeCellEnergy n d H i := by
    have hq := (mem_sigma.mp hi).1
    have hqpos := Nat.pos_of_mem_divisors hq
    have hqd := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hq)
    let f (t : ℝ) := ‖fullPrimeLogSeries n t - nearRootRationalModel n i.1 (t-(i.2:ℝ)/i.1)‖^2
    have hc : Continuous f := by
      unfold f fullPrimeLogSeries nearRootRationalModel sharpUnitExpSum primeSeriesPhase
      fun_prop
    have hInt : IntegrableOn f (reducedStepCell n d H i) volume := hc.continuousOn.integrableOn_Icc
    have hPoint (t : ℝ) (ht : t ∈ S i) : y/1024 ≤ f t := by
      simpa only [f,Int.cast_natCast] using
        (hPeak y D hy hD t (hED ht.1) i.1 (i.2:ℤ) hqpos ((Nat.cast_le.mpr hqd).trans hdR)).le
    exact (setIntegral_ge_of_const_le_real (hEm.inter measurableSet_Icc) (hFinite i) hPoint
      (hInt.mono_set Set.inter_subset_right)).trans <|
      setIntegral_mono_set hInt (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall
        (fun _ h => Set.inter_subset_right h))
  have hy0 := (Real.rpow_nonneg (Nat.cast_nonneg n) (1+2601/20000:ℝ)).trans hy
  have hSum := sum_le_sum hEach
  rw [← mul_sum] at hSum
  have h := (mul_le_mul_of_nonneg_left hVol (by positivity : 0 ≤ y/1024)).trans hSum
  linarith only [h]


end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_all_reduced_models_small_up_to_n
#print axioms Goldbach.PrivateResearch.eventually_cross_denominator_prime_peak_up_to_n
#print axioms Goldbach.PrivateResearch.eventually_step_peak_mass_le_reduced_prime_energy_up_to_n