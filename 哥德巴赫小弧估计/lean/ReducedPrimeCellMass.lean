import CrossDenominatorPrimePeak
import ReducedStepArcBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

def reducedStepCenters (d : ℕ) : Finset ((q : ℕ) × ℕ) :=
  d.divisors.sigma (fun q => (range (q+1)).filter (fun a => a.Coprime q))

noncomputable def reducedStepCell (n d : ℕ) (H : ℝ) (i : (q : ℕ) × ℕ) : Set ℝ :=
  let c := (i.2:ℝ)/i.1
  let R := (reducedStepArcHeight ((n:ℝ)/(8*H)) d i.1:ℝ)/((i.1:ℝ)*n)
  Set.Icc (c-R) (c+R)

noncomputable def reducedPrimeCellEnergy (n d : ℕ) (H : ℝ) (i : (q : ℕ) × ℕ) : ℝ :=
  ∫ t in reducedStepCell n d H i,
    ‖fullPrimeLogSeries n t - nearRootRationalModel n i.1 (t-(i.2:ℝ)/i.1)‖^2

theorem exists_reducedStepCell {n d z : ℕ} {H t : ℝ} (hn : 0 < n) (hd : 0 < d) (hH : 0 < H)
    (hz : z ≤ d) (hRet : |(d:ℝ)*t-(z:ℝ)| ≤ 1/(8*H)) :
    ∃ i ∈ reducedStepCenters d, t ∈ reducedStepCell n d H i := by
  obtain ⟨q,a,hq,ha,hC,hDist,_⟩ := exists_reducedStepArc_of_return (z:=(z:ℤ)) hn hd hH
    (by simpa only [Int.cast_natCast] using hRet)
  have hd0 : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hq0 := Nat.pos_of_mem_divisors hq
  have hqR : (0:ℝ)<q := Nat.cast_pos.mpr hq0
  simp only [Int.cast_natCast] at hC
  have hratio : (0:ℝ) ≤ (a:ℝ)/q := hC.ge.trans' (div_nonneg (Nat.cast_nonneg z) hd0.le)
  have ha0R : 0 ≤ (a:ℝ) := by simpa only [zero_mul] using (le_div_iff₀ hqR).mp hratio
  have ha0 : (0:ℤ) ≤ a := by exact_mod_cast ha0R
  have haq : (a:ℝ) ≤ q := (div_le_one hqR).mp (hC.le.trans ((div_le_one hd0).mpr (Nat.cast_le.mpr hz)))
  let b := a.natAbs
  have hNatAbs : (a.natAbs:ℤ) = |a| := by simp
  have hb : (b:ℤ) = a := hNatAbs.trans (abs_of_nonneg ha0)
  have hbR : (b:ℝ) = (a:ℝ) := by exact_mod_cast hb
  have hbq : b ≤ q := Nat.cast_le.mp (hbR.le.trans haq)
  refine ⟨⟨q,b⟩,mem_sigma.mpr ⟨hq,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hbq),ha⟩⟩,?_⟩
  have h := abs_le.mp (hDist.trans (reducedStepArcRadius_bounds hn hd hq0 hH).2.1)
  change _ ≤ t ∧ t ≤ _
  dsimp only [reducedStepCell] at *
  rw [hbR]
  constructor <;> linarith only [h.1,h.2]

theorem eventually_step_peak_mass_le_reduced_prime_energy :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D E : Set ℝ), (n:ℝ)^(1+2601/20000:ℝ) ≤ y →
      HasNearRootResidualPeaks n y D → E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
      ∀ (d : ℕ) (H : ℝ), 0 < d → (d:ℝ) ≤ Real.sqrt n → 0 < H →
      (∀ t ∈ E, ∃ z : ℕ, z ≤ d ∧ |(d:ℝ)*t-(z:ℝ)| ≤ 1/(8*H)) →
      y*volume.real E ≤ 1024 * ∑ i ∈ reducedStepCenters d, reducedPrimeCellEnergy n d H i := by
  filter_upwards [eventually_cross_denominator_prime_peak,eventually_ge_atTop (1:ℕ)] with n hPeak hn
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

#print axioms Goldbach.PrivateResearch.eventually_step_peak_mass_le_reduced_prime_energy
