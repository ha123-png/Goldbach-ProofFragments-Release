import CrossDenominatorPrimePeakToN
import AllRadiusPrimeResidueEnergy

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The official additive-residue mean square, for any admissible real half-width. -/
def ThinFareyResidueEnergyInput (C : ℝ) : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ n → q ≤ n → ∀ r : ℝ,
    0 ≤ r → r ≤ 1 / 48 →
    (∑ a : ZMod q, ∫ β in (-r)..r,
      ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
        C * r * (q : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4

noncomputable def thinFareyRadius (n q : ℕ) : ℝ :=
  1 / ((q : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 8)

private noncomputable def trueReducedPrimeResidual (n q a : ℕ) (t : ℝ) : ℝ :=
  ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2

private noncomputable def reducedPrimeWindow (q a : ℕ) (r : ℝ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r)

private theorem continuous_trueReducedPrimeResidual (n q a : ℕ) :
    Continuous (trueReducedPrimeResidual n q a) := by
  unfold trueReducedPrimeResidual fullPrimeLogSeries nearRootRationalModel sharpUnitExpSum primeSeriesPhase
  fun_prop

/-- The official polynomial equals the genuine reduced prime residual after
translation to any real half-width. -/
theorem thinFarey_reduced_prime_window_eq (n q a : ℕ) [NeZero q] (hcop : a.Coprime q)
    (r : ℝ) (hr : 0 ≤ r) :
    (∫ t in Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r),
      ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) =
    ∫ β in (-r)..r,
      ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff (a : ZMod q)) β‖ ^ 2 := by
  let c := (a : ℝ) / q
  let G (β : ℝ) :=
    ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff (a : ZMod q)) β‖ ^ 2
  have hKernel (β : ℝ) : GoldbachGRHKernel.kernel n β = sharpUnitExpSum n β := by
    unfold GoldbachGRHKernel.kernel GoldbachWindow.poly sharpUnitExpSum GoldbachFourthMoment.phase
    simp only [one_mul]
  have hUnit := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have hPt (t : ℝ) : G (t - c) = trueReducedPrimeResidual n q a t := by
    have hc : (a : ℝ) / q + (t - c) = t := by dsimp only [c]; ring
    unfold G
    rw [GoldbachGRHAnalytic.shifted_error_eq, GoldbachGRHWindow.additiveModel_eq_moebius _ hUnit,
      hKernel, hc]
    rfl
  change (∫ t in Set.Icc (c - r) (c + r), trueReducedPrimeResidual n q a t) = _
  simp_rw [← hPt]
  change (∫ t in Set.Icc (c - r) (c + r), G (t - c)) = ∫ β in (-r)..r, G β
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hr] : c - r ≤ c + r),
    intervalIntegral.integral_comp_sub_right]
  congr 2 <;> ring

private theorem thinFarey_reduced_window_sum_le {C : ℝ}
    (hRealWidth : ThinFareyResidueEnergyInput C) (n q : ℕ) [NeZero q]
    (hn : 2 ≤ n) (hqn : q ≤ n) (r : ℝ) (hr : 0 ≤ r) (h48 : r ≤ 1 / 48) :
    (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      ∫ t in reducedPrimeWindow q a r, trueReducedPrimeResidual n q a t) ≤
      2 * C * r * (q : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
  let E (a : ZMod q) := ∫ β in (-r)..r,
    ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
  have hE (a : ZMod q) : 0 ≤ E a :=
    intervalIntegral.integral_nonneg (by linarith only [hr]) (fun _ _ => sq_nonneg _)
  have hTerm (a : ℕ) (ha : a ∈ (range (q + 1)).filter (fun a => a.Coprime q)) :
      (∫ t in reducedPrimeWindow q a r, trueReducedPrimeResidual n q a t) = E (a : ZMod q) :=
    thinFarey_reduced_prime_window_eq n q a (mem_filter.mp ha).2 r hr
  calc
    _ = ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), E (a : ZMod q) := sum_congr rfl hTerm
    _ ≤ 2 * (∑ a : ZMod q, E a) := GoldbachGRHArcs.sum_numerators_le_real q E hE
    _ ≤ 2 * (C * r * (q : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_left (hRealWidth n q hn hqn r hr h48) (by norm_num)
    _ = _ := by ring

private theorem thinFarey_all_window_sum_le {C : ℝ} (hC : 0 ≤ C)
    (hRealWidth : ThinFareyResidueEnergyInput C) {n Q : ℕ} (hn : 2 ≤ n) (hQ : Q ≤ n)
    (hL : 48 ≤ 1 + Real.log (n : ℝ)) :
    (∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      ∫ t in reducedPrimeWindow q a (thinFareyRadius n q), trueReducedPrimeResidual n q a t) ≤
      2 * C * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 3 := by
  let L := 1 + Real.log (n : ℝ)
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hHarm : (∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹) ≤ L := by
    calc
      _ ≤ ∑ q ∈ Icc 1 n, (q : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (fun q hq => mem_Icc.mpr
          ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans hQ⟩) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
          harmonic_le_one_add_log n
  have hEach (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in reducedPrimeWindow q a (thinFareyRadius n q), trueReducedPrimeResidual n q a t) ≤
        (2 * C * (n : ℝ) / L ^ 4) * (q : ℝ)⁻¹ := by
    obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
    have hqpos : 0 < q := hq₁
    let _ : NeZero q := ⟨hqpos.ne'⟩
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
    have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hqR
    have hr48 : thinFareyRadius n q ≤ 1 / 48 := by
      change 1 / ((q : ℝ) ^ 2 * L ^ 8) ≤ 1 / 48
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 48)
      have hL8 : L ≤ L ^ 8 := by simpa using pow_le_pow_right₀ hL₁ (show 1 ≤ 8 by decide)
      exact hL.trans (hL8.trans (le_mul_of_one_le_left (pow_nonneg hL₀.le _) (one_le_pow₀ hqR)))
    apply (thinFarey_reduced_window_sum_le hRealWidth n q hn (hqQ.trans hQ) _
      (by change 0 ≤ 1 / ((q : ℝ) ^ 2 * L ^ 8); positivity) hr48).trans_eq
    change 2 * C * (1 / ((q : ℝ) ^ 2 * L ^ 8)) * q * n * L ^ 4 = _
    field_simp [hq₀.ne', hL₀.ne']
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (2 * C * (n : ℝ) / L ^ 4) * (q : ℝ)⁻¹ := sum_le_sum hEach
    _ = (2 * C * (n : ℝ) / L ^ 4) * (∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹) := (mul_sum ..).symm
    _ ≤ (2 * C * (n : ℝ) / L ^ 4) * L := mul_le_mul_of_nonneg_left hHarm (by positivity)
    _ = _ := by change _ = 2 * C * (n : ℝ) / L ^ 3; field_simp [hL₀.ne']

/-- The part of a true near-root residual peak set with a good reduced Farey
approximation has negligible rescaled measure. The approximating denominator
can depend on the point and need not be the denominator witnessing the peak. -/
theorem eventually_thinFarey_prime_peak_mass {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hRealWidth : ThinFareyResidueEnergyInput C) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D E : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
      E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
      (∀ t ∈ E, ∃ q a : ℕ, 0 < q ∧ q ≤ n ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ thinFareyRadius n q) →
      y * volume.real E ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (max 47 (2048 * C / ε))
  filter_upwards [eventually_cross_denominator_prime_peak_to_n, eventually_ge_atTop (2 : ℕ), hlog] with n hPeak hn hLog
  intro y D E hy hD hED hEm hEI hApprox
  change max 47 (2048 * C / ε) ≤ Real.log (n : ℝ) at hLog
  let L := 1 + Real.log (n : ℝ)
  have hL48 : 48 ≤ L := by dsimp only [L]; linarith only [(le_max_left _ _).trans hLog]
  have hL₀ : 0 < L := by linarith only [hL48]
  let T := (Icc 1 n).sigma (fun q => (range (q + 1)).filter (fun a => a.Coprime q))
  let S (i : (q : ℕ) × ℕ) := E ∩ reducedPrimeWindow i.1 i.2 (thinFareyRadius n i.1)
  have hCover : E ⊆ ⋃ i ∈ T, S i := by
    intro t ht
    obtain ⟨q, a, hq, hQ, haq, ha, hDist⟩ := hApprox t ht
    refine Set.mem_iUnion₂.mpr ⟨⟨q, a⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq, hQ⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le haq), ha⟩⟩, ht, ?_⟩
    obtain ⟨hl, hh⟩ := abs_le.mp hDist
    exact ⟨by linarith only [hl], by linarith only [hh]⟩
  have hFinite (i : (q : ℕ) × ℕ) : volume (S i) ≠ ⊤ :=
    ((measure_mono (Set.inter_subset_left.trans hEI)).trans_lt measure_Icc_lt_top).ne
  have hVol : volume.real E ≤ ∑ i ∈ T, volume.real (S i) := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun i _ => hFinite i)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hFinite i)
      ((measure_mono hCover).trans (measure_biUnion_finset_le _ _))
  have hEach (i : (q : ℕ) × ℕ) (hi : i ∈ T) :
      y / 1024 * volume.real (S i) ≤
        ∫ t in reducedPrimeWindow i.1 i.2 (thinFareyRadius n i.1), trueReducedPrimeResidual n i.1 i.2 t := by
    have hq := mem_Icc.mp (mem_sigma.mp hi).1
    have hInt : IntegrableOn (trueReducedPrimeResidual n i.1 i.2)
        (reducedPrimeWindow i.1 i.2 (thinFareyRadius n i.1)) volume :=
      (continuous_trueReducedPrimeResidual n i.1 i.2).continuousOn.integrableOn_Icc
    have hPoint (t : ℝ) (ht : t ∈ S i) : y / 1024 ≤ trueReducedPrimeResidual n i.1 i.2 t := by
      simpa only [trueReducedPrimeResidual, Int.cast_natCast] using
        (hPeak y D hy hD t (hED ht.1) i.1 (i.2 : ℤ) hq.1 hq.2).le
    exact (setIntegral_ge_of_const_le_real (hEm.inter measurableSet_Icc) (hFinite i) hPoint
      (hInt.mono_set Set.inter_subset_right)).trans <|
      setIntegral_mono_set hInt (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (fun _ h => Set.inter_subset_right h))
  have hy₀ := (Real.rpow_nonneg (Nat.cast_nonneg n) (1 + 2601 / 20000 : ℝ)).trans hy
  have hSummed := sum_le_sum hEach
  rw [← mul_sum] at hSummed
  have hMajor := (mul_le_mul_of_nonneg_left hVol (show 0 ≤ y / 1024 by positivity)).trans hSummed
  rw [show T = (Icc 1 n).sigma
    (fun q => (range (q + 1)).filter (fun a => a.Coprime q)) from rfl, sum_sigma] at hMajor
  have hPower := hMajor.trans (thinFarey_all_window_sum_le hC hRealWidth hn le_rfl hL48)
  have hSlack : 2048 * C ≤ ε * L := by
    have hBound := (le_max_right _ _).trans hLog
    have h' := (div_le_iff₀ hε).mp hBound
    dsimp only [L]
    nlinarith only [h', hε.le]
  calc
    _ ≤ 2048 * C * (n : ℝ) / L ^ 3 := by
      change y / 1024 * volume.real E ≤ 2 * C * (n : ℝ) / L ^ 3 at hPower
      have h := mul_le_mul_of_nonneg_left hPower (show (0 : ℝ) ≤ 1024 by norm_num)
      convert h using 1 <;> ring
    _ ≤ _ := by
      change 2048 * C * (n : ℝ) / L ^ 3 ≤ ε * (n : ℝ) / L ^ 2
      apply (div_le_div_iff₀ (pow_pos hL₀ _) (pow_pos hL₀ _)).mpr
      have h := mul_le_mul_of_nonneg_right hSlack (show 0 ≤ (n : ℝ) * L ^ 2 by positivity)
      convert h using 1 <;> ring

/-- Dirichlet GRH supplies the official mean square used in the thin Farey budget. -/
theorem eventually_thinFarey_prime_peak_mass_of_GRH (hGRH : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D E : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
      E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
      (∀ t ∈ E, ∃ q a : ℕ, 0 < q ∧ q ≤ n ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ thinFareyRadius n q) →
      y * volume.real E ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hRealWidth⟩ := allRadius_prime_residue_energy hGRH
  exact eventually_thinFarey_prime_peak_mass hC.le hε hRealWidth

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_thinFarey_prime_peak_mass_of_GRH
