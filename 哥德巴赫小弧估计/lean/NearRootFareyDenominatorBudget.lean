import ThinFareyPeakBudget
import Mathlib.NumberTheory.Harmonic.Bounds

open Filter Finset MeasureTheory
open scoped Topology

namespace Goldbach.PrivateResearch

private noncomputable def fareyWindow (q a : ℕ) (r : ℝ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r)

private noncomputable def primeResidualSquare (n q a : ℕ) (t : ℝ) : ℝ :=
  ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2

private def reducedNumerators (q : ℕ) : Finset ℕ :=
  (range (q + 1)).filter (fun a => a.Coprime q)

private theorem sum_prime_residual_windows {C : ℝ} (hEnergy : ThinFareyResidueEnergyInput C)
    (n q : ℕ) [NeZero q] (hn : 2 ≤ n) (hqn : q ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr48 : r ≤ 1 / 48) :
    (∑ a ∈ reducedNumerators q, ∫ t in fareyWindow q a r, primeResidualSquare n q a t) ≤
      2 * C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 * ((q : ℝ) * r) := by
  let energy (a : ZMod q) : ℝ := ∫ β in (-r)..r,
    ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
  have hnonneg (a : ZMod q) : 0 ≤ energy a :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  calc
    _ = ∑ a ∈ reducedNumerators q, energy (a : ZMod q) :=
      sum_congr rfl (fun a ha => thinFarey_reduced_prime_window_eq n q a (mem_filter.mp ha).2 r hr)
    _ ≤ 2 * (∑ a : ZMod q, energy a) := GoldbachGRHArcs.sum_numerators_le_real q energy hnonneg
    _ ≤ 2 * (C * r * (q : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_left (hEnergy n q hn hqn r hr hr48) (by norm_num)
    _ = _ := by ring

/-- The cost of a reduced Farey cover with an arbitrary choice of denominators and radii. -/
theorem eventually_fareyDenominatorBudget_of_GRH (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Q : Finset ℕ) (r : ℕ → ℝ) (y : ℝ) (D E : Set ℝ),
        (∀ q ∈ Q, 0 < q ∧ q ≤ n ∧ 0 ≤ r q ∧ r q ≤ 1 / 48) →
        (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
        E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
        (∀ t ∈ E, ∃ q ∈ Q, ∃ a ≤ q, a.Coprime q ∧ |t - (a : ℝ) / q| ≤ r q) →
        y * volume.real E ≤ C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 *
          (∑ q ∈ Q, (q : ℝ) * r q) := by
  obtain ⟨C, hC, hEnergy⟩ := allRadius_prime_residue_energy hGRH
  refine ⟨2048 * C, by positivity, ?_⟩
  filter_upwards [eventually_cross_denominator_prime_peak_to_n, eventually_ge_atTop (2 : ℕ)] with n hPeak hn
  intro Q r y D E hQ hy hD hED hEm hEI hApprox
  classical
  let T := Q.sigma reducedNumerators
  let S (i : (q : ℕ) × ℕ) := E ∩ fareyWindow i.1 i.2 (r i.1)
  have hCover : E ⊆ ⋃ i ∈ T, S i := by
    intro t ht
    obtain ⟨q, hq, a, haq, hcop, hDist⟩ := hApprox t ht
    refine Set.mem_iUnion₂.mpr ⟨⟨q, a⟩, mem_sigma.mpr ⟨hq,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le haq), hcop⟩⟩, ht, ?_⟩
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
        ∫ t in fareyWindow i.1 i.2 (r i.1), primeResidualSquare n i.1 i.2 t := by
    obtain ⟨hqpos, hqn, _, _⟩ := hQ i.1 (mem_sigma.mp hi).1
    have hCont : Continuous (primeResidualSquare n i.1 i.2) := by
      unfold primeResidualSquare fullPrimeLogSeries nearRootRationalModel sharpUnitExpSum primeSeriesPhase
      fun_prop
    have hInt : IntegrableOn (primeResidualSquare n i.1 i.2)
        (fareyWindow i.1 i.2 (r i.1)) volume := hCont.continuousOn.integrableOn_Icc
    have hPoint (t : ℝ) (ht : t ∈ S i) : y / 1024 ≤ primeResidualSquare n i.1 i.2 t := by
      simpa only [primeResidualSquare, Int.cast_natCast] using
        (hPeak y D hy hD t (hED ht.1) i.1 (i.2 : ℤ) hqpos hqn).le
    exact (setIntegral_ge_of_const_le_real (hEm.inter measurableSet_Icc) (hFinite i) hPoint
      (hInt.mono_set Set.inter_subset_right)).trans <|
      setIntegral_mono_set hInt (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (fun _ h => Set.inter_subset_right h))
  have hy₀ := (Real.rpow_nonneg (Nat.cast_nonneg n) (1 + 2601 / 20000 : ℝ)).trans hy
  have hSummed := sum_le_sum hEach
  rw [← mul_sum] at hSummed
  have hMajor := (mul_le_mul_of_nonneg_left hVol (show 0 ≤ y / 1024 by positivity)).trans hSummed
  change _ ≤ ∑ i ∈ Q.sigma reducedNumerators, _ at hMajor
  rw [sum_sigma] at hMajor
  have hWindows : (∑ q ∈ Q, ∑ a ∈ reducedNumerators q,
      ∫ t in fareyWindow q a (r q), primeResidualSquare n q a t) ≤
        (2 * C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) * (∑ q ∈ Q, (q : ℝ) * r q) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨hqpos, hqn, hr, hr48⟩ := hQ q hq
    let _ : NeZero q := ⟨hqpos.ne'⟩
    exact sum_prime_residual_windows hEnergy n q hn hqn hr hr48
  have h := mul_le_mul_of_nonneg_left (hMajor.trans hWindows) (by norm_num : (0 : ℝ) ≤ 1024)
  convert h using 1 <;> ring

private theorem harmonic_mass_in_window (Q : Finset ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hQ : ∀ q ∈ Q, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b) :
    (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ 1 + Real.log b - Real.log a := by
  classical
  by_cases hNonempty : Q.Nonempty
  · let m := ⌈a⌉₊
    let M := ⌊b⌋₊
    have hm : 1 ≤ m := Nat.ceil_pos.mpr ha
    have hBounds (q : ℕ) (hq : q ∈ Q) : m ≤ q ∧ q ≤ M :=
      ⟨Nat.ceil_le.mpr (hQ q hq).1, Nat.le_floor (hQ q hq).2⟩
    obtain ⟨q, hq⟩ := hNonempty
    have hmM : m ≤ M := (hBounds q hq).1.trans (hBounds q hq).2
    let lowerDenominators := Icc 1 (m - 1)
    have hd : Disjoint lowerDenominators Q := by
      rw [Finset.disjoint_left]
      intro k hk hkQ
      have hk₁ := (mem_Icc.mp hk).2
      have hk₂ := (hBounds k hkQ).1
      omega
    have hsub : lowerDenominators ∪ Q ⊆ Icc 1 M := by
      intro k hk
      rcases mem_union.mp hk with hk | hk
      · obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
        exact mem_Icc.mpr ⟨hk₁, by omega⟩
      · obtain ⟨hk₁, hk₂⟩ := hBounds k hk
        exact mem_Icc.mpr ⟨hm.trans hk₁, hk₂⟩
    have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => inv_nonneg.mpr (Nat.cast_nonneg k : (0 : ℝ) ≤ k))
    rw [sum_union hd] at hsum
    have hlo : Real.log a ≤ ∑ k ∈ lowerDenominators, (k : ℝ)⁻¹ := by
      calc
        _ ≤ Real.log (m : ℝ) := Real.log_le_log ha (Nat.le_ceil a)
        _ ≤ (harmonic (m - 1) : ℝ) := by
          simpa only [Nat.sub_add_cancel hm] using log_add_one_le_harmonic (m - 1)
        _ = _ := by simp only [lowerDenominators, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hm.trans (hBounds q hq).1)
    have hb : 1 ≤ b := hqR.trans (hQ q hq).2
    have hhi : (∑ k ∈ Icc 1 M, (k : ℝ)⁻¹) ≤ 1 + Real.log b := by
      simpa only [M, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_floor_le_one_add_log b hb
    linarith only [hlo, hhi, hsum]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty, sum_empty]
    linarith only [Real.log_le_log ha hab]

/-- Radius `1 / (q² L⁷)` suffices when all denominators lie in one polylogarithmic window. -/
theorem eventually_nearRootFareyDenominatorBudget_of_GRH (hGRH : Goldbach.GRH) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (y : ℝ) (D E : Set ℝ),
        (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
        E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
        (∀ t ∈ E, ∃ q a : ℕ, Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ A ≤ (q : ℝ) ∧
          (q : ℝ) ≤ Real.sqrt (n : ℝ) ∧ a ≤ q ∧ a.Coprime q ∧
          |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 7)) →
        y * volume.real E ≤ C * (n : ℝ) * (1 + (A : ℝ) * Real.log (1 + Real.log (n : ℝ))) /
          (1 + Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨C, hC, hBudget⟩ := eventually_fareyDenominatorBudget_of_GRH hGRH
  refine ⟨C, hC, ?_⟩
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 47
  filter_upwards [hBudget, eventually_ge_atTop (2 : ℕ), hlog] with n hBn hn hLn
  intro y D E hy hD hED hEm hEI hApprox
  classical
  let L : ℝ := 1 + Real.log (n : ℝ)
  let s : ℝ := Real.sqrt (n : ℝ)
  change 47 ≤ Real.log (n : ℝ) at hLn
  have hL48 : 48 ≤ L := by dsimp [L]; linarith
  have hL₁ : 1 ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsn : s ≤ (n : ℝ) := by
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hn₁ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg n))
  have hlow : 0 < s / L ^ A := by positivity
  have hhigh : s / L ^ A ≤ s := div_le_self hs.le (one_le_pow₀ hL₁)
  let Q := (Icc 1 n).filter (fun q : ℕ => s / L ^ A ≤ (q : ℝ) ∧ (q : ℝ) ≤ s)
  let r (q : ℕ) : ℝ := 1 / ((q : ℝ) ^ 2 * L ^ 7)
  have hWidths (q : ℕ) (hq : q ∈ Q) : 0 < q ∧ q ≤ n ∧ 0 ≤ r q ∧ r q ≤ 1 / 48 := by
    obtain ⟨hq₀, hqn⟩ := mem_Icc.mp (mem_filter.mp hq).1
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
    refine ⟨hq₀, hqn, by dsimp [r]; positivity, ?_⟩
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 48)
    have hpow : L ≤ L ^ 7 := by simpa using pow_le_pow_right₀ hL₁ (show 1 ≤ 7 by decide)
    exact hL48.trans (hpow.trans (le_mul_of_one_le_left (pow_nonneg hL.le _) (one_le_pow₀ hq₁)))
  have hCover (t : ℝ) (ht : t ∈ E) : ∃ q ∈ Q, ∃ a ≤ q, a.Coprime q ∧ |t - (a : ℝ) / q| ≤ r q := by
    obtain ⟨q, a, hq₁, hq₂, ha, hc, hDist⟩ := hApprox t ht
    have hq₀ : 0 < q := by exact_mod_cast hlow.trans_le hq₁
    have hqn : q ≤ n := by exact_mod_cast hq₂.trans hsn
    exact ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq₀, hqn⟩, hq₁, hq₂⟩, a, ha, hc, hDist⟩
  have hHarm := harmonic_mass_in_window Q hlow hhigh (fun q hq => (mem_filter.mp hq).2)
  have hLog : 1 + Real.log s - Real.log (s / L ^ A) = 1 + (A : ℝ) * Real.log L := by
    rw [Real.log_div hs.ne' (pow_pos hL _).ne', Real.log_pow]
    ring
  rw [hLog] at hHarm
  have hCosts : (∑ q ∈ Q, (q : ℝ) * r q) = L⁻¹ ^ 7 * ∑ q ∈ Q, (q : ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast (hWidths q hq).1.ne'
    dsimp [r]
    field_simp [hq₀, hL.ne']
  calc
    _ ≤ C * (n : ℝ) * L ^ 4 * (∑ q ∈ Q, (q : ℝ) * r q) :=
      hBn Q r y D E hWidths hy hD hED hEm hEI hCover
    _ ≤ C * (n : ℝ) * L ^ 4 * (L⁻¹ ^ 7 * (1 + (A : ℝ) * Real.log L)) := by
      rw [hCosts]
      gcongr
    _ = _ := by
      change C * (n : ℝ) * L ^ 4 * (L⁻¹ ^ 7 * (1 + (A : ℝ) * Real.log L)) =
        C * (n : ℝ) * (1 + (A : ℝ) * Real.log L) / L ^ 3
      field_simp [hL.ne']

theorem eventually_nearRootFarey_peak_mass_le_of_GRH (hGRH : Goldbach.GRH) (A : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D E : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
      E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
      (∀ t ∈ E, ∃ q a : ℕ, Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ A ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt (n : ℝ) ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 7)) →
      y * volume.real E ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨C, _, hBudget⟩ := eventually_nearRootFareyDenominatorBudget_of_GRH hGRH A
  have hLogDiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hInv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hTendsto : Tendsto (fun x : ℝ => C * ((1 + (A : ℝ) * Real.log x) / x)) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, zero_add] using
      (tendsto_const_nhds (x := C)).mul (hInv.add ((tendsto_const_nhds (x := (A : ℝ))).mul hLogDiv))
  have hLTop : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hBudget, (hTendsto.comp hLTop).eventually_lt_const hε] with n hBn hSmall
  intro y D E hy hD hED hEm hEI hCover
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  change C * ((1 + (A : ℝ) * Real.log L) / L) < ε at hSmall
  calc
    y * volume.real E ≤ C * (n : ℝ) * (1 + (A : ℝ) * Real.log L) / L ^ 3 :=
      hBn y D E hy hD hED hEm hEI hCover
    _ = (C * ((1 + (A : ℝ) * Real.log L) / L)) * (n : ℝ) / L ^ 2 := by field_simp [hL.ne']
    _ ≤ _ := by gcongr

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_fareyDenominatorBudget_of_GRH
#print axioms Goldbach.PrivateResearch.eventually_nearRootFareyDenominatorBudget_of_GRH
#print axioms Goldbach.PrivateResearch.eventually_nearRootFarey_peak_mass_le_of_GRH
