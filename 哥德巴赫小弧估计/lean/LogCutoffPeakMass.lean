import DyadicWeightedPrimePairCriterion
import LogPrefixNormalization
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The least dyadic depth whose real endpoint is at most `n / (1 + log n)^6`. -/
noncomputable def logCutoffDyadicDepth (n : ℕ) : ℕ :=
  ⌈Real.logb 2 ((1 + Real.log n)^6)⌉₊

theorem eventually_logCutoffDyadicDepth_bounds :
    ∀ᶠ n : ℕ in atTop,
      let k := logCutoffDyadicDepth n
      let U := (n : ℝ) / (1 + Real.log n)^6
      let X := rectangularDyadicCutoff n k
      0 < k ∧ (k : ℝ) < 1 + 6 * Real.log (1 + Real.log n) / Real.log 2 ∧
        (n : ℝ)^(13 / 25 : ℝ) ≤ U / 3 ∧ U / 3 ≤ (X : ℝ) ∧
        (X : ℝ) ≤ rectangularDyadicPoint n k ∧ rectangularDyadicPoint n k ≤ U ∧
        (1 / 2 : ℝ) ≤ 1 - (X : ℝ) / n := by
  have hLogLarge := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hPowerLarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 25)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hLogLarge, hPowerLarge, eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := 2 / 25) (a := 1 / 2) (by norm_num) (by norm_num)]
    with n hLog hPower hn hSmall
  intro k U X
  let L : ℝ := 1 + Real.log n
  change 1 ≤ Real.log (n : ℝ) at hLog
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 2 ≤ L := by dsimp only [L]; linarith only [hLog]
  have hL₀ : 0 < L := by positivity
  have hDen : 2 ≤ L^6 := by
    exact (by norm_num : (2 : ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) hL 6)
  have hDen₀ : 0 < L^6 := pow_pos hL₀ _
  have hBase : (1 : ℝ) < 2 := by norm_num
  have hLogb₀ : 0 < Real.logb 2 (L^6) := Real.logb_pos hBase (by linarith only [hDen])
  have hk := Nat.le_ceil (Real.logb 2 (L^6))
  have hk' := Nat.ceil_lt_add_one hLogb₀.le
  change Real.logb 2 (L^6) ≤ (k : ℝ) at hk
  change (k : ℝ) < Real.logb 2 (L^6) + 1 at hk'
  have hK₀ : 0 < k := Nat.cast_pos.mp (hLogb₀.trans_le hk)
  have hK : (k : ℝ) < 1 + 6 * Real.log L / Real.log 2 := by
    rw [Real.logb, Real.log_pow] at hk'
    norm_num at hk'
    linarith only [hk']
  have hPowlo : L^6 ≤ (2 : ℝ)^k := by
    rw [← Real.rpow_natCast (2 : ℝ) k]
    exact (Real.logb_le_iff_le_rpow hBase hDen₀).mp hk
  have hPowhi : (2 : ℝ)^k < 2 * L^6 := by
    rw [← Real.rpow_natCast (2 : ℝ) k]
    have hi := Real.rpow_lt_rpow_of_exponent_lt hBase hk'
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1) hDen₀, Real.rpow_one, mul_comm] at hi
    exact hi
  have hPointlo : U / 2 < rectangularDyadicPoint n k := by
    change (n : ℝ) / L^6 / 2 < (n : ℝ) / (2 : ℝ)^k
    rw [div_div]
    exact div_lt_div_of_pos_left hn₀ (by positivity) (by linarith only [hPowhi])
  have hPointhi : rectangularDyadicPoint n k ≤ U :=
    div_le_div_of_nonneg_left hn₀.le hDen₀ hPowlo
  have hPoint₀ : 0 ≤ rectangularDyadicPoint n k := by unfold rectangularDyadicPoint; positivity
  have hXhi : (X : ℝ) ≤ rectangularDyadicPoint n k := Nat.floor_le hPoint₀
  have hXlo' : rectangularDyadicPoint n k < (X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hScale : (n : ℝ)^(13 / 25 : ℝ) ≤ U / 3 := by
    have hAux : L^6 ≤ (1 / 2 : ℝ)^6 * (n : ℝ)^(12 / 25 : ℝ) := calc
      _ ≤ ((1 / 2 : ℝ) * (n : ℝ)^(2 / 25 : ℝ))^6 :=
        pow_le_pow_left₀ hL₀.le hSmall 6
      _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hn₀.le]; norm_num
    have hDen' : 3 * L^6 ≤ (n : ℝ)^(12 / 25 : ℝ) := by
      nlinarith only [hAux, Real.rpow_nonneg hn₀.le (12 / 25 : ℝ)]
    change (n : ℝ)^(13 / 25 : ℝ) ≤ (n : ℝ) / L^6 / 3
    rw [div_div, mul_comm (L^6), le_div_iff₀ (by positivity)]
    calc
      _ ≤ (n : ℝ)^(13 / 25 : ℝ) * (n : ℝ)^(12 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_left hDen' (by positivity)
      _ = n := by rw [← Real.rpow_add hn₀]; norm_num
  have hLarge : 2 ≤ U / 3 := hPower.trans hScale
  have hXlo : U / 3 ≤ (X : ℝ) := by linarith only [hLarge, hPointlo, hXlo']
  have hHalf : (X : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn₀]
    calc
      _ ≤ U := hXhi.trans hPointhi
      _ ≤ (n : ℝ) / 2 := div_le_div_of_nonneg_left hn₀.le (by norm_num) hDen
      _ = _ := by ring
  exact ⟨hK₀, hK, hScale, hXlo, hXhi, hPointhi, by linarith only [hHalf]⟩

/-- The late interval with integer endpoints and model length `n - X`. -/
noncomputable def rectangularIntervalPrimePairDeviation (n X : ℕ) (h : ℤ) : ℂ :=
  (rectangularMangoldtIntervalShift X n h.natAbs : ℂ) -
    ((n : ℂ) - (X : ℂ)) * infiniteMangoldtCorrelation h

theorem rectangularIntervalPrimePairDeviation_sub_dyadic (n k : ℕ) (h : ℤ) :
    rectangularIntervalPrimePairDeviation n (rectangularDyadicCutoff n k) h -
      rectangularDyadicPrimePairDeviation n h k =
        (((rectangularDyadicCutoff n k : ℝ) - rectangularDyadicPoint n k : ℝ) : ℂ) *
          infiniteMangoldtCorrelation h := by
  have hCut : rectangularDyadicCutoff n k ≤ n := by
    simpa only [rectangularDyadicCutoff_zero] using
      rectangularDyadicCutoff_antitone n (Nat.zero_le k)
  have hCounts := rectangularMangoldtShift_eq_prefix_add_interval (h := h.natAbs) hCut
  have hErrors := rectangularPrimePairDeviation_sub_dyadic n h k
  unfold rectangularPrimePairDeviation at hErrors
  rw [hCounts, Complex.ofReal_add] at hErrors
  unfold rectangularIntervalPrimePairDeviation
  push_cast
  linear_combination hErrors

/-- Changing from the integer interval length to the exact sum of dyadic
lengths costs less than one copy of the singular model. -/
theorem eventually_intervalPrimePairError_le_dyadic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (k : ℕ),
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ)^(-(3 / 25) : ℝ) →
      lateRectangularPairError n (rectangularDyadicCutoff n k) J ≤
        ε * n / (1 + Real.log n)^2 + rectangularDyadicWeightedPrimePairError n J k := by
  filter_upwards [eventually_mediumPrimeShifts_count_and_model_le, eventually_packetBand_halfRadius_scale,
    eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := 1 / 4) (a := 1) (by norm_num) (by norm_num),
    eventually_packet_count_perturbation_le (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (1 / 2 : ℝ) < 161 / 200) hε] with n hModel hRadius hn hLog hPert
  intro J k hJ hMean
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  let S := mediumEvenPrimeShifts n
  let ρ (h : ℤ) := 1 - plateauLagWeight (packetBandRadius n / 2) h
  let A := rectangularIntervalPrimePairDeviation n (rectangularDyadicCutoff n k)
  let B (h : ℤ) := rectangularDyadicPrimePairDeviation n h k
  have hSupport : S ⊆ Icc (-(64 * ((packetFejerMesh n : ℤ) - 1)))
      (64 * ((packetFejerMesh n : ℤ) - 1)) :=
    fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  have hρ (h : ℤ) (_ : h ∈ S) : 0 ≤ ρ h ∧ ρ h ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := plateauWeight_between_zero_one hRadius.1 h
    exact ⟨sub_nonneg.mpr hhi, sub_le_self _ hlo⟩
  have hPoint₀ : 0 ≤ rectangularDyadicPoint n k := by unfold rectangularDyadicPoint; positivity
  have hδ₀ : 0 ≤ rectangularDyadicPoint n k - (rectangularDyadicCutoff n k : ℝ) :=
    sub_nonneg.mpr (Nat.floor_le hPoint₀)
  have hδ₁ : rectangularDyadicPoint n k - (rectangularDyadicCutoff n k : ℝ) ≤ 1 :=
    sub_le_iff_le_add.mpr (by
      simpa only [rectangularDyadicCutoff, add_comm] using (Nat.lt_floor_add_one (rectangularDyadicPoint n k)).le)
  have hNorm (h : ℤ) (hh : h ∈ S) : ‖A h - B h‖ ≤ 2 * (n : ℝ)^(1 / 2 : ℝ) := by
    change ‖rectangularIntervalPrimePairDeviation n (rectangularDyadicCutoff n k) h -
      rectangularDyadicPrimePairDeviation n h k‖ ≤ _
    rw [rectangularIntervalPrimePairDeviation_sub_dyadic, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hδ₀]
    calc
      _ ≤ ‖infiniteMangoldtCorrelation h‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ₁ (norm_nonneg (infiniteMangoldtCorrelation h))
      _ ≤ 2 * (1 + Real.log n)^2 := (hModel h hh).2
      _ ≤ 2 * ((n : ℝ)^(1 / 4 : ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by simpa only [one_mul] using hLog) 2) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  have hAbs := hPert J S (fun h => A h - B h) hJ hMean hSupport hNorm
  exact (signed_moment_sum_le_of_difference S ρ (intervalWeightFourierMoment w) A B hρ).trans
    ((add_le_add le_rfl hAbs).trans_eq (add_comm _ _))

/-- The normalized log-prefix estimate yields a peak bound through dyadic
slices with cutoff at the logarithmic scale. -/
theorem eventually_logCutoff_dyadicPrimePairError_controls_peak_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) ∧
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2 * (n : ℝ)^(-(3 / 25) : ℝ) ∧
        (1 / 4 : ℝ)^64 * (y * volume.real D) ≤
          512 * (ε * n / (1 + Real.log n)^2 +
            rectangularDyadicWeightedPrimePairError n J (logCutoffDyadicDepth n)) := by
  have hThird : 0 < ε / 3 := by positivity
  filter_upwards [eventually_logCutoffDyadicDepth_bounds,
    eventually_rectangularPrimePairError_controls_peak_mass hThird,
    eventually_log_prefix_pair_le hThird, eventually_intervalPrimePairError_le_dyadic hThird]
    with n hCut hPeak hNorm hRound
  intro y D hy hD hWindow hPeaks
  let k := logCutoffDyadicDepth n
  let X := rectangularDyadicCutoff n k
  let s : ℝ := 1 - (X : ℝ) / n
  let M : ℝ := (1 / 4 : ℝ)^64 * (y * volume.real D)
  let e : ℝ := (ε / 3) * n / (1 + Real.log n)^2
  obtain ⟨_, _, hScale, hXlo, hXhi, hPointhi, hHalf⟩ := hCut
  change (1 / 2 : ℝ) ≤ s at hHalf
  have hs₀ : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hHalf
  have hs₁ : s ≤ 1 := sub_le_self _ (by positivity)
  have hM : 0 ≤ M := mul_nonneg (by norm_num)
    (mul_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hy) measureReal_nonneg)
  have he : 0 ≤ e := by positivity
  obtain ⟨J, hJ, hBack, hMean, hMass⟩ := hPeak y D hy hD hWindow hPeaks
  refine ⟨J, hJ, hBack, hMean, ?_⟩
  have hN := hNorm J X hJ hMean (hScale.trans hXlo) (hXhi.trans hPointhi)
  have hR := hRound J k hJ hMean
  have hFirst : s * M ≤ 256 * (s * e + s * rectangularWeightedPrimePairError n J) := by
    simpa only [mul_add, mul_left_comm s (256 : ℝ)] using mul_le_mul_of_nonneg_left hMass hs₀
  have hPaid : s * e ≤ e := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs₁ he
  have hSecond : s * M ≤ 256 * (3 * e + rectangularDyadicWeightedPrimePairError n J k) := by
    change s * rectangularWeightedPrimePairError n J ≤ e + lateRectangularPairError n X J at hN
    change lateRectangularPairError n X J ≤ e + rectangularDyadicWeightedPrimePairError n J k at hR
    linarith only [hFirst, hPaid, hN, hR]
  have hThirdMass := (mul_le_mul_of_nonneg_right hHalf hM).trans hSecond
  change M ≤ 512 * (ε * (n : ℝ) / (1 + Real.log n)^2 + rectangularDyadicWeightedPrimePairError n J k)
  rw [show ε * (n : ℝ) / (1 + Real.log n)^2 = 3 * e by dsimp only [e]; ring]
  linarith only [hThirdMass]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_logCutoffDyadicDepth_bounds
#print axioms Goldbach.PrivateResearch.rectangularIntervalPrimePairDeviation_sub_dyadic
#print axioms Goldbach.PrivateResearch.eventually_intervalPrimePairError_le_dyadic
#print axioms Goldbach.PrivateResearch.eventually_logCutoff_dyadicPrimePairError_controls_peak_mass
