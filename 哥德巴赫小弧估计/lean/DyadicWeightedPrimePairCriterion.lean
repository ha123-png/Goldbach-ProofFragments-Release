import FejerMomentAbsoluteMass
import RectangularDyadicPrefix
import RectangularPrimePairCriterion

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The count on `(X, 2X]` and its singular model with real length `X`. -/
noncomputable def rectangularDyadicSlicePrimePairDeviation (n : ℕ) (h : ℤ) (j : ℕ) : ℂ :=
  (rectangularDyadicSliceShift n h.natAbs j : ℂ) -
    (rectangularDyadicPoint n (j + 1) : ℂ) * infiniteMangoldtCorrelation h

noncomputable def rectangularDyadicPrimePairDeviation (n : ℕ) (h : ℤ) (L : ℕ) : ℂ :=
  ∑ j ∈ range L, rectangularDyadicSlicePrimePairDeviation n h j

noncomputable def rectangularDyadicWeightedPrimePairError (n : ℕ) (J : Finset ℕ) (L : ℕ) : ℝ :=
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  ∑ h ∈ mediumEvenPrimeShifts n, (1 - plateauLagWeight (packetBandRadius n / 2) h) *
    (intervalWeightFourierMoment w h * rectangularDyadicPrimePairDeviation n h L).re

theorem rectangularDyadicWeightedPrimePairError_eq_sum_slices (n : ℕ) (J : Finset ℕ) (L : ℕ) :
    rectangularDyadicWeightedPrimePairError n J L =
      ∑ j ∈ range L, ∑ h ∈ mediumEvenPrimeShifts n,
        (1 - plateauLagWeight (packetBandRadius n / 2) h) *
          (intervalWeightFourierMoment (shiftedFejerPowerSum (packetFejerMesh n) J 64) h *
            rectangularDyadicSlicePrimePairDeviation n h j).re := by
  unfold rectangularDyadicWeightedPrimePairError rectangularDyadicPrimePairDeviation
  simp only [Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_comm

theorem rectangularPrimePairDeviation_sub_dyadic (n : ℕ) (h : ℤ) (L : ℕ) :
    rectangularPrimePairDeviation n h - rectangularDyadicPrimePairDeviation n h L =
      (rectangularMangoldtShift (rectangularDyadicCutoff n L) h.natAbs : ℂ) -
        (rectangularDyadicPoint n L : ℂ) * infiniteMangoldtCorrelation h := by
  unfold rectangularPrimePairDeviation rectangularDyadicPrimePairDeviation
    rectangularDyadicSlicePrimePairDeviation
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    sum_rectangularDyadicSlice_starts,
    rectangularMangoldtShift_eq_dyadic_prefix_add_slices n h.natAbs L]
  push_cast
  ring

theorem eventually_mediumPrimeShifts_count_and_model_le :
    ∀ᶠ n : ℕ in atTop, ∀ h ∈ mediumEvenPrimeShifts n,
      h.natAbs ≤ n ∧ ‖infiniteMangoldtCorrelation h‖ ≤ 2 * (1 + Real.log n)^2 := by
  obtain ⟨C, _, hTail⟩ := norm_smallDenominatorMangoldtCorrelation_infinite_sub_at_n_le
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 23 / 50)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C
  filter_upwards [eventually_mediumEvenPrimeShifts_range, eventually_ge_atTop (1 : ℕ), hGrow]
    with n hRange hn hg h hh
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  obtain ⟨_, hlo, hhi⟩ := hRange h hh
  have hnz : h ≠ 0 := by
    intro he
    rw [he, Int.natAbs_zero, Nat.cast_zero] at hlo
    exact (not_lt_of_ge (by positivity) hlo)
  refine ⟨Nat.cast_le.mp (hhi.trans ?_), ?_⟩
  · simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (13 / 25 : ℝ) ≤ 1))
  · have hTiny : C * (n : ℝ)^(-(23 / 50) : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hn₀.le, ← div_eq_mul_inv]
      exact (div_le_one (Real.rpow_pos_of_pos hn₀ _)).mpr hg
    calc
      _ ≤ ‖infiniteMangoldtCorrelation h - smallDenominatorMangoldtCorrelation n h‖ +
          ‖smallDenominatorMangoldtCorrelation n h‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (infiniteMangoldtCorrelation h - smallDenominatorMangoldtCorrelation n h)
            (smallDenominatorMangoldtCorrelation n h)
      _ ≤ 1 + (1 + Real.log n)^2 :=
        add_le_add ((hTail n h hn hnz hhi).trans hTiny)
          ((norm_smallDenominatorMangoldtCorrelation_le_centerMass n h).trans
            (smallDenominatorMangoldtCenterMass_le_log_sq n))
      _ ≤ _ := by nlinarith only [Real.log_natCast_nonneg n, sq_nonneg (Real.log n)]

theorem eventually_norm_rectangularPrimePairDeviation_sub_dyadic_le {θ γ : ℝ} (hθγ : θ < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, rectangularDyadicPoint n L ≤ (n : ℝ)^θ →
      ∀ h ∈ mediumEvenPrimeShifts n,
        ‖rectangularPrimePairDeviation n h - rectangularDyadicPrimePairDeviation n h L‖ ≤
          3 * (n : ℝ)^γ := by
  let κ := (γ - θ) / 2
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mediumPrimeShifts_count_and_model_le,
    eventually_rectangularMangoldtShift_prefix_le_rpow_of_lt hθγ,
    eventually_logScale_le_rpow (a := 1) hκ (by norm_num)] with n hn hShift hCount hLog
  intro L hL h hh
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPoint₀ : 0 ≤ rectangularDyadicPoint n L := by unfold rectangularDyadicPoint; positivity
  have hCutN : rectangularDyadicCutoff n L ≤ n := by
    simpa only [rectangularDyadicCutoff_zero] using
      rectangularDyadicCutoff_antitone n (Nat.zero_le L)
  have hCut : (rectangularDyadicCutoff n L : ℝ) ≤ (n : ℝ)^θ :=
    (Nat.floor_le hPoint₀).trans hL
  have hModel : rectangularDyadicPoint n L * ‖infiniteMangoldtCorrelation h‖ ≤
      2 * (n : ℝ)^γ := calc
    _ ≤ (n : ℝ)^θ * (2 * (1 + Real.log n)^2) :=
      mul_le_mul hL (hShift h hh).2 (norm_nonneg _) (by positivity)
    _ ≤ (n : ℝ)^θ * (2 * ((n : ℝ)^κ)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by simpa only [one_mul] using hLog) 2) (by norm_num)) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
      congr 2
      norm_num [κ]
  rw [rectangularPrimePairDeviation_sub_dyadic]
  apply (norm_sub_le ..).trans
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hPoint₀,
    Real.norm_of_nonneg (rectangularMangoldtShift_nonneg _ _)]
  calc
    _ ≤ (n : ℝ)^γ + 2 * (n : ℝ)^γ :=
      add_le_add (hCount _ _ hCutN (hShift h hh).1 hCut) hModel
    _ = _ := by ring

/-- Dropping the count and its matching model costs at most the prescribed
budget on every selected grid satisfying the packet mean bound. -/
theorem eventually_abs_rectangularWeightedPrimePairError_sub_dyadic_le {θ ε : ℝ}
    (hθ : θ < 161 / 200) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (L : ℕ),
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ)^(-(3 / 25) : ℝ) →
      rectangularDyadicPoint n L ≤ (n : ℝ)^θ →
      |rectangularWeightedPrimePairError n J - rectangularDyadicWeightedPrimePairError n J L| ≤
        ε * n / (1 + Real.log n)^2 := by
  obtain ⟨γ, hθγ, hγ⟩ := exists_between hθ
  filter_upwards [eventually_norm_rectangularPrimePairDeviation_sub_dyadic_le hθγ,
    eventually_packet_count_perturbation_le (by norm_num : (0 : ℝ) < 3) hγ hε,
    eventually_packetBand_halfRadius_scale] with n hCount hPert hRadius
  intro J L hJ hMean hL
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  let S := mediumEvenPrimeShifts n
  let ρ (h : ℤ) := 1 - plateauLagWeight (packetBandRadius n / 2) h
  let A := rectangularPrimePairDeviation n
  let B (h : ℤ) := rectangularDyadicPrimePairDeviation n h L
  have hSupport : S ⊆ Icc (-(64 * ((packetFejerMesh n : ℤ) - 1)))
      (64 * ((packetFejerMesh n : ℤ) - 1)) :=
    fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  let E (h : ℤ) := A h - B h
  have hAbs := hPert J S E hJ hMean hSupport (hCount L hL)
  have hρ (h : ℤ) (_ : h ∈ S) : 0 ≤ ρ h ∧ ρ h ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := plateauWeight_between_zero_one hRadius.1 h
    exact ⟨sub_nonneg.mpr hhi, sub_le_self _ hlo⟩
  have hAB := signed_moment_sum_le_of_difference S ρ (intervalWeightFourierMoment w) A B hρ
  have hBA := signed_moment_sum_le_of_difference S ρ (intervalWeightFourierMoment w) B A hρ
  have hReverse (h : ℤ) : ‖intervalWeightFourierMoment w h * (B h - A h)‖ =
      ‖intervalWeightFourierMoment w h * E h‖ := by
    rw [show B h - A h = -E h by dsimp only [E]; ring, mul_neg, norm_neg]
  simp only [hReverse] at hBA
  change |(∑ h ∈ S, ρ h * (intervalWeightFourierMoment w h * A h).re) -
    (∑ h ∈ S, ρ h * (intervalWeightFourierMoment w h * B h).re)| ≤ _
  exact abs_le.mpr ⟨by linarith only [hBA, hAbs], by linarith only [hAB, hAbs]⟩

/-- A common depth at the `n^0.78` scale leaves only the retained dyadic
slice errors in the peak bound. -/
theorem eventually_dyadicPrimePairError_controls_peak_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ (J : Finset ℕ) (L : ℕ), J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) ∧
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2 * (n : ℝ)^(-(3 / 25) : ℝ) ∧
        0 < L ∧ (n : ℝ)^(39 / 50 : ℝ) / 2 < rectangularDyadicPoint n L ∧
        rectangularDyadicPoint n L ≤ (n : ℝ)^(39 / 50 : ℝ) ∧
        (∀ j ∈ range L, (n : ℝ)^(39 / 50 : ℝ) / 2 < rectangularDyadicPoint n (j + 1)) ∧
        (1 / 4 : ℝ)^64 * (y * volume.real D) ≤
          256 * (ε * n / (1 + Real.log n)^2 + rectangularDyadicWeightedPrimePairError n J L) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_rectangularPrimePairError_controls_peak_mass (half_pos hε),
    eventually_abs_rectangularWeightedPrimePairError_sub_dyadic_le
      (by norm_num : (39 / 50 : ℝ) < 161 / 200) (half_pos hε)] with n hn hPeak hPert
  intro y D hy hD hWindow hPeaks
  obtain ⟨L, hL₀, hLlo, hLhi⟩ := exists_rectangularDyadicPoint_near_rpow_of_lt_one
    (by norm_num : (39 / 50 : ℝ) < 1) hn
  obtain ⟨J, hJ, hBack, hMean, hMass⟩ := hPeak y D hy hD hWindow hPeaks
  have hAbs := (abs_le.mp (hPert J L hJ hMean hLhi)).2
  refine ⟨J, L, hJ, hBack, hMean, hL₀, hLlo, hLhi, ?_, hMass.trans ?_⟩
  · intro j hj
    exact hLlo.trans_le (rectangularDyadicPoint_antitone n (mem_range.mp hj))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    linarith only [hAbs, show ε * (n : ℝ) / (1 + Real.log n)^2 =
      2 * ((ε / 2) * (n : ℝ) / (1 + Real.log n)^2) by ring]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.rectangularDyadicWeightedPrimePairError_eq_sum_slices
#print axioms Goldbach.PrivateResearch.rectangularPrimePairDeviation_sub_dyadic
#print axioms Goldbach.PrivateResearch.eventually_norm_rectangularPrimePairDeviation_sub_dyadic_le
#print axioms Goldbach.PrivateResearch.eventually_abs_rectangularWeightedPrimePairError_sub_dyadic_le
#print axioms Goldbach.PrivateResearch.eventually_dyadicPrimePairError_controls_peak_mass
