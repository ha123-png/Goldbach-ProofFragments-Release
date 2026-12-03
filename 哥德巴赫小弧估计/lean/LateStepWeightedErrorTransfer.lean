import RectangularPrimePairCriterion

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem abs_weighted_moment_difference_le
    (S : Finset ℤ) (ρ : ℤ → ℝ) (m A B : ℤ → ℂ)
    (hρ : ∀ h ∈ S, 0 ≤ ρ h ∧ ρ h ≤ 1) :
    |(∑ h ∈ S, ρ h * (m h * A h).re) - ∑ h ∈ S, ρ h * (m h * B h).re| ≤
      ∑ h ∈ S, ‖m h * (A h - B h)‖ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h hh => ?_)
  rw [← mul_sub, ← Complex.sub_re, ← mul_sub, abs_mul, abs_of_nonneg (hρ h hh).1]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hρ h hh).1).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hρ h hh).2)

theorem eventually_abs_rectangularWeightedPrimePairError_le_of_energy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ x ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n / (1 + Real.log n)^8 ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ)^(-(3/25) : ℝ) →
      (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2) ≤ (ε/5) * n / (1 + Real.log n)^2 →
      |rectangularWeightedPrimePairError n J| ≤ ε * n / (1 + Real.log n)^2 := by
  let η := ε/5
  have hη : 0 < η := by positivity
  obtain ⟨C, hC, hTail⟩ := norm_smallDenominatorMangoldtCorrelation_infinite_sub_at_n_le
  filter_upwards [eventually_nearRoot_mangoldt_center_model_parity_budget 1 hη,
    eventually_abs_oddPrime_plateauFejerGram_le hη,
    eventually_plateau_fejer_mangoldt_model_budget 1 hη,
    eventually_packetBand_halfRadius_scale, eventually_mediumEvenPrimeShifts_range,
    eventually_rectangular_pair_correction_le, eventually_ge_atTop (1 : ℕ),
    eventually_fejer_supported_count_perturbation_le (show 0 < 2 * C + 9 by positivity)
      (by norm_num : (27/50 : ℝ) < 3/5) hη] with
        n hModel hPr hTri hScale hRange hCorr hn hPert
  intro D J M w hJ hWin hNear hBack hMean hEnergy
  let r := packetBandRadius n/2
  let K := η*n/(1 + Real.log n)^2
  let F := weightedSmallCenterModel n M n J
  let S := mediumEvenPrimeShifts n
  let ρ (h : ℤ) := 1 - plateauLagWeight r h
  let A (h : ℤ) := (oddPrimeLogShift n h : ℂ) -
    ((n : ℂ) - (↑|h| : ℂ)) * smallDenominatorMangoldtCorrelation n h
  let B := rectangularPrimePairDeviation n
  have hPacket := fun t (ht : t ∈ D) => (hWin ht).2
  have hQ : (n : ℝ) ≤ (n : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
  have hBound := (hModel D J n hQ hJ hPacket hNear hBack hMean).2
  have hMain : |(∑ h ∈ evenFejerShifts M, F h).re| ≤ K :=
    (Complex.abs_re_le_norm _).trans hBound
  have hReal : |plateauGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n))| ≤ K :=
    hPr D J hJ hPacket hBack r hScale.1 hScale.2.2
  have hTr := (hTri D J hJ hPacket hBack r n hScale.1 hScale.2.2 hQ).2.2
  let Z := fejerTaperedMangoldtModelPair n M n J (plateauLagWeight r) Even
  have hZ : Z.re = ∑ h ∈ evenFejerShifts M, plateauLagWeight r h * (F h).re := by
    simp only [Z, fejerTaperedMangoldtModelPair, evenFejerShifts, F, weightedSmallCenterModel,
      Complex.re_sum, Complex.re_ofReal_mul]
  have hModelTr : |∑ h ∈ evenFejerShifts M, plateauLagWeight r h * (F h).re| ≤ K :=
    hZ ▸ (Complex.abs_re_le_norm Z).trans hTr
  have hEnergyNonneg : 0 ≤ (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    have hM : 0 < M := by unfold M packetFejerMesh; omega
    exact mul_nonneg (fejer_weight_between_zero_and_grid hM J t).1 (sq_nonneg _)
  have hFinite : |taperedPrimePairError n M n r J| ≤ K + K + K + K := by
    have hEq := oddPrime_energy_eq_tapered_error n M n r hScale.1 J
    change (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2) =
      plateauGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n)) +
        (∑ h ∈ evenFejerShifts M, F h).re -
        (∑ h ∈ evenFejerShifts M, plateauLagWeight r h * (F h).re) +
        taperedPrimePairError n M n r J at hEq
    rw [abs_le] at hReal hMain hModelTr ⊢
    constructor <;> linarith only [hEq, hEnergy, hEnergyNonneg, hReal.1, hReal.2,
      hMain.1, hMain.2, hModelTr.1, hModelTr.2]
  have hSupport : S ⊆ Icc (-(64*((M : ℤ)-1))) (64*((M : ℤ)-1)) :=
    fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  have hρ (h : ℤ) (_ : h ∈ S) : 0 ≤ ρ h ∧ ρ h ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := plateauWeight_between_zero_one hScale.1 h
    exact ⟨sub_nonneg.mpr hhi, sub_le_self _ hlo⟩
  have hPoint (h : ℤ) (hh : h ∈ S) : ‖A h - B h‖ ≤ (2*C+9)*(n : ℝ)^(27/50 : ℝ) := by
    obtain ⟨_, hLow, hHigh⟩ := hRange h hh
    have hNonzero : h ≠ 0 := by
      intro hz
      subst h
      exact (not_lt_of_ge (show 0 ≤ (n : ℝ)^(23/100 : ℝ)/3 by positivity)) (by simpa using hLow)
    have hnR : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
    let T := ((n : ℂ) - (↑|h| : ℂ))
    have hCoeff : ‖T‖ ≤ 2 * (n : ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      have hAbs : ‖(↑|h| : ℂ)‖ = (h.natAbs : ℝ) := by
        rw [Complex.norm_intCast]
        simp only [Nat.cast_natAbs, Int.cast_abs, abs_abs]
      rw [Complex.norm_natCast, hAbs]
      have hN : (h.natAbs : ℝ) ≤ n := hHigh.trans
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (13/25 : ℝ) ≤ 1))
      linarith only [hN]
    have hId : A h - B h =
        (((oddPrimeLogShift n h : ℂ) - T * infiniteMangoldtCorrelation h) - B h) +
          T * (infiniteMangoldtCorrelation h - smallDenominatorMangoldtCorrelation n h) := by
      dsimp only [A, T]
      ring
    have hModelPoint : ‖T * (infiniteMangoldtCorrelation h - smallDenominatorMangoldtCorrelation n h)‖ ≤
        2*C*(n : ℝ)^(27/50 : ℝ) := by
      rw [norm_mul]
      refine (mul_le_mul hCoeff (hTail n h hn hNonzero hHigh) (norm_nonneg _) (by positivity)).trans_eq ?_
      calc
        _ = (2 * C) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(23/50) : ℝ)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    rw [hId]
    refine (norm_add_le _ _).trans ((add_le_add (hCorr h hh) hModelPoint).trans_eq ?_)
    ring
  have hAbs := hPert J S (fun h => A h - B h) hMean hSupport hPoint
  have hDifference := (abs_weighted_moment_difference_le S ρ (intervalWeightFourierMoment w) A B hρ).trans hAbs
  change |taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J| ≤ K at hDifference
  have h : rectangularWeightedPrimePairError n J =
      taperedPrimePairError n M n r J -
        (taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J) := by ring
  calc
    _ = |taperedPrimePairError n M n r J -
      (taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J)| := congrArg abs h
    _ ≤ |taperedPrimePairError n M n r J| +
        |taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (taperedPrimePairError n M n r J)
          (-(taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J))
    _ ≤ (K + K + K + K) + K := add_le_add hFinite hDifference
    _ = _ := by dsimp only [K, η]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_abs_rectangularWeightedPrimePairError_le_of_energy
