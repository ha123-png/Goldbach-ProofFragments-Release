import LogCutoffPeakMass
import ActualLagArithmetic

open Filter Finset MeasureTheory
open scoped ComplexConjugate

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

/-- The signed rectangular error differs from the full true odd-prime energy by a
small quantity on every grid selected from the near-root half-packet geometry. -/
theorem eventually_abs_rectangular_sub_fullOddPrimeEnergy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ x ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n / (1 + Real.log n)^8 ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ)^(-(3/25) : ℝ) →
      |rectangularWeightedPrimePairError n J -
        (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2)| ≤ ε * n / (1 + Real.log n)^2 := by
  let η := ε/4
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
  intro D J M w hJ hWin hNear hBack hMean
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
  let U : ℝ := ∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2
  have hFinite : |taperedPrimePairError n M n r J - U| ≤ K + K + K := by
    have hEq := oddPrime_energy_eq_tapered_error n M n r hScale.1 J
    change U = plateauGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n)) +
        (∑ h ∈ evenFejerShifts M, F h).re -
        (∑ h ∈ evenFejerShifts M, plateauLagWeight r h * (F h).re) +
        taperedPrimePairError n M n r J at hEq
    rw [abs_le] at hReal hMain hModelTr ⊢
    constructor <;> linarith only [hEq, hReal.1, hReal.2,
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
  change |rectangularWeightedPrimePairError n J - U| ≤ _
  have h : rectangularWeightedPrimePairError n J - U =
      (taperedPrimePairError n M n r J - U) -
        (taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J) := by ring
  calc
    _ = |(taperedPrimePairError n M n r J - U) -
      (taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J)| := congrArg abs h
    _ ≤ |taperedPrimePairError n M n r J - U| +
        |taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (taperedPrimePairError n M n r J - U)
          (-(taperedPrimePairError n M n r J - rectangularWeightedPrimePairError n J))
    _ ≤ (K + K + K) + K := add_le_add hFinite hDifference
    _ = _ := by dsimp only [K, η]; ring

/-- Keeping the real slice boundary makes the singular series cancel exactly.
The integer floor appears only as the last prefix of the actual counts. -/
theorem dyadicPrimePairError_eq_scaled_full {n : ℕ} (hn : 0 < n) (k : ℕ) (J : Finset ℕ) :
    let X := rectangularDyadicCutoff n k
    let c := rectangularDyadicPoint n k / (n : ℝ)
    rectangularDyadicWeightedPrimePairError n J k =
      (1 - c) * rectangularWeightedPrimePairError n J -
        rawRectangularPairing n X J + c * rawRectangularPairing n n J := by
  let X := rectangularDyadicCutoff n k
  let u := rectangularDyadicPoint n k
  let c := u / (n : ℝ)
  let Z := mediumPairing n J infiniteMangoldtCorrelation
  have hFull : rectangularWeightedPrimePairError n J = rawRectangularPairing n n J - (n : ℝ) * Z := by
    change mediumPairing n J (fun h => (rectangularMangoldtShift n h.natAbs : ℂ) -
      (((n : ℝ) : ℂ) * infiniteMangoldtCorrelation h)) = _
    rw [mediumPairing_sub, mediumPairing_real_mul]
    rfl
  have hDiff : rectangularWeightedPrimePairError n J - rectangularDyadicWeightedPrimePairError n J k =
      rawRectangularPairing n X J - u * Z := by
    change mediumPairing n J (rectangularPrimePairDeviation n) -
      mediumPairing n J (fun h => rectangularDyadicPrimePairDeviation n h k) = _
    rw [← mediumPairing_sub]
    simp_rw [rectangularPrimePairDeviation_sub_dyadic]
    rw [mediumPairing_sub, mediumPairing_real_mul]
    rfl
  have hMul : c * ((n : ℝ) * Z) = u * Z := by
    rw [← mul_assoc, div_mul_cancel₀ u (Nat.cast_ne_zero.mpr hn.ne')]
  change _ = (1 - c) * _ - _ + c * _
  calc
    _ = rectangularWeightedPrimePairError n J - (rawRectangularPairing n X J - u * Z) := by
      linarith only [hDiff]
    _ = _ := by
      rw [hFull]
      simp only [sub_mul, mul_sub, hMul]
      ring

/-- The count prefix and its scalar multiple fit an arbitrary logarithmic budget. -/
theorem eventually_abs_dyadicPrimePairError_sub_scaled_full_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ,
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ)^(-(3/25) : ℝ) →
      let k := logCutoffDyadicDepth n
      let c := rectangularDyadicPoint n k / (n : ℝ)
      |rectangularDyadicWeightedPrimePairError n J k -
        (1 - c) * rectangularWeightedPrimePairError n J| ≤ ε * n / (1 + Real.log n)^2 := by
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hGrow := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (16 / ε)
  filter_upwards [eventually_logCutoffDyadicDepth_bounds, eventually_abs_rawRectangularPairing_le hη,
    eventually_ge_atTop (1 : ℕ), hGrow] with n hCut hRaw hn hLog
  intro J M w hJ hMean k c
  let X := rectangularDyadicCutoff n k
  let u := rectangularDyadicPoint n k
  let x : ℝ := n
  let L : ℝ := 1 + Real.log n
  let K := η * x / L^2
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  obtain ⟨_, _, hScale, hXlo, hXhi, hU, _⟩ := hCut
  have hLo : x^(13/25 : ℝ) ≤ (X : ℝ) := hScale.trans hXlo
  have hU' : u ≤ x / L^6 := hU
  have hX' : (X : ℝ) ≤ u := hXhi
  have hUX : u ≤ x := hU'.trans (div_le_self hx.le (one_le_pow₀ hL1))
  have hX : X ≤ n := Nat.cast_le.mp (hX'.trans hUX)
  have hu1 : 1 ≤ u := ((Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 13/25)).trans hLo).trans hX'
  have hc : 0 ≤ c := div_nonneg (zero_le_one.trans hu1) hx.le
  have hc1 : c ≤ 1 := (div_le_one hx).mpr hUX
  have hcx : c * x = u := div_mul_cancel₀ _ hx.ne'
  have hnLo : x^(13/25 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (13/25 : ℝ) ≤ 1))
  have hSmall : |rawRectangularPairing n X J| ≤ 2 * ((X : ℝ) + 1) * L^2 + K :=
    hRaw J X hJ hMean hX hLo
  have hLarge : |rawRectangularPairing n n J| ≤ 2 * (x + 1) * L^2 + K :=
    hRaw J n hJ hMean le_rfl hnLo
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hUp : 2 * ((X : ℝ) + 1) * L^2 ≤ 4 * u * L^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hX', hu1]) (sq_nonneg _)
  have hDown : c * (2 * (x + 1) * L^2) ≤ 4 * u * L^2 := calc
    _ ≤ c * (4 * x * L^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hx1]) (sq_nonneg _)) hc
    _ = _ := by rw [← hcx]; ring
  have hPow : 8 * u * L^2 ≤ (ε / 2) * x / L^2 := by
    have h₁ : 16 ≤ ε * L^2 := by
      have hb := (div_le_iff₀ hε).mp (show 16/ε ≤ Real.log n from hLog)
      have hLsq : Real.log n ≤ L^2 := by
        dsimp only [L]
        nlinarith only [sq_nonneg (Real.log n), Real.log_natCast_nonneg n]
      linarith only [hb, mul_le_mul_of_nonneg_left hLsq hε.le]
    have H : u * L^6 ≤ x := (le_div_iff₀ (pow_pos hL 6)).mp hU'
    apply (le_div_iff₀ (pow_pos hL 2)).mpr
    have hScale' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ u * L^4 by positivity)
    have hN := mul_le_mul_of_nonneg_left H hε.le
    nlinarith only [hScale', hN]
  rw [dyadicPrimePairError_eq_scaled_full (Nat.zero_lt_of_lt hn)]
  have hEq :
      (1 - c) * rectangularWeightedPrimePairError n J - rawRectangularPairing n X J +
        c * rawRectangularPairing n n J - (1 - c) * rectangularWeightedPrimePairError n J =
      c * rawRectangularPairing n n J - rawRectangularPairing n X J := by ring
  change |(1 - c) * rectangularWeightedPrimePairError n J - rawRectangularPairing n X J +
    c * rawRectangularPairing n n J - (1 - c) * rectangularWeightedPrimePairError n J| ≤ _
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hc]
  have hScaled := mul_le_mul_of_nonneg_left hLarge hc
  rw [mul_add] at hScaled
  have hηc := mul_le_mul_of_nonneg_right hc1 hK
  have hPay : 2 * K + (ε / 2) * x / L^2 = ε * n / (1 + Real.log n)^2 := by
    dsimp only [K, η, x, L]; ring
  linarith only [hSmall, hScaled, hUp, hDown, hPow, hηc, hPay]

/-- A signed upper bound by the original true odd-prime energy on the same grid. -/
theorem eventually_dyadicPrimePairError_le_fullOddPrimeEnergy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ x ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n / (1 + Real.log n)^8 ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ)^(-(3/25) : ℝ) →
      rectangularDyadicWeightedPrimePairError n J (logCutoffDyadicDepth n) ≤
        (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2) + ε * n / (1 + Real.log n)^2 := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  filter_upwards [eventually_abs_rectangular_sub_fullOddPrimeEnergy_le hη,
    eventually_abs_dyadicPrimePairError_sub_scaled_full_le hη, eventually_ge_atTop (1 : ℕ)]
    with n hFull hDyad hn
  intro D J M w hJ hWin hNear hBack hMean
  let k := logCutoffDyadicDepth n
  let u := rectangularDyadicPoint n k
  let c := u / (n : ℝ)
  let E : ℝ := ∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖ ^ 2
  let K := η * n / (1 + Real.log n)^2
  have hc₀ : 0 ≤ c := by dsimp only [c, u, rectangularDyadicPoint]; positivity
  have hc₁ : c ≤ 1 := by
    apply (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn))).mpr
    have h := rectangularDyadicPoint_antitone n (Nat.zero_le k)
    simpa only [u, rectangularDyadicPoint, pow_zero, div_one] using h
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg (by norm_num)
    (fun t _ => mul_nonneg (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).1 (sq_nonneg _))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hA : rectangularWeightedPrimePairError n J - E ≤ K :=
    (abs_le.mp (hFull D J hJ hWin hNear hBack hMean)).2
  have hB : rectangularDyadicWeightedPrimePairError n J k -
      (1 - c) * rectangularWeightedPrimePairError n J ≤ K :=
    (abs_le.mp (hDyad J hJ hMean)).2
  have hScale : (1 - c) * (rectangularWeightedPrimePairError n J - E) ≤ (1 - c) * K :=
    mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hc₁)
  have hRight : (1 - c) * K ≤ K := mul_le_of_le_one_left hK (sub_le_self _ hc₀)
  have hLeft : (1 - c) * E ≤ E := mul_le_of_le_one_left hE (sub_le_self _ hc₀)
  have hPay : 2 * K = ε * n / (1 + Real.log n)^2 := by dsimp only [K, η]; ring
  change _ ≤ E + _
  linarith only [hB, hScale, hRight, hLeft, hPay]


/-- The sharp true odd-prime spectrum with both endpoints enforced. -/
noncomputable def lateOddPrimeLogSeries (n X : ℕ) : ℝ → ℂ :=
  residualPolynomial ((oddPrimeIndices n).filter (X < ·))
    (fun p => (Real.log (p : ℝ) : ℂ))

private theorem fejerCross_eq_cutoff_strips (M X : ℕ) (hM : 0 < M) (J P Q : Finset ℕ)
    (c : ℕ → ℂ) (hP : ∀ l ∈ P, l ≤ X) (hQ : ∀ k ∈ Q, X < k) :
    let B := 64 * (M - 1)
    let w := shiftedFejerPowerSum M J 64
    let P' := P.filter (fun l => X < l + B)
    let Q' := Q.filter (fun k => k ≤ X + B)
    (∫ t in (0 : ℝ)..1, (w t : ℂ) * residualPolynomial Q c t *
      conj (residualPolynomial P c t)).re =
      (∫ t in (0 : ℝ)..1, (w t : ℂ) * residualPolynomial Q' c t *
        conj (residualPolynomial P' c t)).re := by
  intro B w P' Q'
  have hCastB : (B : ℤ) = 64 * ((M : ℤ) - 1) := by
    simp only [B, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (Nat.one_le_of_lt hM)]
  have hKd (k l : ℕ) (hk : k ∈ Q) (hl : l ∈ P)
      (hd : |(k : ℤ) - (l : ℤ)| ≤ 64 * ((M : ℤ) - 1)) :
      k ≤ X + B ∧ X < l + B := by
    rw [← hCastB] at hd
    have hh : (k : ℤ) - (l : ℤ) ≤ (B : ℤ) := (abs_le.mp hd).2
    have hk' := hQ k hk
    have hl' := hP l hl
    omega
  dsimp only [w]
  rw [integral_fejerPow64_cross_residual_eq_filtered, integral_fejerPow64_cross_residual_eq_filtered]
  calc
    _ = ∑ k ∈ Q', ∑ l ∈ P.filter (fun l : ℕ => |(k : ℤ) - (l : ℤ)| ≤ 64 * ((M : ℤ) - 1)),
        (c k * conj (c l) *
          intervalWeightFourierMoment w ((k : ℤ) - (l : ℤ))).re := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k hk hk'
      apply sum_eq_zero
      intro l hl
      obtain ⟨hlP, hd⟩ := mem_filter.mp hl
      exact False.elim (hk' (mem_filter.mpr ⟨hk, (hKd k l hk hlP hd).1⟩))
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      apply sum_congr
      · ext l
        simp only [P', mem_filter]
        constructor
        · rintro ⟨hl, hd⟩
          exact ⟨⟨hl, (hKd k l (mem_filter.mp hk).1 hl hd).2⟩, hd⟩
        · rintro ⟨⟨hl, _⟩, hd⟩
          exact ⟨hl, hd⟩
      · exact fun _ _ => rfl

private theorem complexIntervalIntegral_re_eq {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t).re = ∫ t in (0 : ℝ)..1, (f t).re := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  simpa only [RCLike.re_eq_complex_re] using (integral_re (hf.intervalIntegrable 0 1).1).symm

/-- The cross term at a sharp split only uses frequencies within one kernel
bandwidth of the split. Each such strip is charged its own Parseval energy. -/
theorem fullOddPrimeEnergy_le_late_add_strips {n X M : ℕ} (hX : X ≤ n) (hM : 0 < M)
    (J : Finset ℕ) (hJ : J ⊆ range M) :
    let w := shiftedFejerPowerSum M J 64
    let B := 64 * (M - 1)
    (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖ ^ 2) ≤
      (∫ t in (0 : ℝ)..1, w t * ‖lateOddPrimeLogSeries n X t‖ ^ 2) +
        ((X : ℝ) + 1 + 2 * (B : ℝ)) * (1 + Real.log n)^2 := by
  intro w B
  let P := oddPrimeIndices X
  let Q := (oddPrimeIndices n).filter (X < ·)
  let P' := P.filter (fun l => X < l + B)
  let Q' := Q.filter (fun k => k ≤ X + B)
  let c (p : ℕ) : ℂ := (Real.log (p : ℝ) : ℂ)
  let A (S : Finset ℕ) (t : ℝ) : ℂ := residualPolynomial S c t
  let E (S : Finset ℕ) : ℝ := ∫ t in (0 : ℝ)..1, w t * ‖A S t‖ ^ 2
  let C (S T : Finset ℕ) (t : ℝ) : ℂ := (w t : ℂ) * A S t * conj (A T t)
  let L : ℝ := 1 + Real.log n
  have hA (S : Finset ℕ) : Continuous (A S) := by
    simp only [A, residualPolynomial_eq_sum]
    fun_prop
  have hE (S : Finset ℕ) : Continuous (fun t => w t * ‖A S t‖ ^ 2) :=
    (fejer_weight_continuous M J).mul ((hA S).norm.pow 2)
  have hC (S T : Finset ℕ) : Continuous (C S T) := by
    have hw := fejer_weight_continuous M J
    have hAS := hA S
    have hAT := hA T
    dsimp only [C]
    fun_prop
  have hP (l : ℕ) (hl : l ∈ P) : l ≤ X := (mem_oddPrimeIndices.mp hl).1
  have hQ (k : ℕ) (hk : k ∈ Q) : X < k := (mem_filter.mp hk).2
  have hPset : (oddPrimeIndices n).filter (fun p => ¬ X < p) = P := by
    ext p
    simp only [mem_filter, mem_oddPrimeIndices, not_lt, P]
    constructor
    · rintro ⟨⟨_, hp, hp2⟩, hpX⟩
      exact ⟨hpX, hp, hp2⟩
    · rintro ⟨hpX, hp, hp2⟩
      exact ⟨⟨hpX.trans hX, hp, hp2⟩, hpX⟩
  have hSplit (t : ℝ) : oddPrimeLogSeries n t = A Q t + A P t := by
    change residualPolynomial (oddPrimeIndices n) c t = _
    simp only [A, residualPolynomial_eq_sum]
    rw [← sum_filter_add_sum_filter_not (oddPrimeIndices n) (fun p => X < p), hPset]
  have hPoint (t : ℝ) : w t * ‖oddPrimeLogSeries n t‖ ^ 2 =
      (w t * ‖A Q t‖ ^ 2 + w t * ‖A P t‖ ^ 2) + 2 * (C Q P t).re := by
    rw [hSplit, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    simp only [C, mul_assoc, Complex.re_ofReal_mul]
    ring
  have hExpand : (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖ ^ 2) =
      E Q + E P + 2 * (∫ t in (0 : ℝ)..1, C Q P t).re := by
    simp_rw [hPoint]
    let U (t : ℝ) := w t * ‖A Q t‖ ^ 2 + w t * ‖A P t‖ ^ 2
    let V (t : ℝ) := 2 * (C Q P t).re
    have hU : IntervalIntegrable U volume 0 1 := ((hE Q).add (hE P)).intervalIntegrable ..
    have hV' : Continuous V := by
      have := hC Q P
      unfold V
      fun_prop
    have hV : IntervalIntegrable V volume 0 1 := hV'.intervalIntegrable ..
    have hUeq : (∫ t in (0 : ℝ)..1, U t) = E Q + E P :=
      intervalIntegral.integral_add ((hE Q).intervalIntegrable ..) ((hE P).intervalIntegrable ..)
    have hVeq : (∫ t in (0 : ℝ)..1, V t) = 2 * (∫ t in (0 : ℝ)..1, C Q P t).re := by
      dsimp only [V]
      rw [intervalIntegral.integral_const_mul, ← complexIntervalIntegral_re_eq (hC Q P)]
    calc
      _ = (∫ t in (0 : ℝ)..1, U t) + ∫ t in (0 : ℝ)..1, V t :=
        intervalIntegral.integral_add hU hV
      _ = _ := by rw [hUeq, hVeq]
  have hStrip :
      (∫ t in (0 : ℝ)..1, C Q P t).re = (∫ t in (0 : ℝ)..1, C Q' P' t).re :=
    fejerCross_eq_cutoff_strips M X hM J P Q c hP hQ
  have hCross : 2 * (∫ t in (0 : ℝ)..1, C Q' P' t).re ≤ E Q' + E P' := by
    rw [complexIntervalIntegral_re_eq (hC Q' P'), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hE Q').intervalIntegrable ..) ((hE P').intervalIntegrable ..)]
    have hc : Continuous (fun t => (2 : ℝ) * (C Q' P' t).re) := by
      have := hC Q' P'
      fun_prop
    refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable ..)
      (((hE Q').add (hE P')).intervalIntegrable ..) (fun t _ => ?_)
    have hw := (fejer_weight_between_zero_and_grid hM J t).1
    have hre := Complex.re_le_norm (A Q' t * conj (A P' t))
    rw [norm_mul, Complex.norm_conj] at hre
    have hsq := sq_nonneg (‖A Q' t‖ - ‖A P' t‖)
    simp only [C, mul_assoc, Complex.re_ofReal_mul]
    have hmul := mul_le_mul_of_nonneg_left hre (show 0 ≤ 2 * w t by positivity)
    have hsq' := mul_nonneg hw hsq
    nlinarith only [hmul, hsq']
  have hCoeff (S : Finset ℕ) (hS : ∀ p ∈ S, p ≤ n) :
      E S ≤ (S.card : ℝ) * L^2 := by
    refine (bounded_fejer_integral_le_coeff hM J hJ S c).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    by_cases hp0 : p = 0
    · simp [hp0, c, sq_nonneg]
    have hLog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0))
      (show (p : ℝ) ≤ n from Nat.cast_le.mpr (hS p hp))
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg p)]
    exact pow_le_pow_left₀ (Real.log_natCast_nonneg p) (by dsimp only [L]; linarith) 2
  have hPcard : P.card ≤ X + 1 := calc
    _ ≤ (range (X + 1)).card := card_le_card (filter_subset _ _)
    _ = _ := card_range _
  have hP'card : P'.card ≤ B := by
    have hSub : P' ⊆ Ioc (X - B) X := by
      intro l hl
      obtain ⟨hlP, hh⟩ := mem_filter.mp hl
      have hll := hP l hlP
      have hlpos := (mem_oddPrimeIndices.mp hlP).2.1.pos
      exact mem_Ioc.mpr ⟨by omega, hll⟩
    exact (card_le_card hSub).trans (by rw [Nat.card_Ioc]; omega)
  have hQ'card : Q'.card ≤ B := by
    have hSub : Q' ⊆ Ioc X (X+B) := by
      intro k hk
      obtain ⟨hkQ, hh⟩ := mem_filter.mp hk
      exact mem_Ioc.mpr ⟨hQ k hkQ, hh⟩
    exact (card_le_card hSub).trans (by rw [Nat.card_Ioc]; omega)
  have hPe := (hCoeff P (fun p hp => (hP p hp).trans hX)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPcard) (sq_nonneg L))
  have hP'e := (hCoeff P' (fun p hp => (hP p (mem_filter.mp hp).1).trans hX)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP'card) (sq_nonneg L))
  have hQ'e := (hCoeff Q' (fun p hp =>
      (mem_oddPrimeIndices.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ'card) (sq_nonneg L))
  push_cast at hPe
  change _ ≤ E Q + ((X : ℝ) + 1 + 2 * (B : ℝ)) * L^2
  rw [hExpand, hStrip]
  nlinarith only [hPe, hP'e, hQ'e, hCross]


/-- For the logarithmic cutoff, both the prefix norm and all cross pairs
at the cutoff fit within any positive logarithmic error budget. -/
theorem eventually_fullOddPrimeEnergy_le_late {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ,
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      let X := rectangularDyadicCutoff n (logCutoffDyadicDepth n)
      J ⊆ range M →
      (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖ ^ 2) ≤
        (∫ t in (0 : ℝ)..1, w t * ‖lateOddPrimeLogSeries n X t‖ ^ 2) +
          ε * n / (1 + Real.log n)^2 := by
  have hGrow := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (2 / ε)
  filter_upwards [eventually_logCutoffDyadicDepth_bounds, eventually_ge_atTop (1 : ℕ), hGrow,
    eventually_logScale_le_rpow (ε := 1/40) (a := 1) (by norm_num) (by norm_num),
    eventually_const_rpow_le_log_budget (K := 129) (β := 14/25)
      (by norm_num) (by norm_num) (half_pos hε)] with n hCut hn hLarge hLog hPay J M w X hJ
  let x : ℝ := n
  let L : ℝ := 1 + Real.log n
  let B := 64 * (M - 1)
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  obtain ⟨_, _, _, _, hFloor, hPoint, _⟩ := hCut
  have hUpper : (X : ℝ) ≤ x / L^6 := hFloor.trans hPoint
  have hX : X ≤ n := Nat.cast_le.mp (hUpper.trans (div_le_self hx.le (one_le_pow₀ hL1)))
  have hXpay : (X : ℝ) * L^2 ≤ (ε/2) * x / L^2 := by
    have h₁ : 2 ≤ ε * L^2 := by
      have hb := (div_le_iff₀ hε).mp (show 2/ε ≤ Real.log n from hLarge)
      have hLsq : Real.log n ≤ L^2 := by
        dsimp only [L]
        nlinarith only [sq_nonneg (Real.log n), Real.log_natCast_nonneg n]
      linarith only [hb, mul_le_mul_of_nonneg_left hLsq hε.le]
    have h₂ : (X : ℝ) * L^6 ≤ x := (le_div_iff₀ (pow_pos hL 6)).mp hUpper
    apply (le_div_iff₀ (pow_pos hL 2)).mpr
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (X : ℝ) * L^4 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ hε.le
    nlinarith only [h₃, h₄]
  have hB : (B : ℝ) ≤ 64 * x^(51/100 : ℝ) := by
    simp only [B, M, packetFejerMesh, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have hB' : 1 + 2 * (B : ℝ) ≤ 129 * x^(51/100 : ℝ) := by
    have hpow := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 51/100)
    linarith only [hB, hpow]
  have hLs : L^2 ≤ x^(1/20 : ℝ) := calc
    _ ≤ (x^(1/40 : ℝ))^2 :=
      pow_le_pow_left₀ hL.le (by simpa only [one_mul] using hLog) 2
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hBpay : (1 + 2 * (B : ℝ)) * L^2 ≤ (ε/2) * x / L^2 := calc
    _ ≤ (129 * x^(51/100 : ℝ)) * x^(1/20 : ℝ) :=
      mul_le_mul hB' hLs (sq_nonneg _) (by positivity)
    _ = 129 * x^(14/25 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hx]
      norm_num
    _ ≤ _ := hPay
  have h := fullOddPrimeEnergy_le_late_add_strips hX (packetFejerMesh_pos n) J hJ
  change (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2) ≤
    (∫ t in (0 : ℝ)..1, w t * ‖lateOddPrimeLogSeries n X t‖^2) +
      ((X : ℝ) + 1 + 2 * (B : ℝ)) * L^2 at h
  have hBudget : ((X : ℝ) + 1 + 2 * (B : ℝ)) * L^2 ≤ ε * x / L^2 := calc
    _ = (X : ℝ) * L^2 + (1 + 2 * (B : ℝ)) * L^2 := by ring
    _ ≤ (ε/2) * x / L^2 + (ε/2) * x / L^2 := add_le_add hXpay hBpay
    _ = _ := by ring
  exact h.trans (add_le_add le_rfl hBudget)

/-- The signed dyadic error is controlled by the late true odd-prime
spectrum on precisely the selected grid. The displayed error is uniform in
that grid and in the near-root set from which it is selected. -/
theorem eventually_dyadicPrimePairError_le_lateOddPrimeEnergy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      let k := logCutoffDyadicDepth n
      let X := rectangularDyadicCutoff n k
      J ⊆ range M →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ x ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n / (1 + Real.log n)^8 ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ)^(-(3/25) : ℝ) →
      rectangularDyadicWeightedPrimePairError n J k ≤
        (∫ t in (0 : ℝ)..1, w t * ‖lateOddPrimeLogSeries n X t‖^2) + ε * n / (1 + Real.log n)^2 := by
  have hη := half_pos hε
  filter_upwards [eventually_fullOddPrimeEnergy_le_late hη,
    eventually_dyadicPrimePairError_le_fullOddPrimeEnergy hη] with n hLate hFull
  intro D J M w k X hJ hWin hNear hBack hMean
  let U : ℝ := ∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2
  let V : ℝ := ∫ t in (0 : ℝ)..1, w t * ‖lateOddPrimeLogSeries n X t‖^2
  let K := (ε/2) * n / (1 + Real.log n)^2
  have h : rectangularDyadicWeightedPrimePairError n J k ≤ U + K :=
    hFull D J hJ hWin hNear hBack hMean
  have h' : U ≤ V + K := hLate J hJ
  have hBudget : K + K = ε * n / (1 + Real.log n)^2 := by
    dsimp only [K]
    ring
  change _ ≤ V + _
  calc
    _ ≤ U + K := h
    _ ≤ (V + K) + K := add_le_add h' le_rfl
    _ = _ := by rw [add_assoc, hBudget]

/-- The exact true-prime coefficients of the late interval. -/
noncomputable def lateOddPrimeWindowCoeff (n X m : ℕ) : ℂ :=
  if X < m then oddPrimeWindowCoeff n m else 0

theorem lateOddPrimeLogSeries_eq_windowCoeff (n X : ℕ) (t : ℝ) :
    lateOddPrimeLogSeries n X t =
      ∑ m ∈ range (n + 1), lateOddPrimeWindowCoeff n X m * integerFourierPhase (m : ℤ) t := by
  simp only [lateOddPrimeLogSeries, residualPolynomial_eq_sum, oddPrimeIndices, filter_filter,
    sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
  by_cases hp : m.Prime ∧ m ≠ 2 <;> by_cases hX : X < m <;>
    simp [lateOddPrimeWindowCoeff, oddPrimeWindowCoeff, mem_oddPrimeIndices, hp, hmn, hX,
      integerFourierPhase, mul_assoc]

/-- An explicit short-window bound for the signed true dyadic deviation,
with the same grid, phase signs and integer interval endpoints. -/
theorem eventually_dyadicPrimePairError_le_lateOddPrimeWindowSq {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      let k := logCutoffDyadicDepth n
      let X := rectangularDyadicCutoff n k
      J ⊆ range M →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ x ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n / (1 + Real.log n)^8 ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ)^(-(3/25) : ℝ) →
      rectangularDyadicWeightedPrimePairError n J k ≤ ε * n / (1 + Real.log n)^2 +
        (∑ j ∈ J, ∑ b ∈ slidingWindowStarts n M,
          ‖∑ m ∈ slidingWindowIndices n M b, lateOddPrimeWindowCoeff n X m *
            integerFourierPhase (m : ℤ) ((j : ℝ) / M)‖ ^ 2) / (M : ℝ)^2 := by
  filter_upwards [eventually_dyadicPrimePairError_le_lateOddPrimeEnergy hε] with n hDyad
  intro D J M w k X hJ hWin hNear hBack hMean
  have h := hDyad D J hJ hWin hNear hBack hMean
  have hWindow := fejerPow64_grid_energy_le_window_sq n M (packetFejerMesh_pos n) J
    (lateOddPrimeWindowCoeff n X)
  simp_rw [← lateOddPrimeLogSeries_eq_windowCoeff n X] at hWindow
  let K := ε * n / (1 + Real.log n)^2
  let U : ℝ := ∫ t in (0 : ℝ)..1, w t * ‖lateOddPrimeLogSeries n X t‖^2
  let W := (∑ j ∈ J, ∑ b ∈ slidingWindowStarts n M,
    ‖∑ m ∈ slidingWindowIndices n M b, lateOddPrimeWindowCoeff n X m *
      integerFourierPhase (m : ℤ) ((j : ℝ) / M)‖ ^ 2) / (M : ℝ)^2
  change rectangularDyadicWeightedPrimePairError n J k ≤ U + K at h
  change U ≤ W at hWindow
  change _ ≤ K + W
  calc
    _ ≤ U + K := h
    _ ≤ W + K := add_le_add hWindow le_rfl
    _ = _ := add_comm W K


end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_abs_rectangular_sub_fullOddPrimeEnergy_le
#print axioms Goldbach.PrivateResearch.dyadicPrimePairError_eq_scaled_full
#print axioms Goldbach.PrivateResearch.eventually_dyadicPrimePairError_le_fullOddPrimeEnergy
#print axioms Goldbach.PrivateResearch.fullOddPrimeEnergy_le_late_add_strips
#print axioms Goldbach.PrivateResearch.eventually_dyadicPrimePairError_le_lateOddPrimeEnergy
#print axioms Goldbach.PrivateResearch.eventually_dyadicPrimePairError_le_lateOddPrimeWindowSq
