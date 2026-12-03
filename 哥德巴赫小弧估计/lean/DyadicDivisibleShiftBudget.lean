import LogCutoffPeakMass
import Mathlib.Data.Nat.Log

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The first power of two strictly above the floor of the sparse-shift scale. -/
noncomputable def sparseDyadicShiftModulus (n : ℕ) : ℕ :=
  2 ^ (Nat.log 2 ⌊(n : ℝ) ^ (41 / 100 : ℝ)⌋₊ + 1)

theorem sparseDyadicShiftModulus_ge (n : ℕ) :
    (n : ℝ) ^ (41 / 100 : ℝ) ≤ (sparseDyadicShiftModulus n : ℝ) := by
  let x := (n : ℝ) ^ (41 / 100 : ℝ)
  have h : ⌊x⌋₊ < sparseDyadicShiftModulus n :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast Nat.succ_le_of_lt h)

theorem sparseDyadicShiftModulus_le {n : ℕ} (hn : 1 ≤ n) :
    (sparseDyadicShiftModulus n : ℝ) ≤ 2 * (n : ℝ) ^ (41 / 100 : ℝ) := by
  let x := (n : ℝ) ^ (41 / 100 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hFloor : ⌊x⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.le_floor hx)
  have hPow : (2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hFloor
  change (↑(2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ) ≤ 2 * x
  rw [pow_succ, Nat.cast_mul, mul_comm, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hPow).trans (Nat.floor_le (zero_le_one.trans hx)))
    (by norm_num)

private theorem card_divisible_shifts_le (S : Finset ℤ) (U d : ℕ) (hd : 0 < d)
    (hS : ∀ h ∈ S, h.natAbs ≤ U) :
    (S.filter (fun h => d ∣ h.natAbs)).card ≤ 2 * (U / d + 1) := by
  let I := range (U / d + 1)
  let f (j : ℕ) : ℤ := (d : ℤ) * (j : ℤ)
  let g (j : ℕ) : ℤ := -f j
  have hSub : (S.filter (fun h => d ∣ h.natAbs)) ⊆ I.image f ∪ I.image g := by
    intro h hh
    obtain ⟨hmem, j, hj⟩ := mem_filter.mp hh
    have hjI : j ∈ I := by
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      exact (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm j d, ← hj] using hS h hmem)
    have hAbs : (h.natAbs : ℤ) = f j := by
      simpa only [f, Nat.cast_mul] using congrArg (fun r : ℕ => (r : ℤ)) hj
    by_cases hSign : 0 ≤ h
    · exact mem_union_left _ (mem_image.mpr ⟨j, hjI, hAbs.symm.trans (Int.eq_natAbs_of_nonneg hSign).symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j, hjI, by
        change -f j = h
        rw [← hAbs, ← Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hSign)]⟩)
  calc
    _ ≤ (I.image f ∪ I.image g).card := card_le_card hSub
    _ ≤ (I.image f).card + (I.image g).card := card_union_le _ _
    _ ≤ I.card + I.card := Nat.add_le_add (card_image_le) (card_image_le)
    _ = _ := by simp only [I, card_range]; omega

/-- At this scale the retained Fourier band contains `O(n^(11/100))` multiples. -/
theorem eventually_mediumEvenPrimeShifts_card_divisible :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n : ℝ) ^ (41 / 100 : ℝ) ≤ (d : ℝ) →
      ((mediumEvenPrimeShifts n).filter (fun h => d ∣ h.natAbs)).card ≤
        4 * (n : ℝ) ^ (11 / 100 : ℝ) := by
  filter_upwards [eventually_mediumEvenPrimeShifts_range, eventually_ge_atTop (1 : ℕ)]
    with n hRange hn d hd
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn₁
  have hdR : 0 < (d : ℝ) := (Real.rpow_pos_of_pos hn₀ _).trans_le hd
  let U : ℕ := ⌊(n : ℝ) ^ (13 / 25 : ℝ)⌋₊
  have hCount := card_divisible_shifts_le (mediumEvenPrimeShifts n) U d
    (Nat.cast_pos.mp hdR) (fun h hh => Nat.le_floor ((hRange h hh).2.2))
  have hMul : ((U / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) ^ (11 / 100 : ℝ) * (d : ℝ) := calc
    _ ≤ (U : ℝ) := by exact_mod_cast Nat.div_mul_le_self U d
    _ ≤ (n : ℝ) ^ (13 / 25 : ℝ) := Nat.floor_le (by positivity)
    _ = (n : ℝ) ^ (11 / 100 : ℝ) * (n : ℝ) ^ (41 / 100 : ℝ) := by
      rw [← Real.rpow_add hn₀]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have hDiv := le_of_mul_le_mul_right hMul hdR
  have hPow : (1 : ℝ) ≤ (n : ℝ) ^ (11 / 100 : ℝ) := Real.one_le_rpow hn₁ (by norm_num)
  have hCountR : (((mediumEvenPrimeShifts n).filter (fun h => d ∣ h.natAbs)).card : ℝ) ≤
      2 * (((U / d : ℕ) : ℝ) + 1) := by exact_mod_cast hCount
  linarith only [hCountR, hDiv, hPow]

theorem eventually_dyadic_prime_pair_deviation_bound :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (h : ℤ), h ∈ mediumEvenPrimeShifts n →
      ‖rectangularDyadicPrimePairDeviation n h k‖ ≤ 3 * (n : ℝ) * (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mediumPrimeShifts_count_and_model_le]
    with n hn hBound k h hh
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn₁
  obtain ⟨hAbs, hModel⟩ := hBound h hh
  let P := rectangularDyadicPoint n k
  let A := ∑ j ∈ range k, rectangularDyadicSliceShift n h.natAbs j
  have hP₀ : 0 ≤ P := by unfold P rectangularDyadicPoint; positivity
  have hPn : P ≤ n := by
    simpa [P, rectangularDyadicPoint] using rectangularDyadicPoint_antitone n (Nat.zero_le k)
  have hA₀ : 0 ≤ A := by
    unfold A rectangularDyadicSliceShift rectangularMangoldtIntervalShift
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg))
  have hAn : A ≤ rectangularMangoldtShift n h.natAbs := by
    rw [rectangularMangoldtShift_eq_dyadic_prefix_add_slices n h.natAbs k]
    exact le_add_of_nonneg_left (rectangularMangoldtShift_nonneg _ _)
  have hLog₀ : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith only [hn₁])
  have hLog : Real.log (2 * (n : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn₀.ne']
    have hLogTwo : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num)
    linarith only [hLogTwo]
  have hA : A ≤ (n : ℝ) * (1 + Real.log n) ^ 2 :=
    hAn.trans ((rectangularMangoldtShift_prefix_le (le_refl n) hAbs).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog₀ hLog 2) hn₀.le))
  have hSplit : rectangularDyadicPrimePairDeviation n h k =
      (A : ℂ) - ((((n : ℝ) - P) : ℝ) : ℂ) * infiniteMangoldtCorrelation h := by
    unfold rectangularDyadicPrimePairDeviation rectangularDyadicSlicePrimePairDeviation
    rw [sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      sum_rectangularDyadicSlice_starts]
  rw [hSplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hA₀,
    Real.norm_of_nonneg (sub_nonneg.mpr hPn)]
  calc
    _ ≤ (n : ℝ) * (1 + Real.log n) ^ 2 + (n : ℝ) * (2 * (1 + Real.log n) ^ 2) :=
      add_le_add hA (mul_le_mul (sub_le_self _ hP₀) hModel (norm_nonneg _) hn₀.le)
    _ = _ := by ring

/-- The weighted sum with all shifts divisible by a prescribed modulus omitted. -/
noncomputable def rectangularDyadicWeightedPrimePairError_withoutDivisible
    (n : ℕ) (J : Finset ℕ) (k d : ℕ) : ℝ :=
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  ∑ h ∈ (mediumEvenPrimeShifts n).filter (fun h => ¬ d ∣ h.natAbs),
    (1 - plateauLagWeight (packetBandRadius n / 2) h) *
      (intervalWeightFourierMoment w h * rectangularDyadicPrimePairDeviation n h k).re

/-- Deleting the divisible shifts costs arbitrarily little on the true dyadic sum. -/
theorem eventually_abs_dyadic_prime_pair_error_withoutDivisible_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (k d : ℕ),
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      (n : ℝ) ^ (41 / 100 : ℝ) ≤ (d : ℝ) →
      |rectangularDyadicWeightedPrimePairError n J k -
        rectangularDyadicWeightedPrimePairError_withoutDivisible n J k d| ≤
          ε * n / (1 + Real.log n) ^ 2 := by
  let a := min (1 : ℝ) (ε / 24)
  have ha : 0 < a := lt_min zero_lt_one (div_pos hε (by norm_num))
  have ha₁ : a ≤ 1 := min_le_left _ _
  have ha₄ : a ^ 4 ≤ ε / 24 := calc
    _ = a ^ 3 * a := by rw [pow_succ]
    _ ≤ (1 : ℝ) ^ 3 * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha₁ 3) ha.le
    _ ≤ _ := by simpa only [one_pow, one_mul, a] using min_le_right (1 : ℝ) (ε / 24)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mediumEvenPrimeShifts_card_divisible,
    eventually_dyadic_prime_pair_deviation_bound, eventually_packetBand_halfRadius_scale,
    eventually_logScale_le_rpow (ε := 1 / 400) (a := a) (by norm_num) ha]
    with n hn hCard hError hRadius hLog J k d hMean hd
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 < L := by dsimp only [L]; linarith only [Real.log_natCast_nonneg n]
  have hL₄ : L ^ 4 ≤ (ε / 24) * (n : ℝ) ^ (1 / 100 : ℝ) := calc
    _ ≤ (a * (n : ℝ) ^ (1 / 400 : ℝ)) ^ 4 := pow_le_pow_left₀ hL.le hLog 4
    _ = a ^ 4 * (n : ℝ) ^ (1 / 100 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn₀.le]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ha₄ (by positivity)
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  let S := mediumEvenPrimeShifts n
  let Sd := S.filter (fun h => d ∣ h.natAbs)
  let ρ (h : ℤ) := 1 - plateauLagWeight (packetBandRadius n / 2) h
  let E (h : ℤ) := intervalWeightFourierMoment w h * rectangularDyadicPrimePairDeviation n h k
  let f (h : ℤ) := ρ h * (E h).re
  have hw (t : ℝ) : 0 ≤ w t :=
    sum_nonneg (fun _ _ => pow_nonneg (normalizedFejer_nonneg _ _) _)
  have hEach (h : ℤ) (hh : h ∈ Sd) :
      |f h| ≤ (2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * (3 * (n : ℝ) * L ^ 2) := by
    obtain ⟨hlo, hhi⟩ := plateauWeight_between_zero_one hRadius.1 h
    have hρ₀ : 0 ≤ ρ h := sub_nonneg.mpr hhi
    have hρ₁ : ρ h ≤ 1 := sub_le_self _ hlo
    change |ρ h * (E h).re| ≤ _
    rw [abs_mul, abs_of_nonneg hρ₀]
    calc
      _ ≤ 1 * ‖E h‖ := mul_le_mul hρ₁ (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
      _ = ‖E h‖ := one_mul _
      _ ≤ _ := by
        unfold E
        rw [norm_mul]
        exact mul_le_mul ((norm_intervalWeightFourierMoment_le_mean hw h).trans hMean)
          (hError k h (mem_filter.mp hh).1) (norm_nonneg _) (by positivity)
  have hSplit : rectangularDyadicWeightedPrimePairError n J k -
      rectangularDyadicWeightedPrimePairError_withoutDivisible n J k d = ∑ h ∈ Sd, f h := by
    change (∑ h ∈ S, f h) - (∑ h ∈ S.filter (fun h => ¬ d ∣ h.natAbs), f h) = _
    rw [← sum_filter_add_sum_filter_not S (fun h => d ∣ h.natAbs) f, add_sub_cancel_right]
  rw [hSplit]
  change _ ≤ ε * n / L ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ (∑ h ∈ Sd, |f h|) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _)
    _ ≤ (∑ _h ∈ Sd, (2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * (3 * (n : ℝ) * L ^ 2)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (sum_le_sum hEach) (sq_nonneg _)
    _ ≤ (4 * (n : ℝ) ^ (11 / 100 : ℝ)) *
        ((2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * (3 * (n : ℝ) * L ^ 2)) * L ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCard d hd) (by positivity))
        (sq_nonneg _)
    _ = (24 * (n : ℝ) * (n : ℝ) ^ (-(1 / 100) : ℝ)) * L ^ 4 := by
      rw [show (n : ℝ) ^ (-(1 / 100) : ℝ) =
        (n : ℝ) ^ (11 / 100 : ℝ) * (n : ℝ) ^ (-(3 / 25) : ℝ) by
        rw [← Real.rpow_add hn₀]; norm_num]
      ring
    _ ≤ (24 * (n : ℝ) * (n : ℝ) ^ (-(1 / 100) : ℝ)) *
        ((ε / 24) * (n : ℝ) ^ (1 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hL₄ (by positivity)
    _ = ε * n := by
      rw [show (24 * (n : ℝ) * (n : ℝ) ^ (-(1 / 100) : ℝ)) *
          ((ε / 24) * (n : ℝ) ^ (1 / 100 : ℝ)) =
          (ε * n) * ((n : ℝ) ^ (-(1 / 100) : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) by ring,
        ← Real.rpow_add hn₀, neg_add_cancel, Real.rpow_zero, mul_one]

/-- The log-depth peak criterion, with the large power-of-two multiples removed. -/
theorem eventually_logCutoff_dyadicPrimePairError_withoutDivisible_controls_peak_mass
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) ∧
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2 * (n : ℝ) ^ (-(3 / 25) : ℝ) ∧
        (1 / 4 : ℝ) ^ 64 * (y * volume.real D) ≤
          512 * (ε * n / (1 + Real.log n) ^ 2 +
            rectangularDyadicWeightedPrimePairError_withoutDivisible n J (logCutoffDyadicDepth n)
              (sparseDyadicShiftModulus n)) := by
  filter_upwards [eventually_logCutoff_dyadicPrimePairError_controls_peak_mass (half_pos hε),
    eventually_abs_dyadic_prime_pair_error_withoutDivisible_le (half_pos hε)]
    with n hPeak hRemoval y D hy hD hWindow hPeaks
  obtain ⟨J, hJ, hBack, hMean, hMass⟩ := hPeak y D hy hD hWindow hPeaks
  refine ⟨J, hJ, hBack, hMean, hMass.trans ?_⟩
  have hRemoved := (abs_le.mp (hRemoval J (logCutoffDyadicDepth n) (sparseDyadicShiftModulus n)
    hMean (sparseDyadicShiftModulus_ge n))).2
  rw [show ε * (n : ℝ) / (1 + Real.log n) ^ 2 =
    2 * ((ε / 2) * n / (1 + Real.log n) ^ 2) by ring]
  linarith only [hRemoved]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_mediumEvenPrimeShifts_card_divisible
#print axioms Goldbach.PrivateResearch.eventually_dyadic_prime_pair_deviation_bound
#print axioms Goldbach.PrivateResearch.eventually_abs_dyadic_prime_pair_error_withoutDivisible_le
#print axioms Goldbach.PrivateResearch.eventually_logCutoff_dyadicPrimePairError_withoutDivisible_controls_peak_mass
