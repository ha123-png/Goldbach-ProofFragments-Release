import LocalEvenLagError
import LogCutoffInnerNondivisiblePeakMass

open Filter Finset MeasureTheory OAI.Problem337

namespace Goldbach.PrivateResearch

private noncomputable def taperedDyadicLagCoefficient (n k : ℕ) (h : ℤ) : ℂ :=
  ((1 - plateauLagWeight (packetBandRadius n / 2) h : ℝ) : ℂ) *
    (centeredFejerPowerCoeff (packetFejerMesh n) 64 h : ℂ) *
    rectangularDyadicPrimePairDeviation n h k

/-- The true dyadic lag deviations restricted to the inner nondivisible shifts
before applying the local even filter at a selected center. -/
noncomputable def innerNondivisibleDyadicLagRow (n k j : ℕ) : ℂ :=
  ∑ h ∈ innerNondivisibleDyadicPrimePairShifts n, taperedDyadicLagCoefficient n k h *
    integerFourierPhase h ((j : ℝ) / packetFejerMesh n)

noncomputable def localEvenDeletedLagError (n k : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, (1 - localEvenLagMultiplier n j) * (innerNondivisibleDyadicLagRow n k j).re

theorem rectangularDyadicWeightedPrimePairError_innerNondivisible_eq_gridRows
    (n k : ℕ) (J : Finset ℕ) :
    rectangularDyadicWeightedPrimePairError_innerNondivisible n J k =
      ∑ j ∈ J, (innerNondivisibleDyadicLagRow n k j).re := by
  unfold rectangularDyadicWeightedPrimePairError_innerNondivisible
    innerNondivisibleDyadicLagRow taperedDyadicLagCoefficient
  simp only [intervalWeightFourierMoment_shiftedFejerPower_eq_coeff, Complex.re_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro h _
  rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  ring

private theorem abs_add_weighted_sum_le_of_subset_sums (J : Finset ℕ) (c f : ℕ → ℝ)
    (a B : ℝ) :
    (∀ j ∈ J, c j ∈ Set.Icc (0 : ℝ) 1) →
    (∀ I ⊆ J, |a + ∑ j ∈ I, f j| ≤ B) →
    |a + ∑ j ∈ J, c j * f j| ≤ B := by
  classical
  induction J using Finset.induction_on generalizing a with
  | empty =>
      intro _ h
      exact h ∅ (empty_subset _)
  | @insert j J hj ih =>
      intro hc h
      have hcj := hc j (mem_insert_self j J)
      have hJ : J ⊆ insert j J := subset_insert j J
      have hcJ : ∀ i ∈ J, c i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hc i (hJ hi)
      have h₀ := ih a hcJ fun I hI => h I (hI.trans hJ)
      have h₁ := ih (a + f j) hcJ fun I hI => by
        have hjI : j ∉ I := fun hi => hj (hI hi)
        rw [show a + f j + (∑ i ∈ I, f i) = a + ∑ i ∈ insert j I, f i by
          rw [sum_insert hjI]; ring]
        exact h (insert j I) (insert_subset_insert _ hI)
      rw [sum_insert hj]
      let b := ∑ i ∈ J, c i * f i
      change |a + (c j * f j + b)| ≤ B
      calc
        _ = |(1 - c j) * (a + b) + c j * (a + f j + b)| := by congr 1; ring
        _ ≤ |(1 - c j) * (a + b)| + |c j * (a + f j + b)| := abs_add_le _ _
        _ ≤ (1 - c j) * B + c j * B := by
          have hs : 0 ≤ 1 - c j := sub_nonneg.mpr hcj.2
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hcj.1]
          exact add_le_add (mul_le_mul_of_nonneg_left h₀ hs)
            (mul_le_mul_of_nonneg_left h₁ hcj.1)
        _ = B := by ring

private theorem abs_weighted_sum_le_of_subset_sums (J : Finset ℕ) (c f : ℕ → ℝ)
    {B : ℝ} (hc : ∀ j ∈ J, c j ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ I ⊆ J, |∑ j ∈ I, f j| ≤ B) :
    |∑ j ∈ J, c j * f j| ≤ B := by
  simpa only [zero_add] using
    abs_add_weighted_sum_le_of_subset_sums J c f 0 B hc (by simpa only [zero_add])

private theorem shiftedFejerPowerSum_intervalIntegral_mono (M : ℕ) {I J : Finset ℕ}
    (hIJ : I ⊆ J) :
    (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M I 64 t) ≤
      ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_shiftedFejerPowerSum M I 64).intervalIntegrable ..)
    ((continuous_shiftedFejerPowerSum M J 64).intervalIntegrable ..)
  intro t _
  exact sum_le_sum_of_subset_of_nonneg hIJ (fun _ _ _ => pow_nonneg (normalizedFejer_nonneg ..) _)

/-- The deletion budgets hold after arbitrary contractions of the signed grid
rows. Every subset of the selected grid inherits both original budget hypotheses. -/
theorem eventually_abs_weighted_dyadic_gridRows_sub_inner_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (k : ℕ) (c : ℕ → ℝ),
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ)^(-(3/25) : ℝ) →
      (∀ j ∈ J, c j ∈ Set.Icc (0 : ℝ) 1) →
      |(∑ j ∈ J, c j * (dyadicLagRow n k j).re) -
        ∑ j ∈ J, c j * (innerNondivisibleDyadicLagRow n k j).re| ≤
        ε * (n : ℝ) / (1 + Real.log n)^2 := by
  filter_upwards [eventually_abs_dyadic_prime_pair_error_withoutDivisible_le (half_pos hε),
    eventually_abs_dyadic_prime_pair_error_withoutDivisible_sub_inner_le (half_pos hε)]
    with n hSparse hEdge J k c hJ hMean hc
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  apply abs_weighted_sum_le_of_subset_sums J c _ hc
  intro I hI
  rw [sum_sub_distrib, ← rectangularDyadicWeightedPrimePairError_eq_gridRows,
    ← rectangularDyadicWeightedPrimePairError_innerNondivisible_eq_gridRows]
  have hIS := hSparse I k (sparseDyadicShiftModulus n)
    ((shiftedFejerPowerSum_intervalIntegral_mono (packetFejerMesh n) hI).trans hMean)
    (sparseDyadicShiftModulus_ge n)
  have hIE := hEdge I k (hI.trans hJ)
  calc
    _ ≤ _ := abs_sub_le _ (rectangularDyadicWeightedPrimePairError_withoutDivisible n I k
      (sparseDyadicShiftModulus n)) _
    _ ≤ _ := add_le_add hIS hIE
    _ = _ := by ring

private theorem localEvenLagMultiplier_mem_Icc (n j : ℕ) :
    localEvenLagMultiplier n j ∈ Set.Icc (0 : ℝ) 1 := by
  have hHeight : 0 < halfIntegerHeight n := by
    unfold halfIntegerHeight
    positivity
  have hT : 0 < localLagWidth n := Nat.ceil_pos.mpr (mul_pos (by norm_num) hHeight)
  exact ⟨pow_nonneg (normalizedFejer_nonneg ..) _,
    pow_le_one₀ (normalizedFejer_nonneg ..) (normalizedFejer_le_one hT _)⟩

/-- The original near-root peak mass is controlled by the signed lag sum after
both deletions and the local even filter, on the same selected points outside
the half-integer arcs. -/
theorem eventually_localEvenDeletedLagError_controls_peak_mass
    (hOfficial : LateStepOfficialArcEnergy) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D \ halfIntegerArc (halfIntegerHeight n), ∃ z : ℤ,
          |x - ((j : ℝ)/packetFejerMesh n + (z : ℝ))| ≤ 1/(packetFejerMesh n : ℝ)) ∧
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2 * (n : ℝ)^(-(3/25) : ℝ) ∧
        (1/4 : ℝ)^64 * (y * volume.real D) ≤
          512 * (ε * n / (1 + Real.log n)^2 +
            localEvenDeletedLagError n (logCutoffDyadicDepth n) J) := by
  filter_upwards [eventually_localEvenLagError_controls_peak_mass hOfficial (half_pos hε),
    eventually_abs_weighted_dyadic_gridRows_sub_inner_le (half_pos hε)]
    with n hPeak hDelete y D hy hMeas hWindow hPeaks
  obtain ⟨J, hJ, hBack, hMean, hMass⟩ := hPeak y D hy hMeas hWindow hPeaks
  have hWeighted := (abs_le.mp (hDelete J (logCutoffDyadicDepth n)
    (fun j => 1 - localEvenLagMultiplier n j) hJ hMean
    (fun j _ => ⟨sub_nonneg.mpr (localEvenLagMultiplier_mem_Icc n j).2,
      sub_le_self _ (localEvenLagMultiplier_mem_Icc n j).1⟩))).2
  change localEvenLagError n J - localEvenDeletedLagError n (logCutoffDyadicDepth n) J ≤ _ at hWeighted
  refine ⟨J, hJ, hBack, hMean, hMass.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  linarith only [hWeighted, show ε * (n : ℝ) / (1 + Real.log n)^2 =
    2 * ((ε/2) * n / (1 + Real.log n)^2) by ring]


/-- A tapered signed test of an arbitrary complex sequence on a specified lag set. -/
noncomputable def taperedGridLagTest (n : ℕ) (J : Finset ℕ) (S : Finset ℤ)
    (Z : ℤ → ℂ) : ℝ :=
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  ∑ h ∈ S, (1 - plateauLagWeight (packetBandRadius n / 2) h) *
    (intervalWeightFourierMoment w h * Z h).re

/-- The two deletions cost arbitrarily little for every lag sequence with the
crude pointwise bound satisfied by a lag deviation minus its local average. -/
theorem eventually_abs_taperedGridLagTest_sub_inner_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (Z : ℤ → ℂ),
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ)^(-(3/25) : ℝ) →
      (∀ h ∈ mediumEvenPrimeShifts n, ‖Z h‖ ≤ 6 * (n : ℝ) * (1 + Real.log n)^2) →
      |taperedGridLagTest n J (mediumEvenPrimeShifts n) Z -
        taperedGridLagTest n J (innerNondivisibleDyadicPrimePairShifts n) Z| ≤
        ε * (n : ℝ) / (1 + Real.log n)^2 := by
  filter_upwards [eventually_mediumEvenPrimeShifts_card_divisible,
    eventually_packetBand_halfRadius_scale, eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := 1/400) (a := 1) (by norm_num) (by norm_num),
    eventually_const_rpow_le_log_budget (K := 48) (β := 199/200)
      (by norm_num) (by norm_num) (half_pos hε),
    eventually_packet_fejerPow64_outer_shell_le (K := 6) (β := 101/200) (γ := 201/200)
      (by norm_num) (by norm_num) (by norm_num) (half_pos hε)]
    with n hCard hRadius hn hLog hSparse hOuter J Z hJ hMean hZ
  let x : ℝ := n
  let M := packetFejerMesh n
  let d := sparseDyadicShiftModulus n
  let S := mediumEvenPrimeShifts n
  let A := S.filter (fun h => d ∣ h.natAbs)
  let R := S.filter (fun h => ¬ d ∣ h.natAbs)
  let H := fejerPow64OuterShell M (packetFejerOuterDepth n (101/200))
  let B := R ∩ H
  let w := shiftedFejerPowerSum M J 64
  let f (h : ℤ) := (1 - plateauLagWeight (packetBandRadius n / 2) h) *
    (intervalWeightFourierMoment w h * Z h).re
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hL : (1 + Real.log x)^2 ≤ x^(1/200 : ℝ) := calc
    _ ≤ (x^(1/400 : ℝ))^2 := pow_le_pow_left₀
      (add_nonneg zero_le_one (Real.log_natCast_nonneg n))
      (by simpa only [one_mul] using hLog) 2
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hPower (h : ℤ) (hh : h ∈ S) : ‖Z h‖ ≤ 6*x^(201/200 : ℝ) := calc
    _ ≤ 6*x*(1+Real.log x)^2 := hZ h hh
    _ ≤ 6*x*x^(1/200 : ℝ) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = 6*x^(1 : ℝ)*x^(1/200 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hx]
      norm_num
  have hTerm (h : ℤ) : |f h| ≤ ‖intervalWeightFourierMoment w h * Z h‖ := by
    obtain ⟨hLo, hHi⟩ := plateauWeight_between_zero_one hRadius.1 h
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hHi)]
    exact (mul_le_mul (sub_le_self _ hLo) (Complex.abs_re_le_norm _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hw (t : ℝ) : 0 ≤ w t :=
    sum_nonneg (fun _ _ => pow_nonneg (normalizedFejer_nonneg ..) _)
  have hA : |∑ h ∈ A, f h| ≤ (ε/2)*x/(1+Real.log x)^2 := by
    calc
      _ ≤ ∑ h ∈ A, |f h| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ A, (2*x^(-(3/25) : ℝ))*(6*x^(201/200 : ℝ)) := by
        apply sum_le_sum
        intro h hh
        refine (hTerm h).trans ?_
        rw [norm_mul]
        exact mul_le_mul ((norm_intervalWeightFourierMoment_le_mean hw h).trans hMean)
          (hPower h (mem_filter.mp hh).1) (norm_nonneg _) (by positivity)
      _ ≤ (4*x^(11/100 : ℝ))*((2*x^(-(3/25) : ℝ))*(6*x^(201/200 : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hCard d (sparseDyadicShiftModulus_ge n)) (by positivity)
      _ = 48*x^(199/200 : ℝ) := by
        calc
          _ = 48*(x^(11/100 : ℝ)*x^(-(3/25) : ℝ)*x^(201/200 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
      _ ≤ _ := hSparse
  have hB : |∑ h ∈ B, f h| ≤ (ε/2)*x/(1+Real.log x)^2 := calc
    _ ≤ ∑ h ∈ B, |f h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ B, ‖intervalWeightFourierMoment w h * Z h‖ := sum_le_sum (fun h _ => hTerm h)
    _ ≤ _ := hOuter J B Z hJ inter_subset_right (fun h hh => hPower h (mem_filter.mp (mem_inter.mp hh).1).1)
  have hSplitA : (∑ h ∈ A, f h) + (∑ h ∈ R, f h) = ∑ h ∈ S, f h :=
    sum_filter_add_sum_filter_not S (fun h => d ∣ h.natAbs) f
  have hSplitB : (∑ h ∈ R \ H, f h) + (∑ h ∈ B, f h) = ∑ h ∈ R, f h := by
    have he := sum_sdiff (inter_subset_left : B ⊆ R) (f := f)
    rw [show R \ B = R \ H from sdiff_inter_self_left R H] at he
    exact he
  change |(∑ h ∈ S, f h) - (∑ h ∈ R \ H, f h)| ≤ _
  rw [← hSplitA, ← hSplitB]
  calc
    _ = |(∑ h ∈ A, f h) + (∑ h ∈ B, f h)| := by congr 1; ring
    _ ≤ |∑ h ∈ A, f h| + |∑ h ∈ B, f h| := abs_add_le _ _
    _ ≤ (ε/2)*x/(1+Real.log x)^2 + (ε/2)*x/(1+Real.log x)^2 := add_le_add hA hB
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_abs_weighted_dyadic_gridRows_sub_inner_le
#print axioms Goldbach.PrivateResearch.eventually_localEvenDeletedLagError_controls_peak_mass
#print axioms Goldbach.PrivateResearch.eventually_abs_taperedGridLagTest_sub_inner_le
