import FejerOuterShell
import DyadicDivisibleShiftBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Even lags in the original tapered band, with the divisible shifts and
the outermost strips of integer width floor `n^(101/200)` removed. -/
noncomputable def innerNondivisibleDyadicPrimePairShifts (n : ℕ) : Finset ℤ :=
  ((mediumEvenPrimeShifts n).filter (fun h => ¬ sparseDyadicShiftModulus n ∣ h.natAbs)) \
    fejerPow64OuterShell (packetFejerMesh n) (packetFejerOuterDepth n (101/200))

/-- Both boundaries are strict. The integer depth at the upper boundary is
`floor (n^(101/200)) - 1`, using natural subtraction. -/
theorem mem_innerNondivisibleDyadicPrimePairShifts (n : ℕ) (h : ℤ) :
    h ∈ innerNondivisibleDyadicPrimePairShifts n ↔
      Even h ∧ ((packetBandRadius n / 2 : ℕ) : ℤ) < |h| ∧
        |h| < 64 * ((packetFejerMesh n : ℤ) - 1) -
          (packetFejerOuterDepth n (101/200) : ℤ) ∧
        ¬ sparseDyadicShiftModulus n ∣ h.natAbs := by
  rw [innerNondivisibleDyadicPrimePairShifts, Finset.mem_sdiff]
  simp only [mediumEvenPrimeShifts, evenFejerShifts, fejerPow64OuterShell,
    Finset.mem_filter, Finset.mem_Icc, ← abs_le]
  constructor
  · rintro ⟨⟨⟨⟨hBand, hEven⟩, hLow⟩, hDiv⟩, hOut⟩
    exact ⟨hEven, hLow, lt_of_not_ge (fun hEdge => hOut ⟨hBand, hEdge⟩), hDiv⟩
  · rintro ⟨hEven, hLow, hHigh, hDiv⟩
    have hBand := hHigh.le.trans (sub_le_self _ (Int.natCast_nonneg _))
    exact ⟨⟨⟨⟨hBand, hEven⟩, hLow⟩, hDiv⟩, fun hEdge => (not_le_of_gt hHigh) hEdge.2⟩

/-- The true dyadic count minus its length-scaled infinite Mangoldt model,
tested with the original plateau and the same selected-grid Fourier moment. -/
noncomputable def rectangularDyadicWeightedPrimePairError_innerNondivisible
    (n : ℕ) (J : Finset ℕ) (k : ℕ) : ℝ :=
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  ∑ h ∈ innerNondivisibleDyadicPrimePairShifts n,
    (1 - plateauLagWeight (packetBandRadius n / 2) h) *
      (intervalWeightFourierMoment w h * rectangularDyadicPrimePairDeviation n h k).re

/-- On the already nondivisible band, deleting the outer strips fits any
positive logarithmic error budget, uniformly in the dyadic depth. -/
theorem eventually_abs_dyadic_prime_pair_error_withoutDivisible_sub_inner_le
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (k : ℕ),
      J ⊆ range (packetFejerMesh n) →
      |rectangularDyadicWeightedPrimePairError_withoutDivisible n J k (sparseDyadicShiftModulus n) -
        rectangularDyadicWeightedPrimePairError_innerNondivisible n J k| ≤
          ε * (n : ℝ) / (1 + Real.log n)^2 := by
  filter_upwards [eventually_dyadic_prime_pair_deviation_bound, eventually_packetBand_halfRadius_scale,
    eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := 1/40) (a := 1) (by norm_num) (by norm_num),
    eventually_packet_fejerPow64_outer_shell_le (K := 3) (β := 101/200) (γ := 21/20)
      (by norm_num) (by norm_num) (by norm_num) hε] with n hDev hRadius hn hLog hPay J k hJ
  let x : ℝ := n
  let M := packetFejerMesh n
  let H := fejerPow64OuterShell M (packetFejerOuterDepth n (101/200))
  let S := (mediumEvenPrimeShifts n).filter (fun h => ¬ sparseDyadicShiftModulus n ∣ h.natAbs)
  let A := S ∩ H
  let w := shiftedFejerPowerSum M J 64
  let E (h : ℤ) := rectangularDyadicPrimePairDeviation n h k
  let ρ (h : ℤ) := 1 - plateauLagWeight (packetBandRadius n / 2) h
  let f (h : ℤ) := ρ h * (intervalWeightFourierMoment w h * E h).re
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hL : (1 + Real.log x)^2 ≤ x^(1/20:ℝ) := calc
    _ ≤ (x^(1/40:ℝ))^2 := pow_le_pow_left₀
      (add_nonneg zero_le_one (Real.log_natCast_nonneg n)) (by simpa only [one_mul] using hLog) 2
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hE (h : ℤ) (hh : h ∈ A) : ‖E h‖ ≤ 3*x^(21/20:ℝ) := calc
    _ ≤ 3*x*(1+Real.log x)^2 := hDev k h (mem_filter.mp (mem_inter.mp hh).1).1
    _ ≤ 3*x*x^(1/20:ℝ) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = _ := by
      rw [mul_assoc]
      congr 1
      calc
        _ = x^(1:ℝ)*x^(1/20:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hSdiff : S \ A = S \ H := Finset.sdiff_inter_self_left S H
  have hDiff : rectangularDyadicWeightedPrimePairError_withoutDivisible n J k (sparseDyadicShiftModulus n) -
      rectangularDyadicWeightedPrimePairError_innerNondivisible n J k = ∑ h ∈ A, f h := by
    change (∑ h ∈ S, f h) - (∑ h ∈ S \ H, f h) = ∑ h ∈ A, f h
    have hSum := sum_sdiff (inter_subset_left : A ⊆ S) (f := f)
    rw [hSdiff] at hSum
    rw [← hSum, add_sub_cancel_left]
  rw [hDiff]
  calc
    _ ≤ ∑ h ∈ A, |f h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ A, ‖intervalWeightFourierMoment w h * E h‖ := by
      apply sum_le_sum
      intro h _
      obtain ⟨hLo, hHi⟩ := plateauWeight_between_zero_one hRadius.1 h
      have hρ₀ : 0 ≤ ρ h := sub_nonneg.mpr hHi
      have hρ₁ : ρ h ≤ 1 := sub_le_self _ hLo
      dsimp only [f]
      rw [abs_mul, abs_of_nonneg hρ₀]
      exact (mul_le_mul hρ₁ (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    _ ≤ _ := hPay J A E hJ inter_subset_right hE

/-- Peak-mass control with both deletions in the same selected grid and
with the original factor 512. -/
theorem eventually_logCutoff_innerNondivisible_dyadicPrimePairError_controls_peak_mass
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601/20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) ∧
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2 * (n : ℝ)^(-(3/25) : ℝ) ∧
        (1/4 : ℝ)^64 * (y * volume.real D) ≤
          512 * (ε * (n : ℝ) / (1 + Real.log n)^2 +
            rectangularDyadicWeightedPrimePairError_innerNondivisible n J (logCutoffDyadicDepth n)) := by
  filter_upwards [eventually_logCutoff_dyadicPrimePairError_withoutDivisible_controls_peak_mass
    (half_pos hε), eventually_abs_dyadic_prime_pair_error_withoutDivisible_sub_inner_le (half_pos hε)]
    with n hPeak hEdge y D hy hD hWindow hPeaks
  obtain ⟨J, hJ, hBack, hMean, hMass⟩ := hPeak y D hy hD hWindow hPeaks
  refine ⟨J, hJ, hBack, hMean, hMass.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  have hRemoval := (abs_le.mp (hEdge J (logCutoffDyadicDepth n) hJ)).2
  linarith only [hRemoval, show ε*(n:ℝ)/(1+Real.log n)^2 =
    2*((ε/2)*(n:ℝ)/(1+Real.log n)^2) by ring]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.mem_innerNondivisibleDyadicPrimePairShifts
#print axioms Goldbach.PrivateResearch.eventually_abs_dyadic_prime_pair_error_withoutDivisible_sub_inner_le
#print axioms Goldbach.PrivateResearch.eventually_logCutoff_innerNondivisible_dyadicPrimePairError_controls_peak_mass
