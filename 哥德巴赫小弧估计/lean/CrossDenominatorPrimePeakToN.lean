import CrossDenominatorPrimePeak

open Filter

namespace Goldbach.PrivateResearch

/-- For denominators above the square root, the length of the geometric sum
and the divisor bound suffice at every displacement.

See the large-denominator case in
`../notes/晚二进步长与带权误差审计.md`. -/
theorem eventually_largeDenominator_rationalModel_le_to_n :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) (β : ℝ),
      Real.sqrt n < (q : ℝ) → q ≤ n →
      ‖nearRootRationalModel n q β‖ ≤ (n : ℝ)^(53 / 100 : ℝ) := by
  obtain ⟨C, _, hDivisor⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 100) (by norm_num)
  have hGrowth := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max C 2)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrowth] with n hn hGrow q β hq hqn
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hSqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn₀
  have hq₀ : 0 < q := Nat.cast_pos.mp (hSqrt.trans hq)
  have hC : C ≤ (n : ℝ)^(1 / 100 : ℝ) := (le_max_left C 2).trans hGrow
  have hTwo : 2 ≤ (n : ℝ)^(1 / 100 : ℝ) := (le_max_right C 2).trans hGrow
  have hTau : (q.divisors.card : ℝ) ≤ (n : ℝ)^(2 / 100 : ℝ) := calc
    _ ≤ C * (q : ℝ)^(1 / 100 : ℝ) := hDivisor q hq₀.ne'
    _ ≤ (n : ℝ)^(1 / 100 : ℝ) * (n : ℝ)^(1 / 100 : ℝ) :=
      mul_le_mul hC (Real.rpow_le_rpow (Nat.cast_nonneg q) (Nat.cast_le.mpr hqn) (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hLength : ((n : ℝ) + 1) / (q : ℝ) ≤ 2 * Real.sqrt n := calc
    _ ≤ ((n : ℝ) + 1) / Real.sqrt n := div_le_div_of_nonneg_left (by positivity) hSqrt hq.le
    _ ≤ 2 * (n : ℝ) / Real.sqrt n := div_le_div_of_nonneg_right (by linarith) hSqrt.le
    _ = _ := by
      apply (div_eq_iff hSqrt.ne').mpr
      nlinarith only [Real.sq_sqrt hn₀.le]
  calc
    _ ≤ ((n : ℝ) + 1) / q * (q.divisors.card : ℝ) := norm_nearRootRationalModel_le n hq₀ β
    _ ≤ (2 * Real.sqrt n) * (n : ℝ)^(2 / 100 : ℝ) :=
      mul_le_mul hLength hTau (Nat.cast_nonneg _) (by positivity)
    _ ≤ ((n : ℝ)^(1 / 100 : ℝ) * Real.sqrt n) * (n : ℝ)^(2 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTwo hSqrt.le) (by positivity)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num

/-- A near-root witness controls the model at any comparison denominator up to `n`. -/
theorem eventually_nearRoot_all_reduced_models_small_to_n :
    ∀ᶠ n : ℕ in atTop, ∀ (a s : ℕ) (t : ℝ),
      0 < s → Real.sqrt n / (1 + Real.log n)^8 ≤ (s : ℝ) → (s : ℝ) ≤ Real.sqrt n →
      a.Coprime s → |t - (a : ℝ) / s| ≤ 1 / ((s : ℝ) * Real.sqrt n) →
      ∀ (r : ℕ) (b : ℤ), 0 < r → r ≤ n →
        ‖nearRootRationalModel n r (t - (b : ℝ) / r)‖ ≤ (n : ℝ)^(53 / 100 : ℝ) := by
  filter_upwards [eventually_nearRoot_all_reduced_models_small,
    eventually_largeDenominator_rationalModel_le_to_n] with n hSmall hLarge
  intro a s t hs hLo hHi ha hArc r b hr hrn
  by_cases hRoot : (r : ℝ) ≤ Real.sqrt n
  · exact hSmall a s t hs hLo hHi ha hArc r b hr hRoot
  · exact hLarge r _ (lt_of_not_ge hRoot) hrn

/-- Subtracting the rational model at any comparison denominator up to `n`
preserves the same true-prime peak threshold. -/
theorem eventually_cross_denominator_prime_peak_to_n :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ), (n : ℝ)^(1 + 2601 / 20000 : ℝ) ≤ y →
      HasNearRootResidualPeaks n y D → ∀ t ∈ D, ∀ (r : ℕ) (b : ℤ),
      0 < r → r ≤ n → y / 1024 < ‖fullPrimeLogSeries n t - nearRootRationalModel n r (t - (b : ℝ) / r)‖^2 := by
  filter_upwards [eventually_nearRoot_all_reduced_models_small_to_n, eventually_nearRoot_oddPrime_peak,
    eventually_nearRoot_error_slack, eventually_ge_atTop (2 : ℕ)] with n hModels hOdd hSlack hn
  intro y D hy hPeaks t ht r b hr hrn
  obtain ⟨a, s, hs, hLo, hHi, ha, hArc, hPeak⟩ := hPeaks t ht
  let Z := nearRootRationalModel n r (t - (b : ℝ) / r)
  have hZ : ‖Z‖ ≤ (n : ℝ)^(53 / 100 : ℝ) := hModels a s t hs hLo hHi ha hArc r b hr hrn
  have hy₀ := (Real.rpow_nonneg (Nat.cast_nonneg n) (1 + 2601 / 20000 : ℝ)).trans hy
  have hOddPeak : Real.sqrt y / 16 < ‖oddPrimeLogSeries n t‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [div_pow, Real.sq_sqrt hy₀, show (16 : ℝ)^2 = 256 by norm_num]
    exact hOdd y hy s hLo hHi t _ hPeak
  have hLog : ‖oddPrimeLogSeries n t - fullPrimeLogSeries n t‖ ≤ 1 := by
    rw [norm_sub_rev, norm_fullPrimeLogSeries_sub_oddPrimeLogSeries hn t]
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num)
  have hOne : (1 : ℝ) ≤ (n : ℝ)^(14 / 25 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have hPenalty : ‖oddPrimeLogSeries n t - fullPrimeLogSeries n t‖ + ‖Z‖ ≤ Real.sqrt y / 32 := by
    linarith only [hLog, hOne, hZ, hSlack y hy, Real.rpow_nonneg (Nat.cast_nonneg n) (281 / 500 : ℝ)]
  have hTri : ‖oddPrimeLogSeries n t‖ ≤
      ‖oddPrimeLogSeries n t - fullPrimeLogSeries n t‖ + ‖Z‖ + ‖fullPrimeLogSeries n t - Z‖ := calc
    _ = ‖(oddPrimeLogSeries n t - fullPrimeLogSeries n t) + Z + (fullPrimeLogSeries n t - Z)‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  have hLower : Real.sqrt y / 32 < ‖fullPrimeLogSeries n t - Z‖ := by
    linarith only [hOddPeak, hPenalty, hTri]
  have hSquared := (sq_lt_sq₀ (by positivity : 0 ≤ Real.sqrt y / 32) (norm_nonneg _)).mpr hLower
  rw [div_pow, Real.sq_sqrt hy₀, show (32 : ℝ)^2 = 1024 by norm_num] at hSquared
  exact hSquared

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_largeDenominator_rationalModel_le_to_n
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_all_reduced_models_small_to_n
#print axioms Goldbach.PrivateResearch.eventually_cross_denominator_prime_peak_to_n
