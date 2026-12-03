import ReducedStepArcBudget

open Filter

namespace Goldbach.PrivateResearch

/-- The radius of the reduced arc satisfies both size conditions of the
per-denominator energy estimate. -/
theorem reducedOfficialRadius_bounds {n d q : ℕ} {H : ℝ}
    (hq : 1 ≤ q) (hqd : q ≤ d) (hH : 6 ≤ H) (hScale : 8 * H * (d : ℝ) ≤ n) :
    let r := (reducedStepArcHeight ((n : ℝ) / (8 * H)) d q : ℝ) / ((q : ℝ) * n)
    0 < r ∧ r ≤ 1 / 24 ∧ 1 ≤ ((n + 1 : ℕ) : ℝ) * r := by
  intro r
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hd := hq.trans hqd
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hHpos : 0 < H := (by norm_num : (0 : ℝ) < 6).trans_le hH
  have hDen : (48 : ℝ) ≤ 8 * H * (d : ℝ) := by
    calc
      _ = 8 * (6 : ℝ) * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hnR : (48 : ℝ) ≤ n := hDen.trans hScale
  have hnPos : 0 < (n : ℝ) := (by norm_num : (0 : ℝ) < 48).trans_le hnR
  have hqnR : (48 : ℝ) ≤ (q : ℝ) * n := by
    exact hnR.trans (le_mul_of_one_le_left hnPos.le hqR)
  obtain ⟨_, hLower, hUpper⟩ := reducedStepArcRadius_bounds
    (Nat.cast_pos.mp hnPos) (Nat.zero_lt_of_lt hd) (Nat.zero_lt_of_lt hq) hHpos
  change 1 / (8 * H * (d : ℝ)) ≤ r at hLower
  change r < 1 / (8 * H * (d : ℝ)) + 1 / ((q : ℝ) * n) at hUpper
  have hInv : 1 / (n : ℝ) ≤ r :=
    (one_div_le_one_div_of_le (by positivity) hScale).trans hLower
  refine ⟨(by positivity : 0 < 1 / (n : ℝ)).trans_le hInv, ?_, ?_⟩
  · exact hUpper.le.trans ((add_le_add (one_div_le_one_div_of_le (by norm_num) hDen)
      (one_div_le_one_div_of_le (by norm_num) hqnR)).trans_eq (by norm_num))
  · rw [Nat.cast_add, Nat.cast_one]
    calc
      1 ≤ ((n : ℝ) + 1) * (1 / (n : ℝ)) := by
        rw [mul_one_div]
        exact (one_le_div hnPos).mpr (le_add_of_nonneg_right zero_le_one)
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by positivity)

/-- The size assumption `8 H d ≤ n` holds eventually, uniformly for
`d ≤ sqrt(n)` and heights bounded by the tenth logarithmic power. -/
theorem eventually_eight_mul_height_mul_step_le {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (H : ℝ),
      (d : ℝ) ≤ Real.sqrt n → H ≤ C * (1 + Real.log n)^10 → 8 * H * (d : ℝ) ≤ n := by
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (8 * C)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow,
    eventually_logScale_le_rpow (ε := 1 / 40) (a := 1) (by norm_num) (by norm_num)]
    with n hn hLarge hLog d H hd hH
  have hnPos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 ≤ 1 + Real.log n := by positivity
  have hPower : (1 + Real.log n)^10 ≤ (n : ℝ)^(1 / 4 : ℝ) := calc
    _ ≤ ((n : ℝ)^(1 / 40 : ℝ))^10 :=
      pow_le_pow_left₀ hL (by simpa only [one_mul] using hLog) 10
    _ = _ := by rw [← Real.rpow_mul_natCast hnPos.le]; norm_num
  calc
    _ ≤ 8 * (C * (1 + Real.log n)^10) * Real.sqrt n := by
      calc
        _ ≤ 8 * (C * (1 + Real.log n)^10) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num)) (Nat.cast_nonneg d)
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (8 * C) * (1 + Real.log n)^10 * Real.sqrt n := by ring
    _ ≤ (n : ℝ)^(1 / 4 : ℝ) * (n : ℝ)^(1 / 4 : ℝ) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (mul_le_mul hLarge hPower (by positivity) (by positivity))
        (Real.sqrt_nonneg _)
    _ = n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
      norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.reducedOfficialRadius_bounds
#print axioms Goldbach.PrivateResearch.eventually_eight_mul_height_mul_step_le
