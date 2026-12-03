import FrozenGeometricTest
import BandDensityScale

open Filter Finset MeasureTheory
open scoped Interval Topology

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length)

/-- Retain the first three fifths of the binary packet when averaging shifts. -/
def frozenDeepDifferenceDepth (n : ℕ) : ℕ := (3 * length n + 4) / 5

/-- The actual geometric mask sees an exponentially small fraction of a
deep dyadic projection of any nonnegative continuous circular energy. -/
theorem integral_deepProjection_on_frozenTrimmedGeometricTest_le (n : ℕ)
    {V : ℝ → ℝ} (hV : Continuous V) (hPeriod : Function.Periodic V 1)
    (hV₀ : ∀ t, 0 ≤ V t) :
    (∫ t in frozenTrimmedGeometricTest n, shiftMean (2 ^ (frozenDeepDifferenceDepth n + 1)) V t) ≤
      Real.exp (-(length n : ℝ) / 200) * ∫ t in (0 : ℝ)..1, V t := by
  let k := length n
  let r := frozenDeepDifferenceDepth n
  have hr : r ≤ k := by dsimp only [r, k, frozenDeepDifferenceDepth]; omega
  have hr₃ : 3 * k ≤ 5 * r := by dsimp only [r, k, frozenDeepDifferenceDepth]; omega
  have hrR : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hr
  have hr₃R : 3 * (k : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast hr₃
  have hExponent : (r : ℝ) * ((1 / 10 : ℝ) ^ 2 / 2) -
      (1 / 10 : ℝ) * ((r : ℝ) - (k : ℝ) / 2) ≤ -(k : ℝ) / 200 := by
    linarith only [hrR, hr₃R]
  have h := integral_shiftMean_on_frozenHalf_le (measurable_frozenTrimmedGeometricTest n)
    (frozenTrimmedGeometricTest_subset_Icc n) hr
    (fun _ ht => frozenTrimmedGeometricTest_half_packet ht)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) hV hPeriod hV₀
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExponent)
    (intervalIntegral.integral_nonneg_of_forall zero_le_one hV₀))

private theorem eventually_deepProjection_log_weight_le (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (1 + Real.log (n : ℝ)) ^ d ≤ (n : ℝ) ^ (1 / 800 : ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1
  have hSlow := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (by norm_num : (0 : ℝ) < 1 / 800)).bound
    (show 0 < 1 / (2 : ℝ) ^ d by positivity)
  filter_upwards [hLog, hNat.eventually hSlow] with n hLarge hSmall
  change 1 ≤ Real.log (n : ℝ) at hLarge
  change ‖Real.log (n : ℝ) ^ (d : ℝ)‖ ≤
    (1 / (2 : ℝ) ^ d) * ‖(n : ℝ) ^ (1 / 800 : ℝ)‖ at hSmall
  have hLog₀ : 0 ≤ Real.log (n : ℝ) := by linarith only [hLarge]
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLog₀ _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hSmall
  calc
    _ ≤ (2 * Real.log (n : ℝ)) ^ d :=
      pow_le_pow_left₀ (by linarith only [hLarge]) (by linarith only [hLarge]) d
    _ = (2 : ℝ) ^ d * Real.log (n : ℝ) ^ d := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ d * ((1 / (2 : ℝ) ^ d) * (n : ℝ) ^ (1 / 800 : ℝ)) :=
      mul_le_mul_of_nonneg_left hSmall (by positivity)
    _ = _ := by field_simp

/-- The projection saving can absorb a small power loss in the whole-circle energy. -/
theorem eventually_deepProjection_on_frozenTrimmedGeometricTest_le_of_power
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ V : ℝ → ℝ, Continuous V → Function.Periodic V 1 →
      (∀ t, 0 ≤ V t) →
      (∫ t in (0 : ℝ)..1, V t) ≤ C * ((n : ℝ) + 1) * (n : ℝ) ^ (1 / 800 : ℝ) →
      (∫ t in frozenTrimmedGeometricTest n,
        shiftMean (2 ^ (frozenDeepDifferenceDepth n + 1)) V t) ≤ ε * (n : ℝ) := by
  let A := Real.exp (1 / 200) * C
  have hA : 0 < A := mul_pos (Real.exp_pos _) hC
  have hDecay := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 800)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    hDecay.eventually_lt_const (show 0 < ε / (2 * A) by positivity)] with n hn hSmall
  intro V hV hPer hV₀ hMass
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hnTwo : (n : ℝ) + 1 ≤ 2 * n := by linarith only [hn₁]
  have hLength : Real.log (n : ℝ) ≤ 2 * (length n : ℝ) + 2 := by
    have h := (packet_length_log_bounds hn).2.trans
      (mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
        linarith only [Real.log_two_lt_d9.le]) (by positivity))
    linarith only [h]
  have hExp : Real.exp (-(length n : ℝ) / 200) ≤
      Real.exp (1 / 200) * (n : ℝ) ^ (-(1 / 400) : ℝ) := by
    rw [Real.rpow_def_of_pos hn₀, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hLength])
  have hSmall' : (n : ℝ) ^ (-(1 / 800) : ℝ) ≤ ε / (2 * A) := hSmall.le
  calc
    _ ≤ Real.exp (-(length n : ℝ) / 200) * ∫ t in (0 : ℝ)..1, V t :=
      integral_deepProjection_on_frozenTrimmedGeometricTest_le n hV hPer hV₀
    _ ≤ Real.exp (1 / 200) * (n : ℝ) ^ (-(1 / 400) : ℝ) *
        (C * ((n : ℝ) + 1) * (n : ℝ) ^ (1 / 800 : ℝ)) :=
      mul_le_mul hExp hMass (intervalIntegral.integral_nonneg_of_forall zero_le_one hV₀) (by positivity)
    _ = A * ((n : ℝ) + 1) * ((n : ℝ) ^ (-(1 / 400) : ℝ) * (n : ℝ) ^ (1 / 800 : ℝ)) := by
      dsimp only [A]
      ring
    _ = A * ((n : ℝ) + 1) * (n : ℝ) ^ (-(1 / 800) : ℝ) := by
      rw [← Real.rpow_add hn₀]
      norm_num
    _ ≤ A * (2 * (n : ℝ)) * (ε / (2 * A)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnTwo hA.le) hSmall' (by positivity) (by positivity)
    _ = _ := by field_simp [hA.ne']

/-- The lags divisible by `2^(frozenDeepDifferenceDepth n + 1)` have a
sublinear projected energy budget on the trimmed geometric mask. Any fixed
power of the logarithm is allowed in the whole-circle energy bound. -/
theorem eventually_deepProjection_on_frozenTrimmedGeometricTest_le
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ V : ℝ → ℝ, Continuous V → Function.Periodic V 1 →
      (∀ t, 0 ≤ V t) →
      (∫ t in (0 : ℝ)..1, V t) ≤ C * ((n : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ d →
      (∫ t in frozenTrimmedGeometricTest n,
        shiftMean (2 ^ (frozenDeepDifferenceDepth n + 1)) V t) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_deepProjection_on_frozenTrimmedGeometricTest_le_of_power hC hε,
    eventually_deepProjection_log_weight_le d] with n hBudget hLog
  intro V hV hPer hV₀ hMass
  exact hBudget V hV hPer hV₀ (hMass.trans (mul_le_mul_of_nonneg_left hLog (by positivity)))

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_deepProjection_on_frozenTrimmedGeometricTest_le
