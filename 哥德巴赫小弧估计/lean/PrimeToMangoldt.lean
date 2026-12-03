module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Finset
open scoped BigOperators

namespace Goldbach.PrivateResearch

noncomputable def fullPrimeLog (k : ℕ) : ℝ :=
  if k.Prime then Real.log (k : ℝ) else 0

noncomputable def primeSeriesPhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def fullPrimeLogSeries (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (fullPrimeLog k : ℂ) * primeSeriesPhase ((k : ℝ) * t)

noncomputable def fullMangoldtSeries (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
    primeSeriesPhase ((k : ℝ) * t)

theorem fullMangoldtSeries_eq_sum (n : ℕ) (t : ℝ) :
    fullMangoldtSeries n t =
      ∑ k ∈ range (n + 1), ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  rfl

theorem fullPrimeLogSeries_eq_sum (n : ℕ) (t : ℝ) :
    fullPrimeLogSeries n t =
      ∑ k ∈ range (n + 1), Complex.ofReal (if k.Prime then Real.log (k : ℝ) else 0) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  rfl

private theorem fullPrimeLog_le_mangoldt (k : ℕ) :
    fullPrimeLog k ≤ ArithmeticFunction.vonMangoldt k := by
  by_cases h : k.Prime
  · simp [fullPrimeLog, h, ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp [fullPrimeLog, h]

private theorem fullPrimePowerMass (n : ℕ) :
    (∑ k ∈ range (n + 1), (ArithmeticFunction.vonMangoldt k - fullPrimeLog k)) =
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
  have hRange : Icc 0 n = range (n + 1) := by
    ext k
    simp
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
    hRange, sum_filter, ← sum_sub_distrib] <;> rfl

/-- With the sharp endpoint included, proper prime powers cost at most
`2 * sqrt n * log n` uniformly in the additive phase. -/
theorem norm_fullMangoldtSeries_sub_primeLogSeries_le (n : ℕ) (t : ℝ) :
    ‖fullMangoldtSeries n t - fullPrimeLogSeries n t‖ ≤
      2 * Real.sqrt (n : ℝ) * Real.log n := by
  have hPhase (x : ℝ) : ‖primeSeriesPhase x‖ = 1 := by
    simp [primeSeriesPhase, Complex.norm_exp, Complex.mul_re]
  unfold fullMangoldtSeries fullPrimeLogSeries
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range (n + 1),
        ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * primeSeriesPhase ((k : ℝ) * t) -
          (fullPrimeLog k : ℂ) * primeSeriesPhase ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ = Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
      rw [← fullPrimePowerMass]
      apply sum_congr rfl
      intro k _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, hPhase, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (fullPrimeLog_le_mangoldt k))]
    _ ≤ _ := by
      cases n with
      | zero => simp
      | succ m =>
        exact Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ m.succ by omega))

/-- The logarithm in the prime-power error fits below the three-quarter power. -/
private theorem eventually_primePowerError_le_rpow :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.sqrt (n : ℝ) * Real.log n ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hNat.eventually hLog, eventually_ge_atTop (1 : ℕ)] with n hLog hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hLog' : 2 * Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.norm_of_nonneg (Real.log_nonneg hnR),
      Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] at hLog
    linarith only [hLog]
  calc
    _ = 2 * Real.log n * Real.sqrt (n : ℝ) := by ring
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hLog' (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]
      norm_num

/-- Any pointwise sharp prime bound with spare exponent transfers to the
scaled squared Mangoldt bound, uniformly in the phase. -/
theorem eventually_mangoldt_scaled_square_of_prime {η ε C : ℝ}
    (hη : 0 ≤ η) (hGap : 2 * η < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      ‖fullPrimeLogSeries n t‖ ≤ C * (n : ℝ) ^ (3 / 4 + η) →
      256 * ‖fullMangoldtSeries n t‖ ^ 2 ≤ (n : ℝ) ^ (3 / 2 + ε) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hAbsorb := ((tendsto_rpow_atTop (sub_pos.mpr hGap)).comp hNat).eventually_ge_atTop
    (256 * (C + 1) ^ 2)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_primePowerError_le_rpow, hAbsorb]
    with n hn hErr hAbsorb
  intro t hPrime
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  let A := (n : ℝ) ^ (3 / 4 + η)
  have hA : (n : ℝ) ^ (3 / 4 : ℝ) ≤ A :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hη])
  have hTriangle :
      ‖fullMangoldtSeries n t‖ ≤ ‖fullMangoldtSeries n t - fullPrimeLogSeries n t‖ +
        ‖fullPrimeLogSeries n t‖ := by
    simpa only [sub_add_cancel] using
      (norm_add_le (fullMangoldtSeries n t - fullPrimeLogSeries n t) (fullPrimeLogSeries n t))
  have hM : ‖fullMangoldtSeries n t‖ ≤ (C + 1) * A := by
    have hΔ := (norm_fullMangoldtSeries_sub_primeLogSeries_le n t).trans (hErr.trans hA)
    change ‖fullPrimeLogSeries n t‖ ≤ C * A at hPrime
    nlinarith only [hTriangle, hΔ, hPrime]
  have hSq : A ^ 2 = (n : ℝ) ^ (3 / 2 + 2 * η) := by
    unfold A
    rw [← Real.rpow_mul_natCast hn₀.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ 256 * ((C + 1) * A) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2) (by norm_num)
    _ = (256 * (C + 1) ^ 2) * (n : ℝ) ^ (3 / 2 + 2 * η) := by rw [mul_pow, hSq]; ring
    _ ≤ (n : ℝ) ^ (ε - 2 * η) * (n : ℝ) ^ (3 / 2 + 2 * η) :=
      mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hn₀.le _)
    _ = _ := by
      rw [← Real.rpow_add hn₀]
      congr 1
      ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_fullMangoldtSeries_sub_primeLogSeries_le
#print axioms Goldbach.PrivateResearch.eventually_mangoldt_scaled_square_of_prime
