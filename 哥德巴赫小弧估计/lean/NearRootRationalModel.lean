module

public import DivisorGrowthOriginalSection
public import NearRootVaughanTypeI
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped ArithmeticFunction.Moebius BigOperators Topology

namespace Goldbach.PrivateResearch

/-- The geometric model sum with both endpoints `0` and `n` retained. -/
noncomputable def sharpUnitExpSum (n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    Complex.exp (((2 * Real.pi * ((k : ℝ) * β) : ℝ) : ℂ) * Complex.I)

/-- This is the coefficient of the model at any reduced numerator, written
using displacement from that fraction. -/
noncomputable def nearRootRationalModel (n q : ℕ) (β : ℝ) : ℂ :=
  (μ q : ℂ) / (q.totient : ℂ) * sharpUnitExpSum n β

theorem norm_sharpUnitExpSum_le (n : ℕ) (β : ℝ) :
    ‖sharpUnitExpSum n β‖ ≤ (n : ℝ) + 1 := by
  unfold sharpUnitExpSum
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

theorem le_totient_mul_divisorCard {q : ℕ} (hq : 0 < q) : q ≤ q.totient * q.divisors.card := by
  calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hq)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

theorem norm_nearRootRationalModel_le (n : ℕ) {q : ℕ} (hq : 0 < q) (β : ℝ) :
    ‖nearRootRationalModel n q β‖ ≤ ((n : ℝ) + 1) / (q : ℝ) * (q.divisors.card : ℝ) := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hMu : (|(μ q)| : ℝ) ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hRatio : 1 / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
    apply (div_le_div_iff₀ hφ hqR).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast le_totient_mul_divisorCard hq
  rw [nearRootRationalModel, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  calc
    _ ≤ (1 / (q.totient : ℝ)) * ((n : ℝ) + 1) :=
      mul_le_mul (div_le_div_of_nonneg_right hMu hφ.le) (norm_sharpUnitExpSum_le n β)
        (norm_nonneg _) (by positivity)
    _ ≤ ((q.divisors.card : ℝ) / (q : ℝ)) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hRatio (by positivity)
    _ = _ := by ring

/-- Uniform over the displacement throughout the near-root denominator range. -/
theorem eventually_nearRootRationalModel_le :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) →
      ∀ β : ℝ, ‖nearRootRationalModel n q β‖ ≤ (n : ℝ) ^ (53 / 100 : ℝ) := by
  obtain ⟨K, _, hDivisors⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 1000) (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hK := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp hNat).eventually_ge_atTop K
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp hNat).eventually_ge_atTop 2
  have hLog := eventually_logScale_le_rpow (ε := 1 / 1000) (a := 1) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hK, hLarge, hLog] with n hn hKN hLargeN hLogN
  intro q hqlo hqhi β
  let S := (n : ℝ) ^ (1 / 1000 : ℝ)
  let L := 1 + Real.log (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hL : 0 < L := by dsimp only [L]; linarith [Real.log_nonneg hnR]
  have hLS : L ≤ S := by simpa only [one_mul] using hLogN
  have hqR : 0 < (q : ℝ) := (div_pos (Real.sqrt_pos.mpr hn₀) (pow_pos hL 8)).trans_le hqlo
  have hq : 0 < q := Nat.cast_pos.mp hqR
  have hqn : (q : ℝ) ≤ n := hqhi.trans (calc
    Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
    _ = _ := Real.rpow_one _)
  have hTau : (q.divisors.card : ℝ) ≤ S ^ 2 := by
    change K ≤ S at hKN
    calc
      _ ≤ K * (q : ℝ) ^ (1 / 1000 : ℝ) := hDivisors q hq.ne'
      _ ≤ S * S := mul_le_mul hKN (Real.rpow_le_rpow hqR.le hqn (by norm_num))
        (by positivity) (by positivity)
      _ = _ := (pow_two S).symm
  have hnq : (n : ℝ) / (q : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 8 := by
    apply (div_le_iff₀ hqR).mpr
    calc
      (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [← pow_two, Real.sq_sqrt hn₀.le]
      _ ≤ Real.sqrt (n : ℝ) * ((q : ℝ) * L ^ 8) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hL 8)).mp hqlo) (by positivity)
      _ = _ := by ring
  have hn1q : ((n : ℝ) + 1) / (q : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) * L ^ 8) := by
    calc
      _ ≤ (2 * (n : ℝ)) / (q : ℝ) := div_le_div_of_nonneg_right (by linarith only [hnR]) hqR.le
      _ = 2 * ((n : ℝ) / (q : ℝ)) := by rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hnq (by norm_num)
  calc
    _ ≤ ((n : ℝ) + 1) / (q : ℝ) * (q.divisors.card : ℝ) := norm_nearRootRationalModel_le n hq β
    _ ≤ (2 * (Real.sqrt (n : ℝ) * L ^ 8)) * S ^ 2 :=
      mul_le_mul hn1q hTau (Nat.cast_nonneg _) (by positivity)
    _ ≤ (2 * (Real.sqrt (n : ℝ) * S ^ 8)) * S ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLS 8) (by positivity))
          (by norm_num)) (by positivity)
    _ = 2 * (Real.sqrt (n : ℝ) * S ^ 10) := by ring
    _ = 2 * (n : ℝ) ^ (51 / 100 : ℝ) := by
      dsimp only [S]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
      norm_num
    _ ≤ (n : ℝ) ^ (1 / 50 : ℝ) * (n : ℝ) ^ (51 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right hLargeN (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_sharpUnitExpSum_le
#print axioms Goldbach.PrivateResearch.norm_nearRootRationalModel_le
#print axioms Goldbach.PrivateResearch.eventually_nearRootRationalModel_le
