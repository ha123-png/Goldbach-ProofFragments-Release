module

public import DivisorGrowthOriginalSection
public import UnitDivisorEnergyEnvelope
public import UniformProperPowerBudget
public import VaughanLongPrimeEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem properPower_coeff_energy_of_le (n u U V : ℕ)
    (hu : 1 ≤ u) (huU : u ≤ U) (hUV : U^21 ≤ V)
    (hzero : vaughanProperPowerCoeff u V 0 = 0) :
    (∑ k ∈ range (n+1), (vaughanProperPowerCoeff u V k)^2) ≤
      (n : ℝ) * (1 + Real.log n)^3 / (U : ℝ)^5 := by
  have hU : 0 < U := hu.trans huU
  have hUR : 0 < (U : ℝ) := Nat.cast_pos.mpr hU
  have hs := square_divisor_energy n U V (U^7) (pow_pos hU 7)
    (by simpa only [← pow_mul] using hUV) (vaughanProperPowerCoeff u V) hzero
    (fun k _ => (abs_vaughanProperPowerCoeff_le u V k hu).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr huU) (Real.log_natCast_nonneg k)))
    (fun _ _ hc => square_dvd_of_vaughanProperPowerCoeff_ne_zero hc)
  have hl := Real.log_natCast_nonneg n
  have hSq := pow_le_pow_left₀ hl (show Real.log (n : ℝ) ≤ 1 + Real.log n by linarith) 2
  calc
    _ ≤ _ := hs
    _ = (n : ℝ) * (1 + Real.log n) * (Real.log n)^2 / (U : ℝ)^5 := by
      rw [Nat.cast_pow]
      field_simp [hUR.ne']
    _ ≤ (n : ℝ) * (1 + Real.log n) * (1 + Real.log n)^2 / (U : ℝ)^5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by positivity)) (by positivity)
    _ = _ := by ring

/-- Each permitted short cutoff has one continuous error envelope for all
positive coprimality moduli up to `n`, including variable choices of modulus. -/
theorem eventually_uniform_small_cutoff_typeII_prime_replacement {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let U := ⌊(n : ℝ)^(1/40 : ℝ)⌋₊
      let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
      ∀ u : ℕ, 1 ≤ u → u ≤ U →
        ∃ E : ℝ → ℝ, Continuous E ∧ (∀ t, 0 ≤ E t) ∧
          (∀ t (q : ℕ), 0 < q → q ≤ n →
            let I := (range (n+1)).filter (fun k => k.Coprime q)
            ‖residualPolynomial I (fun k => (typeIILongCoeff u V k ArithmeticFunction.vonMangoldt : ℂ)) t -
              residualPolynomial I (fun k => (typeIILongCoeff u V k primeOnlyLog : ℂ)) t‖^2 ≤ E t) ∧
          (∫ t in (0 : ℝ)..1, E t) ≤ ε * n / (1 + Real.log n)^2 := by
  obtain ⟨C, hC, htau⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (show (0 : ℝ) < 1/64 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_divisor_properPower_budget hC hε]
    with n hn hBudget
  intro U V u hu huU
  let c (k : ℕ) : ℂ := vaughanProperPowerCoeff u V k
  let B := C * (n : ℝ)^(1/64 : ℝ)
  have hB : 0 ≤ B := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hd {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : (k.divisors.card : ℝ) ≤ B :=
    (htau k hk.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hkn) (by norm_num)) hC.le)
  have hzero : vaughanProperPowerCoeff u V 0 = 0 := by
    simpa using abs_vaughanProperPowerCoeff_le u V 0 hu
  have hz : c 0 = 0 := by simp only [c, hzero, Complex.ofReal_zero]
  refine ⟨unitDivisorEnergyEnvelope n n B c, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun t => unitDivisorEnergyEnvelope n n B c t)
    simp_rw [unitDivisorEnergyEnvelope_eq_sum, residualPolynomial_eq_sum]
    fun_prop
  · intro t
    rw [unitDivisorEnergyEnvelope_eq_sum]
    exact mul_nonneg hB (sum_nonneg (fun _ _ => sq_nonneg _))
  · intro t q hq hqn
    let I := (range (n+1)).filter (fun k => k.Coprime q)
    have h : residualPolynomial I (fun k => (typeIILongCoeff u V k ArithmeticFunction.vonMangoldt : ℂ)) t -
        residualPolynomial I (fun k => (typeIILongCoeff u V k primeOnlyLog : ℂ)) t = residualPolynomial I c t := by
      simp only [residualPolynomial_eq_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      rw [← sub_mul, ← Complex.ofReal_sub, longCoeff_sub_prime]
    change ‖residualPolynomial I (fun k => (typeIILongCoeff u V k ArithmeticFunction.vonMangoldt : ℂ)) t -
      residualPolynomial I (fun k => (typeIILongCoeff u V k primeOnlyLog : ℂ)) t‖^2 ≤ _
    rw [h]
    exact coprime_polynomial_norm_sq_le_unitDivisorEnergyEnvelope n n hq hqn (hd hq hqn) c t
  · have hEnergy := integral_unitDivisorEnergyEnvelope_le n n hB (D := B)
        (fun k hk => hd (mem_Icc.mp hk).1 (mem_Icc.mp hk).2) c hz
    have hSum : (∑ k ∈ range (n+1), ‖c k‖^2) ≤
        (n : ℝ) * (1 + Real.log n)^3 / (U : ℝ)^5 := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact properPower_coeff_energy_of_le n u U V hu huU (properPower_cutoffs hn).2 hzero
    calc
      _ ≤ _ := hEnergy
      _ = B^2 * _ := by rw [sq]
      _ ≤ B^2 * _ := mul_le_mul_of_nonneg_left hSum (sq_nonneg _)
      _ ≤ _ := hBudget

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_uniform_small_cutoff_typeII_prime_replacement
