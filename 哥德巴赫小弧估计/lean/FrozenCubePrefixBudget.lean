import DyadicPrimeEnergyProjection
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

/- The cube-root support count follows the proof
in CubePrefixPrimeEnergy.lean. The present module
uses the frozenPrimeSpectrum and its residualPolynomial representation. -/

def frozenCubePrefixSupport (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p => p.Prime ∧ p ^ 3 ≤ n)

/-- The true log-prime terms removed by the frozen cube cutoff. -/
noncomputable def frozenCubePrefixSpectrum (n : ℕ) (t : ℝ) : ℂ :=
  residualPolynomial (frozenCubePrefixSupport n) (fun p => (Real.log (p : ℝ) : ℂ)) t

theorem fullPrimeLogSeries_eq_frozen_add_cubePrefix (n : ℕ) (t : ℝ) :
    fullPrimeLogSeries n t = frozenPrimeSpectrum n t + frozenCubePrefixSpectrum n t := by
  simp only [fullPrimeLogSeries_eq_sum, frozenPrimeSpectrum, frozenPrimeSupport,
    frozenCubePrefixSpectrum, frozenCubePrefixSupport, residualPolynomial_eq_sum,
    sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hPrime : p.Prime
  · by_cases hCube : p ^ 3 ≤ n
    · simp [hPrime, hCube, not_lt_of_ge hCube]
    · simp [hPrime, hCube, lt_of_not_ge hCube]
  · simp [hPrime]

theorem frozenPrimeSpectrum_eq_full_sub_cubePrefix (n : ℕ) (t : ℝ) :
    frozenPrimeSpectrum n t = fullPrimeLogSeries n t - frozenCubePrefixSpectrum n t := by
  rw [fullPrimeLogSeries_eq_frozen_add_cubePrefix, add_sub_cancel_right]

private theorem frozenCubePrefixSupport_card_le (n : ℕ) :
    ((frozenCubePrefixSupport n).card : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) + 1 := by
  let root := (n : ℝ) ^ (1 / 3 : ℝ)
  have hSubset : frozenCubePrefixSupport n ⊆ range (⌊root⌋₊ + 1) := by
    intro p hp
    have hCube : p ^ 3 ≤ n := (mem_filter.mp hp).2.2
    have hRealCube : (p : ℝ) ^ (3 : ℝ) ≤ n := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow]
      exact Nat.cast_le.mpr hCube
    have hRoot : (p : ℝ) ≤ root := by
      simpa only [root, one_div] using
        (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (Nat.cast_nonneg n)
          (by norm_num : (0 : ℝ) < 3)).mpr hRealCube
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hRoot))
  have hCard : (frozenCubePrefixSupport n).card ≤ ⌊root⌋₊ + 1 := by
    simpa only [card_range] using card_le_card hSubset
  have hFloor : ((⌊root⌋₊ : ℕ) : ℝ) ≤ root :=
    Nat.floor_le (show 0 ≤ root from Real.rpow_nonneg (Nat.cast_nonneg n) _)
  change ((frozenCubePrefixSupport n).card : ℝ) ≤ root + 1
  calc
    _ ≤ ((⌊root⌋₊ : ℕ) : ℝ) + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Nat.cast_le.mpr hCard
    _ ≤ _ := add_le_add hFloor le_rfl

theorem frozenCubePrefixSpectrum_energy_le (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖frozenCubePrefixSpectrum n t‖ ^ 2) ≤
      ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 := by
  have hParseval :
      (∫ t in (0 : ℝ)..1, ‖frozenCubePrefixSpectrum n t‖ ^ 2) =
        ∑ p ∈ frozenCubePrefixSupport n, ‖(Real.log (p : ℝ) : ℂ)‖ ^ 2 := by
    simpa only [frozenCubePrefixSpectrum, residualPolynomial_eq_sum] using
      finite_polynomial_parseval (frozenCubePrefixSupport n) (fun p => (Real.log (p : ℝ) : ℂ))
  rw [hParseval]
  calc
    _ ≤ ∑ _p ∈ frozenCubePrefixSupport n, (1 + Real.log (n : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro p hp
      have hpPrime : p.Prime := (mem_filter.mp hp).2.1
      have hpLe : p ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
      have hLog := Real.log_le_log (Nat.cast_pos.mpr hpPrime.pos) (Nat.cast_le.mpr hpLe)
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
      linarith only [hLog]
    _ = ((frozenCubePrefixSupport n).card : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (frozenCubePrefixSupport_card_le n) (sq_nonneg _)

theorem frozenCubePrefixSpectrum_continuous (n : ℕ) : Continuous (frozenCubePrefixSpectrum n) := by
  unfold frozenCubePrefixSpectrum
  simp_rw [residualPolynomial_eq_sum]
  fun_prop

theorem frozenCubePrefixSpectrum_energy_le_on (n : ℕ) {D : Set ℝ}
    (hD : D ⊆ Set.Icc 0 1) :
    (∫ t in D, ‖frozenCubePrefixSpectrum n t‖ ^ 2) ≤
      ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 := by
  have hInt : IntegrableOn (fun t => ‖frozenCubePrefixSpectrum n t‖ ^ 2) (Set.Icc 0 1) :=
    ((frozenCubePrefixSpectrum_continuous n).norm.pow 2).continuousOn.integrableOn_Icc
  calc
    _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖frozenCubePrefixSpectrum n t‖ ^ 2 :=
      setIntegral_mono_set hInt (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun t ht => hD ht)
    _ ≤ _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact frozenCubePrefixSpectrum_energy_le n

private theorem eventually_cubePrefixLogBudget_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 ≤ ε * (n : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound zero_lt_one
  have hAbsorb := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hNat).eventually_ge_atTop
    (8 / ε)
  filter_upwards [hNat.eventually hLog, hAbsorb, eventually_ge_atTop (1 : ℕ)] with n hLog hAbsorb hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hLog₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  rw [Real.norm_of_nonneg hLog₀, Real.norm_of_nonneg (Real.rpow_nonneg hnPos.le _), one_mul]
    at hLog
  have hShiftedLog : 1 + Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hOne := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith only [hOne, hLog]
  have hRoot : (n : ℝ) ^ (1 / 3 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hOne := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hCube := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    linarith only [hOne, hCube]
  calc
    _ ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (2 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
      mul_le_mul hRoot (pow_le_pow_left₀ (by linarith only [hLog₀]) hShiftedLog 2)
        (sq_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _))
    _ = 8 * ((n : ℝ) ^ (1 / 2 : ℝ) *
        ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ))) := by ring
    _ = 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
      norm_num
    _ ≤ (ε * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' hε).mp hAbsorb) (Real.rpow_nonneg hnPos.le _)
    _ = ε * (n : ℝ) := by rw [mul_assoc, ← Real.rpow_add hnPos]; norm_num

theorem eventually_frozenCubePrefixSpectrum_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, ‖frozenCubePrefixSpectrum n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_cubePrefixLogBudget_le hε] with n hBudget
  exact (frozenCubePrefixSpectrum_energy_le n).trans hBudget

theorem eventually_frozenCubePrefixSpectrum_energy_le_on {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Set ℝ, D ⊆ Set.Icc 0 1 →
      (∫ t in D, ‖frozenCubePrefixSpectrum n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_cubePrefixLogBudget_le hε] with n hBudget
  intro D hD
  exact (frozenCubePrefixSpectrum_energy_le_on n hD).trans hBudget

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.fullPrimeLogSeries_eq_frozen_add_cubePrefix
#print axioms Goldbach.PrivateResearch.frozenPrimeSpectrum_eq_full_sub_cubePrefix
#print axioms Goldbach.PrivateResearch.frozenCubePrefixSpectrum_energy_le
#print axioms Goldbach.PrivateResearch.eventually_frozenCubePrefixSpectrum_energy_le
#print axioms Goldbach.PrivateResearch.eventually_frozenCubePrefixSpectrum_energy_le_on
