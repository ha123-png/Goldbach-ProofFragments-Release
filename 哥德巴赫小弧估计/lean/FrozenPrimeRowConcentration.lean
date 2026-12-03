import DyadicPrimeEnergyProjection
import BandDensityScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- The smallest integer depth guaranteed by the uniform Chernoff estimate
with a seven-logarithm safety margin. -/
noncomputable def primeRowDepth (n : ℕ) : ℕ :=
  ⌈(length n : ℝ) / 2 +
    Real.sqrt (14 * (length n : ℝ) * Real.log (1 + Real.log (n : ℝ)))⌉₊

theorem eventually_primeRowDepth_conditions :
    ∀ᶠ n : ℕ in atTop, primeRowDepth n ≤ length n ∧ 0 < primeRowDepth n ∧
      (length n : ℝ) / 2 ≤ primeRowDepth n ∧
      14 * (primeRowDepth n : ℝ) * Real.log (1 + Real.log (n : ℝ)) ≤
        ((primeRowDepth n : ℝ) - (length n : ℝ) / 2)^2 := by
  have hL : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hslow := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 224 by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hL.eventually hslow,
    hL.eventually_ge_atTop 8] with n hn hlog hlarge
  let k : ℝ := length n
  let L := 1 + Real.log (n : ℝ)
  have hk : 0 < k := by
    have : 1 ≤ length n := le_max_left _ _
    change (0 : ℝ) < (length n : ℝ)
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hslow_n : Real.log L ≤ (1/224 : ℝ) * L := by
    change ‖Real.log L‖ ≤ (1/224 : ℝ) * ‖id L‖ at hlog
    simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg hlog0,
      abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hL1)] using hlog
  have h2log : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hnorm : L ≤ 2 * k + 3 := by
    have h := (packet_length_log_bounds hn).2.trans
      (mul_le_mul_of_nonneg_left h2log (by positivity))
    dsimp [L, k]
    linarith
  have hbig : 8 ≤ L := hlarge
  have hg : 56 * Real.log L ≤ k := by linarith
  let b := Real.sqrt (14 * k * Real.log L)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b^2 = 14 * k * Real.log L := Real.sq_sqrt (by positivity)
  have hb : b ≤ k / 2 := by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hg)]
  have hj : primeRowDepth n ≤ length n := Nat.ceil_le.mpr (by change k / 2 + b ≤ k; linarith)
  have hceil : k / 2 + b ≤ (primeRowDepth n : ℝ) := Nat.le_ceil _
  have hjpos : (0 : ℝ) < (primeRowDepth n : ℝ) := by linarith
  refine ⟨hj, by exact_mod_cast hjpos, by change k/2 ≤ _; linarith, ?_⟩
  have hj' : (primeRowDepth n : ℝ) ≤ k := Nat.cast_le.mpr hj
  have hsq := sq_le_sq₀ hb0 (show 0 ≤ (primeRowDepth n : ℝ) - k / 2 by linarith)
  change 14 * (primeRowDepth n : ℝ) * Real.log L ≤ ((primeRowDepth n : ℝ) - k / 2)^2
  calc
    _ ≤ 14 * k * Real.log L := mul_le_mul_of_nonneg_right (by linarith) hlog0
    _ = b^2 := hb2.symm
    _ ≤ _ := hsq.mpr (by linarith)

/-- On every measurable portion of the frozen half-packet, the true spectral
energy outside the points with more than logarithmic-square amplification
over their dyadic row average fits in the indicated budget. -/
theorem eventually_frozen_energy_concentrated :
    ∀ᶠ n : ℕ in atTop, ∀ D : Set ℝ, MeasurableSet D → D ⊆ Set.Icc 0 1 →
      (∀ t ∈ D, (length n : ℝ) / 2 < packet (length n) t) →
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
        (∫ t in D ∩ {u | (1 + Real.log (n : ℝ))^2 *
            frozenPrimeTrace n (primeRowDepth n) u < ‖frozenPrimeSpectrum n u‖^2},
          ‖frozenPrimeSpectrum n t‖^2) + (n : ℝ)/(1 + Real.log (n : ℝ))^3 := by
  filter_upwards [eventually_primeRowDepth_conditions] with n hn
  intro D hD hI hHalf
  let f := fun t => ‖frozenPrimeSpectrum n t‖^2
  let R := fun t => (1 + Real.log (n : ℝ))^2 * frozenPrimeTrace n (primeRowDepth n) t
  let A := D ∩ {t | R t < f t}
  have hf : Continuous f := by
    dsimp [f, frozenPrimeSpectrum]
    simp_rw [residualPolynomial_eq_sum]
    fun_prop
  have hR : Continuous R := by
    change Continuous (fun t => (1 + Real.log (n : ℝ))^2 *
      shiftMean (2^(primeRowDepth n + 1)) f t)
    unfold shiftMean
    fun_prop
  have hA : MeasurableSet A := hD.inter (measurableSet_lt hR.measurable hf.measurable)
  have hsub : A ⊆ D := Set.inter_subset_left
  have hweak := integral_frozenPrime_weakRow_le (hD.diff hA)
    (Set.Subset.trans Set.sdiff_subset hI) n hn.1 hn.2.1
    (fun t ht => hHalf t ht.1) hn.2.2.1 hn.2.2.2
    (fun t ht => le_of_not_gt (fun h => ht.2 ⟨ht.1, h⟩))
  have hi : IntegrableOn f D := hf.continuousOn.integrableOn_Icc.mono_set hI
  change (∫ t in D, f t) ≤ (∫ t in A, f t) + _
  change (∫ t in D \ A, f t) ≤ _ at hweak
  rw [setIntegral_sdiff hA hi hsub] at hweak
  linarith

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozen_energy_concentrated
