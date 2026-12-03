import UnconditionalTailAsymptotic
import Conjectures.Goldbach.BeaumontOneSidedHoleCluster

open Filter MeasureTheory

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

open GoldbachBeaumontParameters BeaumontLowScales

private theorem frozenQ_sq_le_height {n : ℕ} (hg : logScale n ^ 8 ≤ n) :
    frozenQ n ^ 2 ≤ n.sqrt + 1 := by
  have hlo : Nat.log 2 (n + 2) ≤ logScale n := Nat.log_mono_right (by omega)
  have hsq : (frozenQ n ^ 2) ^ 2 ≤ n := by
    unfold frozenQ
    simp only [← pow_mul]
    exact (Nat.pow_le_pow_left hlo 8).trans hg
  exact (Nat.le_sqrt'.mpr hsq).trans (Nat.le_succ _)

private theorem frozenQ_le_cutoff (n : ℕ) : frozenQ n ≤ denominatorCutoff n := by
  unfold frozenQ denominatorCutoff
  have hl : Nat.log 2 (n + 2) ≤ logScale n := Nat.log_mono_right (by omega)
  exact (Nat.pow_le_pow_left hl 2).trans
    (Nat.pow_le_pow_right (logScale_pos n) (by decide : 2 ≤ 1000))

private theorem height_le_packetRadius {n : ℕ} (hn : 0 < n)
    (hR : 4 ≤ approximationBound n) :
    ((n.sqrt + 1 : ℕ) : ℝ) / n ≤ packetRadius n := by
  have hR0 : 0 < (approximationBound n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRle : (approximationBound n : ℝ) ≤ window n := by
    exact_mod_cast (Nat.div_le_self (window n) (logScale n ^ 2000))
  calc
    _ ≤ 2 / (window n : ℝ) := rounded_height_div_le_two_div_sqrtFloor hn
    _ ≤ packetRadius n := by
      unfold packetRadius
      linarith only [one_div_le_one_div_of_le hR0 hRle,
        show (2 : ℝ) / window n = 1 / window n + 1 / window n by ring]

private theorem beaumont_common_radius_profile :
    ∀ᶠ n : ℕ in atTop,
      frozenQ n ^ 2 ≤ n.sqrt + 1 ∧ frozenQ n ≤ denominatorCutoff n ∧
      0 ≤ packetRadius n ∧ packetRadius n ≤ 1 / 2 ∧
      ((n.sqrt + 1 : ℕ) : ℝ) / n ≤ packetRadius n ∧
      1 + Real.log (n : ℝ) ≤ (logScale n : ℝ) ∧
      4 * (logScale n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 6 : ℝ) ∧
      totalSpectrumError n (denominatorCutoff n) (packetRadius n) ≤
        12288 * (n : ℝ) / (logScale n : ℝ) ^ 4 := by
  filter_upwards [eventually_prefix_error, eventually_progression_power,
    eventually_logScale_power_le 8, eventually_ge_atTop (100 : ℕ),
    logScale_tendsto.eventually_ge_atTop 32,
    eventually_mul_logScale_power_le_rpow 4 (by norm_num) 2 (1/6) (by norm_num)]
    with n hEP hProg hPow hn hg32 hCube
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hProg1 : 1 ≤ progressionWindow n := by
    exact_mod_cast ((Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 17/36)).trans hProg)
  have hR : 4 ≤ approximationBound n := by
    have hdiv : 24 * progressionWindow n ≤ approximationBound n := Nat.mul_div_le _ _
    omega
  obtain ⟨hδ0, hδhalf, _⟩ := packetRadius_bounds hR
  have hL : 1 + Real.log (n : ℝ) ≤ (logScale n : ℝ) := by
    have hmargin := natural_log_margin (by omega : 0 < n) hg32
    have hlarge : (n : ℝ) ≤ 64 * (scale n : ℝ) := by
      simp only [scale, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hn₀]
    linarith only [hmargin, Real.log_le_log hn₀ hlarge]
  refine ⟨frozenQ_sq_le_height hPow, frozenQ_le_cutoff n, hδ0, hδhalf,
    height_le_packetRadius (by omega) hR, hL, hCube, ?_⟩
  have hE := hEP n (by unfold scale; omega) (by unfold scale; omega)
  calc
    _ ≤ 4096 * (scale n : ℝ) / (logScale n : ℝ) ^ 4 := hE
    _ = _ := by simp only [scale, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Unconditional vanishing linear budget on the frozen small-denominator tails.
The outer height sqrt(n)+1 covers the full standard approximation radius. -/
theorem eventually_frozen_smallDenominatorTail_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in smallDenominatorTail n (frozenQ n) (n.sqrt + 1) (frozenQ n ^ 2),
        ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤ ε * (n : ℝ) :=
  eventually_frozen_smallDenominatorTail_energy_le_of_profile (fun n => (logScale n : ℝ))
    denominatorCutoff packetRadius
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp logScale_tendsto)
    beaumont_common_radius_profile hε

theorem eventually_standardSmallDenominatorTail_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in standardSmallDenominatorTail n, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
        ε * (n : ℝ) :=
  eventually_standardSmallDenominatorTail_of_rounded
    (eventually_frozen_smallDenominatorTail_energy_le hε)

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_standardSmallDenominatorTail_energy_le
