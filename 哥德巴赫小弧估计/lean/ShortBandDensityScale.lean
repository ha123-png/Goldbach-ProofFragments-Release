import BandDensityScale
import PacketSubgaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

def shortPacketBandIndex (n : ℕ) : ℕ := 7 * length n / 25

def shortPacketBandRadius (n : ℕ) : ℕ := 2 ^ shortPacketBandIndex n

theorem shortPacketBandIndex_admissible (n : ℕ) : 25 * shortPacketBandIndex n ≤ 7 * length n := by
  unfold shortPacketBandIndex
  omega

theorem shortPacketBandRadius_pos (n : ℕ) : 0 < shortPacketBandRadius n := by
  unfold shortPacketBandRadius
  positivity

/-- At the smaller cell depth, the half-height tail loses at most `7m/25`
from the prefix. The subgaussian moment at `11/50` gives the stronger exponent. -/
theorem packet_short_dyadic_cell_density_le {m J : ℕ} (hJ : 25 * J ≤ 7 * m) (k : ℤ) :
    (2 : ℝ) ^ J * volume.real ({t : ℝ | (m : ℝ) / 2 < packet m t} ∩
      Set.Icc ((k : ℝ) / (2 : ℝ) ^ J) (((k : ℝ) + 1) / (2 : ℝ) ^ J)) ≤
    Real.exp (-(121 : ℝ) * (m : ℝ) / 5000) := by
  have hJm : J ≤ m := by omega
  have hJR : 25 * (J : ℝ) ≤ 7 * (m : ℝ) := by exact_mod_cast hJ
  calc
    _ ≤ volume.real ({t : ℝ | (m : ℝ) / 2 - J < packet (m - J) t} ∩ Set.Icc 0 1) :=
      packet_dyadic_cell_measure_le hJm k ((m : ℝ) / 2)
    _ ≤ Real.exp (((m - J : ℕ) : ℝ) * ((11 / 50 : ℝ) ^ 2 / 2) -
        (11 / 50 : ℝ) * ((m : ℝ) / 2 - J)) := packet_superlevel_measure_le_exp _ _ _ (by norm_num)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub hJm]
      norm_num
      linarith only [hJR, Nat.cast_nonneg (α := ℝ) J]

/-- The short width uses powers of two and is bounded by `n ^ 0.14`. -/
theorem shortPacketBandRadius_le {n : ℕ} (hn : 4 ≤ n) :
    (shortPacketBandRadius n : ℝ) ≤ (n : ℝ) ^ (7 / 50 : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogTwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hJR : 25 * (shortPacketBandIndex n : ℝ) ≤ 7 * (length n : ℝ) := by
    exact_mod_cast shortPacketBandIndex_admissible n
  have hExp : (shortPacketBandIndex n : ℝ) * Real.log 2 ≤ Real.log n * (7 / 50 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hJR hLogTwo.le
    nlinarith only [h, (packet_length_log_bounds hn).1]
  have hRadius : (shortPacketBandRadius n : ℝ) = Real.exp ((shortPacketBandIndex n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [shortPacketBandRadius, Nat.cast_pow, Nat.cast_ofNat]
  rw [hRadius, Real.rpow_def_of_pos hn₀]
  exact Real.exp_le_exp.mpr hExp

/-- The exponential cell density absorbs the variation constant and still
supplies a factor `n ^ (-0.016)`. -/
theorem eventually_short_packet_band_density_scale :
    ∀ᶠ n : ℕ in atTop,
      (1 + 4 * Real.pi) * Real.exp (-(121 : ℝ) * (length n : ℝ) / 5000) ≤
        (n : ℝ) ^ (-(2 / 125) : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 7500 by norm_num)).comp hNat
  have hGrowth := hT.eventually_ge_atTop ((1 + 4 * Real.pi) * Real.exp (121 / 5000 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ), hGrowth] with n hn hGrow
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogTwo : Real.log 2 ≤ (3 / 4 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have hLog : Real.log n ≤ (3 / 2 : ℝ) * ((length n : ℝ) + 1) := calc
    _ ≤ (2 * (length n : ℝ) + 2) * Real.log 2 := (packet_length_log_bounds hn).2
    _ ≤ (2 * (length n : ℝ) + 2) * (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hLogTwo (by positivity)
    _ = _ := by ring
  have hExp : -(121 : ℝ) * (length n : ℝ) / 5000 ≤
      121 / 5000 + Real.log n * (-(121 / 7500) : ℝ) := by
    linarith only [hLog]
  calc
    _ ≤ (1 + 4 * Real.pi) * Real.exp (121 / 5000 + Real.log n * (-(121 / 7500) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = ((1 + 4 * Real.pi) * Real.exp (121 / 5000 : ℝ)) * (n : ℝ) ^ (-(121 / 7500) : ℝ) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hn₀]
      ring
    _ ≤ (n : ℝ) ^ (1 / 7500 : ℝ) * (n : ℝ) ^ (-(121 / 7500) : ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hn₀.le _)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

theorem halfPacketWindow_measure_le_rpow_eighth {n : ℕ} (hn : 4 ≤ n) :
    volume.real (halfPacketWindow (length n)) ≤ 4 * (n : ℝ) ^ (-(1 / 8) : ℝ) := by
  calc
    _ ≤ 2 * (3340081 / 4000000 : ℝ) ^ length n := halfPacketWindow_measure_le _
    _ ≤ 2 * (2 * (n : ℝ) ^ (-(1 / 8) : ℝ)) :=
      mul_le_mul_of_nonneg_left (packet_rho_length_power_le hn) (by norm_num)
    _ = _ := by ring

/-- The squared Cauchy--Schwarz scale for one translated band is bounded
by a negative power using only packet geometry and its global measure. -/
theorem eventually_short_packet_band_density_product_le :
    ∀ᶠ n : ℕ in atTop,
      (shortPacketBandRadius n : ℝ) *
        ((1 + 4 * Real.pi) * Real.exp (-(121 : ℝ) * (length n : ℝ) / 5000)) *
        volume.real (halfPacketWindow (length n)) ≤
      4 * (n : ℝ) ^ (-(1 / 1000) : ℝ) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_short_packet_band_density_scale]
    with n hn hDensity
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ ((n : ℝ) ^ (7 / 50 : ℝ) * (n : ℝ) ^ (-(2 / 125) : ℝ)) *
        (4 * (n : ℝ) ^ (-(1 / 8) : ℝ)) := by
      refine mul_le_mul (mul_le_mul (shortPacketBandRadius_le hn) hDensity (by positivity) (by positivity))
        (halfPacketWindow_measure_le_rpow_eighth hn) (by positivity) (by positivity)
    _ = 4 * (((n : ℝ) ^ (7 / 50 : ℝ) * (n : ℝ) ^ (-(2 / 125) : ℝ)) *
        (n : ℝ) ^ (-(1 / 8) : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.packet_short_dyadic_cell_density_le
#print axioms Goldbach.PrivateResearch.eventually_short_packet_band_density_product_le
