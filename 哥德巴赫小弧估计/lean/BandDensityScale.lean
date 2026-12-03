import PacketSamplingScale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter

namespace Goldbach.PrivateResearch

open ImprovedPacketTail

/-- Logarithmic bounds retaining the loss of at most one in the half-length
packet. -/
theorem packet_length_log_bounds {n : ℕ} (hn : 4 ≤ n) :
    2 * (length n : ℝ) * Real.log 2 ≤ Real.log n ∧
      Real.log n ≤ (2 * (length n : ℝ) + 2) * Real.log 2 := by
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hLower, hUpper⟩ := packet_length_bounds hn
  constructor
  · have h := Real.log_le_log (by positivity : 0 < ((2 : ℝ)^length n)^2) hLower
    simpa only [Real.log_pow, Nat.cast_ofNat, mul_assoc] using h
  · have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.log_pow]
      norm_num
    calc
      _ ≤ Real.log (4 * (4 : ℝ)^length n) := Real.log_le_log hx hUpper
      _ = _ := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, h4]
        ring

/-- The exponential density bound for the packet beats a fixed power of
the ambient length. -/
theorem eventually_packet_band_density_scale :
    ∀ᶠ n : ℕ in atTop,
      (1 + 4 * Real.pi) * Real.exp (-(length n : ℝ) / 5000) ≤
        (n : ℝ)^(-(1/10000) : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := (tendsto_rpow_atTop (show (0 : ℝ) < 1/30000 by norm_num)).comp hNat
  have hGrowth := hT.eventually_ge_atTop ((1 + 4 * Real.pi) * Real.exp (1/5000 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ), hGrowth] with n hn hGrow
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogTwo : Real.log 2 ≤ (3/4 : ℝ) := by
    linarith only [Real.log_two_lt_d9]
  have hLog : Real.log n ≤ (3/2 : ℝ) * ((length n : ℝ) + 1) := calc
    _ ≤ (2 * (length n : ℝ) + 2) * Real.log 2 := (packet_length_log_bounds hn).2
    _ ≤ (2 * (length n : ℝ) + 2) * (3/4 : ℝ) :=
      mul_le_mul_of_nonneg_left hLogTwo (by positivity)
    _ = _ := by ring
  have hExp : -(length n : ℝ) / 5000 ≤ 1/5000 + Real.log n * (-(1/7500) : ℝ) := by
    linarith only [hLog]
  calc
    _ ≤ (1 + 4 * Real.pi) * Real.exp (1/5000 + Real.log n * (-(1/7500) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = ((1 + 4 * Real.pi) * Real.exp (1/5000 : ℝ)) * (n : ℝ)^(-(1/7500) : ℝ) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hx]
      ring
    _ ≤ (n : ℝ)^(1/30000 : ℝ) * (n : ℝ)^(-(1/7500) : ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

def packetBandIndex (n : ℕ) : ℕ := 12 * length n / 25

def packetBandRadius (n : ℕ) : ℕ := 2 ^ packetBandIndex n

theorem packetBandIndex_admissible (n : ℕ) : 25 * packetBandIndex n ≤ 12 * length n := by
  unfold packetBandIndex
  omega

/-- The natural frequency radius is at least `n^0.23` and at most
`n^0.24` for all sufficiently large ambient lengths. -/
theorem eventually_packet_band_radius_scale :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^(23/100 : ℝ) ≤ (packetBandRadius n : ℝ) ∧
        (packetBandRadius n : ℝ) ≤ (n : ℝ)^(6/25 : ℝ) ∧
        25 * packetBandIndex n ≤ 12 * length n := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_ge_atTop ((2 : ℕ)^200)]
    with n hn hLarge
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogTwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hM : 100 ≤ length n := by
    have hLogNat : 200 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hLarge
    unfold length
    exact (show 100 ≤ Nat.log 2 n / 2 by omega).trans (le_max_right _ _)
  have hJLower : 23 * length n + 23 ≤ 50 * packetBandIndex n := by
    unfold packetBandIndex
    omega
  have hJLowerR : 23 * (length n : ℝ) + 23 ≤ 50 * (packetBandIndex n : ℝ) := by
    exact_mod_cast hJLower
  have hJUpperR : 25 * (packetBandIndex n : ℝ) ≤ 12 * (length n : ℝ) := by
    exact_mod_cast packetBandIndex_admissible n
  obtain ⟨hLogLower, hLogUpper⟩ := packet_length_log_bounds hn
  have hExpLower : Real.log n * (23/100 : ℝ) ≤ (packetBandIndex n : ℝ) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hJLowerR hLogTwo.le
    nlinarith only [hLogUpper, h]
  have hExpUpper : (packetBandIndex n : ℝ) * Real.log 2 ≤ Real.log n * (6/25 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hJUpperR hLogTwo.le
    nlinarith only [hLogLower, h]
  have hRadius : (packetBandRadius n : ℝ) = Real.exp ((packetBandIndex n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [packetBandRadius, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨?_, ?_, packetBandIndex_admissible n⟩
  · rw [Real.rpow_def_of_pos hx, hRadius]
    exact Real.exp_le_exp.mpr hExpLower
  · rw [Real.rpow_def_of_pos hx, hRadius]
    exact Real.exp_le_exp.mpr hExpUpper

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_packet_band_density_scale
#print axioms Goldbach.PrivateResearch.eventually_packet_band_radius_scale
