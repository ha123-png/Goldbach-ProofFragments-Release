import PacketSamplingScale
import PeriodicCellOccupancy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail

/-- A bound on the oscillation of the raw, unnormalized cosine packet. -/
theorem packet_abs_sub_le (m : ℕ) (x y : ℝ) :
    |packet m x - packet m y| ≤ 16 * (2 : ℝ)^m * |x-y| := by
  have hGeom : (∑ j ∈ range m, (2 : ℝ)^(j+1)) = 2 * ((2 : ℝ)^m - 1) := by
    simp only [pow_succ]
    rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
    ring
  have hPi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
  simp only [packet, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range m, |Real.cos (2*Real.pi*(2:ℝ)^(j+1)*x) -
        Real.cos (2*Real.pi*(2:ℝ)^(j+1)*y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range m, (2*Real.pi*(2:ℝ)^(j+1))*|x-y| := by
      apply Finset.sum_le_sum
      intro j _
      have hCos := Real.abs_cos_sub_cos_le
        (2*Real.pi*(2:ℝ)^(j+1)*x) (2*Real.pi*(2:ℝ)^(j+1)*y)
      rwa [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(2:ℝ)^(j+1))] at hCos
    _ = (2*Real.pi) * (∑ j ∈ range m, (2 : ℝ)^(j+1)) * |x-y| := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 8 * (∑ j ∈ range m, (2 : ℝ)^(j+1)) * |x-y| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPi (by positivity)) (abs_nonneg _)
    _ ≤ 16 * (2 : ℝ)^m * |x-y| := by
      rw [hGeom]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      linarith

/-- The raw packet's relaxed superlevel set on one period. -/
noncomputable def relaxedHalfPacketWindow (m : ℕ) (s : ℝ) : Set ℝ :=
  Set.Ioc (0 : ℝ) 1 ∩ {t | (m : ℝ)/2 - s < packet m t}

theorem relaxedHalfPacket_measure_le (m : ℕ) (s : ℝ) :
    volume.real (relaxedHalfPacketWindow m s) ≤
      2 * Real.exp ((13/20 : ℝ)*s) * (3340081/4000000 : ℝ)^m := by
  let D : Set ℝ := {t | (m : ℝ)/2 - s < packet m t}
  have hD : MeasurableSet D :=
    (isOpen_lt continuous_const (by unfold packet; fun_prop)).measurableSet
  have hfun :
      (fun t : ℝ => if (m : ℝ)/2 - s < packet m t then (1 : ℝ) else 0) =
        D.indicator (fun _ => (1 : ℝ)) := by
    funext t
    by_cases ht : (m : ℝ)/2 - s < packet m t
    · rw [Set.indicator_of_mem (show t ∈ D from ht), ite_eq_left ht]
    · rw [Set.indicator_of_notMem (show t ∉ D from ht), ite_eq_right ht]
  have h := half_tail_with_slack m s
  rw [hfun, intervalIntegral.integral_of_le zero_le_one, integral_indicator hD,
    Measure.restrict_restrict hD, Set.inter_comm D, setIntegral_const, smul_eq_mul,
    mul_one] at h
  exact h

/-- For the half-length packet, the one-unit slack costs only a fixed factor. -/
theorem eventually_relaxedHalfPacket_measure_le :
    ∀ᶠ n : ℕ in atTop,
      volume.real (relaxedHalfPacketWindow (length n) 1) ≤ (n : ℝ)^(-(3/25) : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := (tendsto_rpow_atTop (show (0 : ℝ) < 1/200 by norm_num)).comp hNat
  have hGrowth := hT.eventually_ge_atTop (4 * Real.exp (13/20 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ), hGrowth] with n hn hGrow
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ (2 * Real.exp (13/20 : ℝ)) * (3340081/4000000 : ℝ)^length n := by
      simpa only [mul_one] using relaxedHalfPacket_measure_le (length n) 1
    _ ≤ (2 * Real.exp (13/20 : ℝ)) * (2 * (n : ℝ)^(-(1/8) : ℝ)) :=
      mul_le_mul_of_nonneg_left (packet_rho_length_power_le hn) (by positivity)
    _ = (4 * Real.exp (13/20 : ℝ)) * (n : ℝ)^(-(1/8) : ℝ) := by ring
    _ ≤ (n : ℝ)^(1/200 : ℝ) * (n : ℝ)^(-(1/8) : ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

/-- Each grid cell above the long cutoff has raw packet oscillation at most one. -/
theorem eventually_packet_cell_oscillation_le_one :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, ⌊(n : ℝ)^(21/40 : ℝ)⌋₊ < p →
      ∀ x y : ℝ, |x-y| ≤ 1 / (p : ℝ) → |packet (length n) x - packet (length n) y| ≤ 1 := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := (tendsto_rpow_atTop (show (0 : ℝ) < 1/40 by norm_num)).comp hNat
  have hGrowth := hT.eventually_ge_atTop 16
  filter_upwards [eventually_ge_atTop (4 : ℕ), hGrowth] with n hn hGrow
  intro p hp x y hDist
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpCut : (n : ℝ)^(21/40 : ℝ) ≤ (p : ℝ) := (Nat.lt_of_floor_lt hp).le
  have hkSqrt : (2 : ℝ)^length n ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (packet_length_bounds hn).1
  have hLip : 16 * (2 : ℝ)^length n ≤ (p : ℝ) := calc
    _ ≤ 16 * Real.sqrt n := mul_le_mul_of_nonneg_left hkSqrt (by norm_num)
    _ ≤ (n : ℝ)^(1/40 : ℝ) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hGrow (Real.sqrt_nonneg _)
    _ = (n : ℝ)^(21/40 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      norm_num
    _ ≤ _ := hpCut
  calc
    _ ≤ 16 * (2 : ℝ)^length n * |x-y| := packet_abs_sub_le (length n) x y
    _ ≤ 16 * (2 : ℝ)^length n * (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hDist (by positivity)
    _ ≤ (p : ℝ) * (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hLip (by positivity)
    _ = _ := by rw [← mul_div_assoc, mul_one, div_self hpR.ne']

/-- Sampling a nonnegative short-period function on the half-packet, with
the constant absorbed into the power saving. -/
theorem eventually_halfPacket_periodic_integral_le :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, ⌊(n : ℝ)^(21/40 : ℝ)⌋₊ < p →
      ∀ F : ℝ → ℝ, Continuous F → (∀ t, 0 ≤ F t) →
        Function.Periodic F (1 / (p : ℝ)) →
        (∫ t in halfPacketWindow (length n), F t) ≤
          (n : ℝ)^(-(3/25) : ℝ) * (∫ t in (0 : ℝ)..1, F t) := by
  filter_upwards [eventually_relaxedHalfPacket_measure_le, eventually_packet_cell_oscillation_le_one]
    with n hVol hOsc
  intro p hp F hFc hFn hPer
  have hpNat : 0 < p := by omega
  have hOsc' (x y : ℝ) (hDist : |x-y| ≤ 1 / (p : ℝ)) :
      packet (length n) x - packet (length n) y ≤ (1 : ℝ) :=
    (le_abs_self _).trans (hOsc p hp x y hDist)
  have hSample := periodic_superlevel_integral_le_of_oscillation hpNat hFc hFn hPer
    (c := (length n : ℝ)/2) hOsc'
  exact hSample.trans (mul_le_mul_of_nonneg_right hVol
    (intervalIntegral.integral_nonneg zero_le_one (fun t _ => hFn t)))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_halfPacket_periodic_integral_le
