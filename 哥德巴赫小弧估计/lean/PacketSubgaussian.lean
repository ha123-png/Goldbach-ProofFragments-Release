import LocalPacketDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

private theorem packet_half_periodic (m : ℕ) : Function.Periodic (packet m) (1 / 2) := by
  intro t
  unfold packet
  apply Finset.sum_congr rfl
  intro j _
  have hphase : 2 * Real.pi * (2 : ℝ) ^ (j + 1) * (t + 1 / 2) =
      2 * Real.pi * (2 : ℝ) ^ (j + 1) * t + (((2 : ℤ) ^ j : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    rw [pow_succ]
    ring
  rw [hphase, Real.cos_add_int_mul_two_pi]

private theorem packet_one (t : ℝ) : packet 1 t = Real.cos (4 * Real.pi * t) := by
  unfold packet
  rw [Finset.sum_range_one]
  apply congrArg Real.cos
  simp only [Nat.zero_add, pow_one]
  ring

private theorem packet_succ (m : ℕ) (t : ℝ) :
    packet (m + 1) t = Real.cos (4 * Real.pi * t) + packet m (2 * t) := by
  simpa only [Nat.add_comm 1 m, packet_one, pow_one] using packet_prefix_tail 1 m t

private theorem packet_succ_add_quarter (m : ℕ) (t : ℝ) :
    packet (m + 1) (t + 1 / 4) = -Real.cos (4 * Real.pi * t) + packet m (2 * t) := by
  rw [packet_succ, show 4 * Real.pi * (t + 1 / 4) = 4 * Real.pi * t + Real.pi by ring,
    Real.cos_add_pi, show 2 * (t + 1 / 4) = 2 * t + 1 / 2 by ring, packet_half_periodic]

private theorem continuous_packet_exp (m : ℕ) (l : ℝ) :
    Continuous (fun t => Real.exp (l * packet m t)) := by
  unfold packet
  fun_prop

private theorem packet_exp_periodic (m : ℕ) (l : ℝ) :
    Function.Periodic (fun t => Real.exp (l * packet m t)) 1 := by
  intro t
  have h : packet m (t + 1) = packet m t := by
    simpa only [Int.cast_one] using packet_add_int m t 1
  simp only [h]

private theorem packet_exp_pair_bound (m : ℕ) (l t : ℝ) :
    (Real.exp (l * packet (m + 1) t) + Real.exp (l * packet (m + 1) (t + 1 / 4))) / 2 ≤
      Real.exp (l ^ 2 / 2) * Real.exp (l * packet m (2 * t)) := by
  let c := Real.cos (4 * Real.pi * t)
  have hc : c ^ 2 ≤ 1 := by
    dsimp only [c]
    nlinarith only [Real.sin_sq_add_cos_sq (4 * Real.pi * t),
      sq_nonneg (Real.sin (4 * Real.pi * t))]
  have hsq : (l * c) ^ 2 / 2 ≤ l ^ 2 / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [mul_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (sq_nonneg l)
  have hpair : (Real.exp (l * packet (m + 1) t) + Real.exp (l * packet (m + 1) (t + 1 / 4))) / 2 =
      Real.cosh (l * c) * Real.exp (l * packet m (2 * t)) := by
    rw [packet_succ, packet_succ_add_quarter]
    change (Real.exp (l * (c + packet m (2 * t))) + Real.exp (l * (-c + packet m (2 * t)))) / 2 = _
    rw [mul_add, mul_add, mul_neg, Real.exp_add, Real.exp_add, Real.cosh_eq]
    ring
  rw [hpair]
  exact mul_le_mul_of_nonneg_right
    ((Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr hsq)) (Real.exp_pos _).le

/-- A full-period exponential moment of the packet is subgaussian. -/
theorem packet_exp_integral_le (m : ℕ) (l : ℝ) :
    (∫ t in (0 : ℝ)..1, Real.exp (l * packet m t)) ≤ Real.exp ((m : ℝ) * (l ^ 2 / 2)) := by
  induction m with
  | zero => simp [packet]
  | succ m ih =>
      let f (t : ℝ) := Real.exp (l * packet (m + 1) t)
      let g (t : ℝ) := Real.exp (l * packet m t)
      have hf : Continuous f := continuous_packet_exp (m + 1) l
      have hg : Continuous g := continuous_packet_exp m l
      have hf₄ : Continuous (fun t : ℝ => f (t + 1 / 4)) :=
        hf.comp (continuous_id.add continuous_const)
      have hg₂ : Continuous (fun t : ℝ => g (2 * t)) :=
        hg.comp (continuous_const.mul continuous_id)
      have hQuarter : (∫ t in (0 : ℝ)..1, f (t + 1 / 4)) = ∫ t in (0 : ℝ)..1, f t := by
        rw [intervalIntegral.integral_comp_add_right]
        simpa only [zero_add, add_comm (1 : ℝ) (1 / 4)] using
          (packet_exp_periodic (m + 1) l).intervalIntegral_add_eq (1 / 4) 0
      have hTwo : (∫ t in (0 : ℝ)..2, g t) = (∫ t in (0 : ℝ)..1, g t) + ∫ t in (0 : ℝ)..1, g t := by
        have h := (packet_exp_periodic m l).intervalIntegral_add_eq_add 0 1
          (fun a b => hg.intervalIntegrable a b)
        norm_num at h
        exact h
      have hDouble : (∫ t in (0 : ℝ)..1, g (2 * t)) = ∫ t in (0 : ℝ)..1, g t := by
        rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2 : ℝ) ≠ 0)]
        simp only [mul_zero, mul_one, smul_eq_mul, hTwo]
        ring
      have hAverage : (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, (f t + f (t + 1 / 4)) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hf.intervalIntegrable ..)
          (hf₄.intervalIntegrable ..), hQuarter]
        ring
      have hAvContinuous : Continuous (fun t : ℝ => (f t + f (t + 1 / 4)) / 2) :=
        (hf.add hf₄).div_const _
      have hBoundContinuous : Continuous (fun t : ℝ => Real.exp (l ^ 2 / 2) * g (2 * t)) :=
        continuous_const.mul hg₂
      change (∫ t in (0 : ℝ)..1, f t) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * (l ^ 2 / 2))
      calc
        _ = ∫ t in (0 : ℝ)..1, (f t + f (t + 1 / 4)) / 2 := hAverage
        _ ≤ ∫ t in (0 : ℝ)..1, Real.exp (l ^ 2 / 2) * g (2 * t) :=
          intervalIntegral.integral_mono_on zero_le_one (hAvContinuous.intervalIntegrable ..)
            (hBoundContinuous.intervalIntegrable ..) (fun t _ => packet_exp_pair_bound m l t)
        _ = Real.exp (l ^ 2 / 2) * ∫ t in (0 : ℝ)..1, g t := by
          rw [intervalIntegral.integral_const_mul, hDouble]
        _ ≤ Real.exp (l ^ 2 / 2) * Real.exp ((m : ℝ) * (l ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring

/-- Chernoff bound for the packet at any real threshold. -/
theorem packet_superlevel_measure_le_exp (m : ℕ) (z l : ℝ) (hl : 0 ≤ l) :
    volume.real ({t : ℝ | z < packet m t} ∩ Set.Icc 0 1) ≤
      Real.exp ((m : ℝ) * (l ^ 2 / 2) - l * z) := by
  let A := {t : ℝ | z < packet m t}
  have hCont : Continuous (packet m) := by unfold packet; fun_prop
  have hA : MeasurableSet A := (isOpen_lt continuous_const hCont).measurableSet
  have hIndicator : IntervalIntegrable (A.indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    ⟨intervalIntegrable_const.1.indicator hA, intervalIntegrable_const.2.indicator hA⟩
  have hIntegral : (∫ t in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) t) =
      volume.real (A ∩ Set.Icc 0 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      integral_indicator hA, Measure.restrict_restrict hA]
    simp
  have hExpCont : Continuous (fun t => Real.exp (-l * z) * Real.exp (l * packet m t)) :=
    continuous_const.mul (continuous_packet_exp m l)
  change volume.real (A ∩ Set.Icc 0 1) ≤ _
  rw [← hIntegral]
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, Real.exp (-l * z) * Real.exp (l * packet m t) := by
      apply intervalIntegral.integral_mono_on zero_le_one hIndicator (hExpCont.intervalIntegrable ..)
      intro t _
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht, ← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        change z < packet m t at ht
        linarith only [mul_nonneg hl (sub_nonneg.mpr ht.le)]
      · rw [Set.indicator_of_notMem ht]
        positivity
    _ ≤ Real.exp (-l * z) * Real.exp ((m : ℝ) * (l ^ 2 / 2)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (packet_exp_integral_le m l) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- For `J ≤ 12m/25`, every dyadic cell has relative half-height mass at most
`exp (-m/5000)`. The estimate is uniform over the integer cell index. -/
theorem packet_halfheight_dyadic_cell_measure_le_exp {m J : ℕ} (hJ : 25 * J ≤ 12 * m) (k : ℤ) :
    (2 : ℝ) ^ J * volume.real ({t : ℝ | (m : ℝ) / 2 < packet m t} ∩
      Set.Icc ((k : ℝ) / (2 : ℝ) ^ J) (((k : ℝ) + 1) / (2 : ℝ) ^ J)) ≤
    Real.exp (-(m : ℝ) / 5000) := by
  have hJm : J ≤ m := by omega
  have hJR : 25 * (J : ℝ) ≤ 12 * (m : ℝ) := by exact_mod_cast hJ
  calc
    _ ≤ volume.real ({t : ℝ | (m : ℝ) / 2 - J < packet (m - J) t} ∩ Set.Icc 0 1) :=
      packet_dyadic_cell_measure_le hJm k ((m : ℝ) / 2)
    _ ≤ Real.exp (((m - J : ℕ) : ℝ) * ((1 / 50 : ℝ) ^ 2 / 2) -
        (1 / 50 : ℝ) * ((m : ℝ) / 2 - J)) := packet_superlevel_measure_le_exp _ _ _ (by norm_num)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub hJm]
      norm_num
      linarith only [hJR, Nat.cast_nonneg (α := ℝ) m]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.packet_exp_integral_le
#print axioms Goldbach.PrivateResearch.packet_halfheight_dyadic_cell_measure_le_exp
