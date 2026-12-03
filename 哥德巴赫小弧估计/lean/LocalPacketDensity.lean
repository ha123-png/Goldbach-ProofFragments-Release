import ImprovedPacketTail
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

/-- The initial block and its rescaled tail use the same packet convention. -/
theorem packet_prefix_tail (J r : ℕ) (t : ℝ) :
    packet (J + r) t = packet J t + packet r ((2 : ℝ) ^ J * t) := by
  unfold packet
  rw [Finset.sum_range_add]
  apply congrArg (fun v : ℝ => (∑ j ∈ Finset.range J,
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) + v)
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg Real.cos
  rw [show J + j + 1 = J + (j + 1) by omega, pow_add]
  ring

theorem packet_add_int (m : ℕ) (t : ℝ) (k : ℤ) : packet m (t + (k : ℝ)) = packet m t := by
  unfold packet
  apply Finset.sum_congr rfl
  intro j _
  have hphase : 2 * Real.pi * (2 : ℝ) ^ (j + 1) * (t + (k : ℝ)) =
      2 * Real.pi * (2 : ℝ) ^ (j + 1) * t + (((2 : ℤ) ^ (j + 1) * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hphase, Real.cos_add_int_mul_two_pi]

theorem packet_le_length (m : ℕ) (t : ℝ) : packet m t ≤ (m : ℝ) := by
  unfold packet
  calc
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => Real.cos_le_one _)
    _ = _ := by simp

/-- On the cell with index `k`, the tail in cell coordinate `x` is exactly
the unshifted packet of length `m - J`. -/
theorem packet_dyadic_cell_split {m J : ℕ} (hJ : J ≤ m) (k : ℤ) (x : ℝ) :
    packet m (((k : ℝ) + x) / (2 : ℝ) ^ J) =
      packet J (((k : ℝ) + x) / (2 : ℝ) ^ J) + packet (m - J) x := by
  have hm : J + (m - J) = m := Nat.add_sub_of_le hJ
  have hpow : (2 : ℝ) ^ J ≠ 0 := by positivity
  have h := packet_prefix_tail J (m - J) (((k : ℝ) + x) / (2 : ℝ) ^ J)
  rw [hm, mul_comm ((2 : ℝ) ^ J) _, div_mul_cancel₀ _ hpow, add_comm (k : ℝ) x,
    packet_add_int] at h
  simpa only [add_comm x (k : ℝ)] using h

private theorem continuous_packet_for_cell (m : ℕ) : Continuous (packet m) := by
  unfold packet
  fun_prop

private theorem measurable_packet_superlevel (m : ℕ) (z : ℝ) :
    MeasurableSet {t : ℝ | z < packet m t} :=
  (isOpen_lt continuous_const (continuous_packet_for_cell m)).measurableSet

private theorem intervalIntegrable_indicator_one {A : Set ℝ} (hA : MeasurableSet A)
    (a b : ℝ) : IntervalIntegrable (A.indicator (fun _ => (1 : ℝ))) volume a b :=
  ⟨intervalIntegrable_const.1.indicator hA, intervalIntegrable_const.2.indicator hA⟩

/-- The relative indicator integral on a dyadic cell is bounded by the
full-period integral of the relaxed tail. The half-height case is `z = m/2`. -/
theorem packet_dyadic_cell_integral_le {m J : ℕ} (hJ : J ≤ m) (k : ℤ) (z : ℝ) :
    (2 : ℝ) ^ J * (∫ t in (k : ℝ) / (2 : ℝ) ^ J..((k : ℝ) + 1) / (2 : ℝ) ^ J,
      ({s : ℝ | z < packet m s}).indicator (fun _ => (1 : ℝ)) t) ≤
    ∫ x in (0 : ℝ)..1, ({s : ℝ | z - (J : ℝ) < packet (m - J) s}).indicator
      (fun _ => (1 : ℝ)) x := by
  let s := (2 : ℝ) ^ J
  let u (x : ℝ) := ((k : ℝ) + x) / s
  let A := {t : ℝ | z < packet m t}
  let B := {x : ℝ | z - (J : ℝ) < packet (m - J) x}
  let f := A.indicator (fun _ => (1 : ℝ))
  have hs : 0 < s := by dsimp only [s]; positivity
  have hA : MeasurableSet A := measurable_packet_superlevel m z
  have hB : MeasurableSet B := measurable_packet_superlevel (m - J) (z - J)
  have hu : Continuous u := by dsimp only [u]; fun_prop
  have hComp : (fun x => f (u x)) = (u ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : u x ∈ A
    · rw [show f (u x) = 1 from Set.indicator_of_mem hx _,
        Set.indicator_of_mem (show x ∈ u ⁻¹' A from hx)]
    · rw [show f (u x) = 0 from Set.indicator_of_notMem hx _,
        Set.indicator_of_notMem (show x ∉ u ⁻¹' A from hx)]
  have hScale : s * (∫ t in (k : ℝ) / s..((k : ℝ) + 1) / s, f t) =
      ∫ x in (0 : ℝ)..1, f (u x) := by
    have h := intervalIntegral.integral_comp_add_div f (a := 0) (b := 1) hs.ne' ((k : ℝ) / s)
    simpa only [zero_div, add_zero, ← add_div, smul_eq_mul, u] using h.symm
  change s * (∫ t in (k : ℝ) / s..((k : ℝ) + 1) / s, f t) ≤
    ∫ x in (0 : ℝ)..1, B.indicator (fun _ => (1 : ℝ)) x
  rw [hScale]
  apply intervalIntegral.integral_mono_on zero_le_one
    (hComp.symm ▸ intervalIntegrable_indicator_one (hu.measurable hA) 0 1)
    (intervalIntegrable_indicator_one hB 0 1)
  intro x _
  by_cases hx : u x ∈ A
  · have hxB : x ∈ B := by
      change z < packet m (u x) at hx
      change z - (J : ℝ) < packet (m - J) x
      have hSplit : packet m (u x) = packet J (u x) + packet (m - J) x :=
        packet_dyadic_cell_split hJ k x
      linarith only [hx, hSplit, packet_le_length J (u x)]
    rw [show f (u x) = 1 from Set.indicator_of_mem hx _, Set.indicator_of_mem hxB]
  · rw [show f (u x) = 0 from Set.indicator_of_notMem hx _]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem interval_indicator_one_eq_volume_real {A : Set ℝ} (hA : MeasurableSet A)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, A.indicator (fun _ => (1 : ℝ)) t) = volume.real (A ∩ Set.Icc a b) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_indicator hA, Measure.restrict_restrict hA]
  simp

/-- Relative Lebesgue measure of a packet superlevel set on an arbitrary dyadic
cell. Multiply by the reciprocal cell length to normalize the cell to unit mass. -/
theorem packet_dyadic_cell_measure_le {m J : ℕ} (hJ : J ≤ m) (k : ℤ) (z : ℝ) :
    (2 : ℝ) ^ J * volume.real ({t : ℝ | z < packet m t} ∩
      Set.Icc ((k : ℝ) / (2 : ℝ) ^ J) (((k : ℝ) + 1) / (2 : ℝ) ^ J)) ≤
    volume.real ({t : ℝ | z - (J : ℝ) < packet (m - J) t} ∩ Set.Icc 0 1) := by
  have hcell : (k : ℝ) / (2 : ℝ) ^ J ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ J :=
    div_le_div_of_nonneg_right (lt_add_one _).le (by positivity)
  rw [← interval_indicator_one_eq_volume_real (measurable_packet_superlevel m z) hcell,
    ← interval_indicator_one_eq_volume_real (measurable_packet_superlevel (m - J) (z - J)) zero_le_one]
  exact packet_dyadic_cell_integral_le hJ k z

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.packet_dyadic_cell_measure_le
