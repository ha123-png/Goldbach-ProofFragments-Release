import CofactorFejerGrid

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

/-- A packet is at most its middle block plus the number of omitted modes. -/
theorem packet_middle_block_upper {m b j : ℕ} (h : b + j ≤ m) (t : ℝ) :
    packet m t ≤ (m : ℝ) - (j : ℝ) + packet j ((2 : ℝ) ^ b * t) := by
  let r := m - (b + j)
  have hsplit : b + (j + r) = m := by dsimp [r]; omega
  have hlen : (b : ℝ) + (j : ℝ) + (r : ℝ) = m := by exact_mod_cast (Nat.add_assoc b j r).trans hsplit
  have hPacket : packet m t =
      packet b t + (packet j ((2 : ℝ) ^ b * t) +
        packet r ((2 : ℝ) ^ j * ((2 : ℝ) ^ b * t))) := by
    rw [← hsplit]
    rw [packet_prefix_tail b (j + r), packet_prefix_tail j r]
  rw [hPacket]
  linarith only [packet_le_length b t,
    packet_le_length r ((2 : ℝ) ^ j * ((2 : ℝ) ^ b * t)), hlen]

/-- The mean bound on any consecutive block of d points from a grid with
denominator 2^b d. The same half-height threshold is used throughout. -/
theorem cofactor_consecutive_grid_block_le_exp {d m b j : ℕ} (hd : 0 < d)
    (hLen : b + j ≤ m) (hLip : 16 * (2 : ℝ) ^ j ≤ d)
    (α η : ℝ) {w : ℝ → ℝ}
    (hSmall : ∀ t, packet m t ≤ (m : ℝ) / 2 - 2 → w t ≤ η)
    (hBound : ∀ t, w t ≤ 1) (hη : 0 ≤ η) :
    (∑ a ∈ range d, w ((α + (a : ℝ)) / ((2 : ℝ) ^ b * (d : ℝ)))) / d ≤
      η + Real.exp ((j : ℝ) / 5000 - ((j : ℝ) - (m : ℝ) / 2 - 3) / 50) := by
  let wScaled (t : ℝ) := w (t / (2 : ℝ) ^ b)
  have hPow : (2 : ℝ) ^ b ≠ 0 := by positivity
  have hMiddle (t : ℝ) (ht : packet j t ≤ (j : ℝ) - (m : ℝ) / 2 - 2) :
      wScaled t ≤ η := by
    apply hSmall
    have hp := packet_middle_block_upper hLen (t / (2 : ℝ) ^ b)
    rw [mul_div_cancel₀ _ hPow] at hp
    linarith only [hp, ht]
  have hGrid := cofactor_grid_average_le_exp hd hLip α η
    hMiddle (fun t => hBound (t / (2 : ℝ) ^ b)) hη
  simpa only [wScaled, div_div, mul_comm (d : ℝ)] using hGrid

/-- Move a grid kernel from the energy to the weight, with the shifts reversed. -/
theorem weighted_grid_shift_integral_eq (q : ℕ) (kernel : ℕ → ℝ) {w V : ℝ → ℝ}
    (hw : Continuous w) (hV : Continuous V)
    (hwPer : Function.Periodic w 1) (hVPer : Function.Periodic V 1) :
    (∫ t in (0 : ℝ)..1, w t *
      ((∑ a ∈ range q, kernel a * V (t + (a : ℝ) / q)) / (q : ℝ))) =
      ∫ t in (0 : ℝ)..1, V t *
        ((∑ a ∈ range q, kernel a * w (t - (a : ℝ) / q)) / (q : ℝ)) := by
  have expand (u : ℝ → ℝ) (v : ℕ → ℝ → ℝ) (hu : Continuous u) (hv : ∀ a, Continuous (v a)) :
      (∫ t in (0 : ℝ)..1, u t * ((∑ a ∈ range q, kernel a * v a t) / (q : ℝ))) =
        (∑ a ∈ range q, kernel a * (∫ t in (0 : ℝ)..1, u t * v a t)) / (q : ℝ) := by
    simp only [← mul_div_assoc, Finset.mul_sum]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum (f := fun a t => u t * (kernel a * v a t))
        (fun a _ => (hu.mul (continuous_const.mul (hv a))).intervalIntegrable ..)]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have hTerm (t : ℝ) : u t * (kernel a * v a t) = kernel a * (u t * v a t) :=
      mul_left_comm _ _ _
    simp only [hTerm, intervalIntegral.integral_const_mul]
  have shift (a : ℕ) :
      (∫ t in (0 : ℝ)..1, w t * V (t + (a : ℝ) / q)) =
        ∫ t in (0 : ℝ)..1, w (t - (a : ℝ) / q) * V t := by
    let s := (a : ℝ) / q
    let F (t : ℝ) := w (t - s) * V t
    have hF : Function.Periodic F 1 := by
      intro t
      dsimp only [F]
      rw [show t + 1 - s = t - s + 1 by ring, hwPer, hVPer]
    have hT (t : ℝ) : w t * V (t + s) = F (t + s) := by simp [F]
    change (∫ t in (0 : ℝ)..1, w t * V (t + s)) = ∫ t in (0 : ℝ)..1, F t
    simp only [hT, intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1 : ℝ)] using hF.intervalIntegral_add_eq s 0
  rw [expand w (fun a t => V (t + (a : ℝ) / q)) hw
    (fun _ => hV.comp (continuous_id.add continuous_const)),
    expand V (fun a t => w (t - (a : ℝ) / q)) hV
      (fun _ => hw.comp (continuous_id.sub continuous_const))]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [shift a]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_comm ..

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.cofactor_consecutive_grid_block_le_exp
#print axioms Goldbach.PrivateResearch.weighted_grid_shift_integral_eq
