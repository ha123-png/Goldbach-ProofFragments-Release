import DyadicPrimeEnergyProjection
import PacketSubgaussian
import Mathlib.Tactic.FieldSimp

open Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (packet)

private theorem eighth_power_exp_bound (x y : ℝ) (hy : 0 < y) :
    x ^ 8 ≤ 40320 * y ^ 8 * (Real.exp (x / y) + Real.exp (-x / y)) := by
  have h := Real.pow_div_factorial_le_exp (div_nonneg (abs_nonneg x) hy.le) 8
  have hp : |x| ^ 8 = x ^ 8 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [div_pow, hp] at h
  norm_num [Nat.factorial] at h
  have hb : x ^ 8 ≤ 40320 * y ^ 8 * Real.exp (|x| / y) := by
    have h' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 40320)).mp h
    calc
      x ^ 8 ≤ (Real.exp (|x| / y) * 40320) * y ^ 8 :=
        (div_le_iff₀ (pow_pos hy 8)).mp h'
      _ = _ := by ring
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg hx]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- The eighth moment of the unnormalized packet is bounded by the fourth
power of its length times an absolute constant. -/
theorem integral_packet_eighth_le (b : ℕ) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, packet b t ^ 8) ≤
      (80640 * Real.exp (1 / 2)) * (b : ℝ) ^ 4 := by
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  let y := Real.sqrt (b : ℝ)
  have hy : 0 < y := Real.sqrt_pos.2 hbR
  have hy8 : y ^ 8 = (b : ℝ) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt hbR.le]
  have hscale : (b : ℝ) * ((1 / y) ^ 2 / 2) = 1 / 2 := by
    have hs : y ^ 2 = (b : ℝ) := Real.sq_sqrt hbR.le
    rw [div_pow, one_pow, ← hs]
    field_simp [hy.ne']
  have hscale' : (b : ℝ) * ((-1 / y) ^ 2 / 2) = 1 / 2 := by
    rw [neg_div, neg_sq, hscale]
  let f (t : ℝ) := Real.exp ((1 / y) * packet b t)
  let g (t : ℝ) := Real.exp ((-1 / y) * packet b t)
  have hf : Continuous f := by dsimp [f, packet]; fun_prop
  have hg : Continuous g := by dsimp [g, packet]; fun_prop
  have hp : Continuous (fun t => packet b t ^ 8) := by unfold packet; fun_prop
  have hF : (∫ t in (0 : ℝ)..1, f t) ≤ Real.exp (1 / 2) := by
    simpa only [f, hscale] using packet_exp_integral_le b (1 / y)
  have hG : (∫ t in (0 : ℝ)..1, g t) ≤ Real.exp (1 / 2) := by
    simpa only [g, hscale'] using packet_exp_integral_le b (-1 / y)
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 40320 * y ^ 8 * (f t + g t) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hp.intervalIntegrable ..)
        ((continuous_const.mul (hf.add hg)).intervalIntegrable ..)
      intro t _
      have hpos : (1 / y) * packet b t = packet b t / y := by ring
      have hneg : (-1 / y) * packet b t = -packet b t / y := by ring
      simpa only [f, g, hpos, hneg] using eighth_power_exp_bound (packet b t) y hy
    _ = 40320 * y ^ 8 * ((∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
    _ ≤ 40320 * y ^ 8 * (Real.exp (1 / 2) + Real.exp (1 / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hF hG) (by positivity)
    _ = _ := by rw [hy8]; ring

private def cosineMode (h : ℕ) (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * ((h : ℝ) * t))

private inductive CosineDegree (D : ℕ) : (ℝ → ℝ) → Prop
  | mode (h : ℕ) (hh : h ≤ D) : CosineDegree D (cosineMode h)
  | add {f g : ℝ → ℝ} : CosineDegree D f → CosineDegree D g →
      CosineDegree D (fun t => f t + g t)
  | scale (c : ℝ) {f : ℝ → ℝ} : CosineDegree D f → CosineDegree D (fun t => c * f t)

private theorem cosineMode_mul (p q : ℕ) :
    (fun t => cosineMode p t * cosineMode q t) =
      fun t => (1 / 2) * (cosineMode (p - q + (q - p)) t + cosineMode (p + q) t) := by
  funext t
  unfold cosineMode
  have hs : 2 * Real.pi * ((p : ℝ) * t) + 2 * Real.pi * ((q : ℝ) * t) =
      2 * Real.pi * (((p + q : ℕ) : ℝ) * t) := by push_cast; ring
  have hd : Real.cos (2 * Real.pi * ((p : ℝ) * t) - 2 * Real.pi * ((q : ℝ) * t)) =
      Real.cos (2 * Real.pi * (((p - q + (q - p) : ℕ) : ℝ) * t)) := by
    rcases le_total q p with h | h
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
      congr 1
      ring
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
      rw [← Real.cos_neg (2 * Real.pi * ((p : ℝ) * t) - 2 * Real.pi * ((q : ℝ) * t))]
      congr 1
      ring
  have h := Real.two_mul_cos_mul_cos (2 * Real.pi * ((p : ℝ) * t))
    (2 * Real.pi * ((q : ℝ) * t))
  rw [hd, hs] at h
  linarith only [h]

private theorem CosineDegree.mul_mode {D : ℕ} {f : ℝ → ℝ} (hf : CosineDegree D f)
    {E q : ℕ} (hq : q ≤ E) : CosineDegree (D + E) (fun t => f t * cosineMode q t) := by
  induction hf with
  | mode p hp =>
      rw [cosineMode_mul]
      exact .scale (1 / 2) (.add (.mode _ (by omega)) (.mode _ (by omega)))
  | add _ _ ihf ihg =>
      simpa only [add_mul] using CosineDegree.add ihf ihg
  | scale c _ ih =>
      simpa only [mul_assoc] using CosineDegree.scale c ih

private theorem CosineDegree.mul {D E : ℕ} {f g : ℝ → ℝ}
    (hf : CosineDegree D f) (hg : CosineDegree E g) :
    CosineDegree (D + E) (fun t => f t * g t) := by
  induction hg with
  | mode q hq => exact hf.mul_mode hq
  | add _ _ ihg ihh =>
      simpa only [mul_add] using CosineDegree.add ihg ihh
  | scale c _ ih =>
      simpa only [mul_left_comm] using CosineDegree.scale c ih

private theorem CosineDegree.pow {D : ℕ} {f : ℝ → ℝ} (hf : CosineDegree D f) (r : ℕ) :
    CosineDegree (r * D) (fun t => f t ^ r) := by
  induction r with
  | zero =>
      simpa [cosineMode] using (CosineDegree.mode 0 (le_refl 0))
  | succ r ih =>
      simpa only [pow_succ, Nat.succ_mul] using ih.mul hf

private theorem CosineDegree.sum {ι : Type*} (S : Finset ι) (D : ℕ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, CosineDegree D (f i)) : CosineDegree D (fun t => ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa using CosineDegree.scale 0 (CosineDegree.mode 0 (Nat.zero_le D))
  | insert i S hi ih =>
      have hS := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hI := hf i (Finset.mem_insert_self i S)
      simpa only [Finset.sum_insert hi] using CosineDegree.add hI hS

private theorem packet_degree (b : ℕ) : CosineDegree (2 ^ b) (packet b) := by
  have h := CosineDegree.sum (range b) (2 ^ b) (fun j => cosineMode (2 ^ (j + 1)))
    (fun j hj => CosineDegree.mode _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hj)))
  convert h using 1
  funext t
  unfold packet cosineMode
  push_cast
  exact sum_congr rfl (fun j _ => congrArg Real.cos (by ring))

private theorem shiftMean_add_at (M : ℕ) (f g : ℝ → ℝ) (t : ℝ) :
    shiftMean M (fun x => f x + g x) t = shiftMean M f t + shiftMean M g t := by
  simp only [shiftMean, sum_add_distrib, add_div]

private theorem shiftMean_scale_at (M : ℕ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftMean M (fun x => c * f x) t = c * shiftMean M f t := by
  simp only [shiftMean, ← mul_sum, mul_div_assoc]

private theorem CosineDegree.shiftMean_eq {D M : ℕ} {f : ℝ → ℝ} (hf : CosineDegree D f)
    (hM : D < M) (t u : ℝ) : shiftMean M f t = shiftMean M f u := by
  induction hf with
  | mode j hj =>
      have hpos : 0 < M := (Nat.zero_le D).trans_lt hM
      simp only [cosineMode, shiftMean_cos_mode hpos]
      by_cases h0 : j = 0
      · simp [h0]
      · have hnd : ¬ M ∣ j := fun h => (not_le_of_gt (hj.trans_lt hM))
          (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
        simp only [hnd, if_false]
  | add _ _ ihf ihg => rw [shiftMean_add_at, shiftMean_add_at, ihf, ihg]
  | scale _ _ ih => rw [shiftMean_scale_at, shiftMean_scale_at, ih]

private theorem integral_shiftMean_eq {M : ℕ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in (0 : ℝ)..1, shiftMean M f t) = ∫ t in (0 : ℝ)..1, f t := by
  have hI (a : ℕ) : IntervalIntegrable (fun t => f (t + (a : ℝ) / (M : ℝ))) volume 0 1 :=
    (hf.comp (continuous_id.add continuous_const)).intervalIntegrable ..
  have hT (a : ℕ) :
      (∫ t in (0 : ℝ)..1, f (t + (a : ℝ) / (M : ℝ))) = ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1 : ℝ) ((a : ℝ) / (M : ℝ))] using
      hp.intervalIntegral_add_eq ((a : ℝ) / (M : ℝ)) 0
  simp only [shiftMean, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum (fun a _ => hI a)]
  simp_rw [hT]
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- A translated mesh with more points than the eighth power's degree has
exact quadrature. For the model, take the odd part of the modulus. -/
theorem shiftMean_packet_eighth_eq_integral {b M : ℕ} (hM : 8 * 2 ^ b < M) (t : ℝ) :
    shiftMean M (fun x => packet b x ^ 8) t = ∫ x in (0 : ℝ)..1, packet b x ^ 8 := by
  let f (x : ℝ) := packet b x ^ 8
  have hf : Continuous f := by dsimp [f, packet]; fun_prop
  have hp : Function.Periodic f 1 := by
    intro x
    unfold f
    rw [show packet b (x + 1) = packet b x by
      simpa only [Int.cast_one] using packet_add_int b x 1]
  have heq : shiftMean M f = fun _ => shiftMean M f t :=
    funext (fun u => ((packet_degree b).pow 8).shiftMean_eq hM u t)
  have h := integral_shiftMean_eq (show 0 < M by omega) hf hp
  rw [heq] at h
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h

/-- The normalized eighth moment is bounded by a constant times `b⁻⁴`,
uniformly under a common translation of the finite mesh. -/
theorem shiftMean_packet_normalized_eighth_le {b M : ℕ} (hb : 0 < b)
    (hM : 8 * 2 ^ b < M) (t : ℝ) :
    shiftMean M (fun x => (packet b x / (b : ℝ)) ^ 8) t ≤
      (80640 * Real.exp (1 / 2)) / (b : ℝ) ^ 4 := by
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hfun : (fun x => (packet b x / (b : ℝ)) ^ 8) =
      fun x => ((b : ℝ) ^ 8)⁻¹ * packet b x ^ 8 := by
    funext x
    rw [div_pow, div_eq_inv_mul]
  rw [hfun, shiftMean_scale_at, shiftMean_packet_eighth_eq_integral hM]
  calc
    _ ≤ ((b : ℝ) ^ 8)⁻¹ * ((80640 * Real.exp (1 / 2)) * (b : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (integral_packet_eighth_le b hb)
        (inv_nonneg.mpr (pow_nonneg hbR.le 8))
    _ = _ := by field_simp [hbR.ne']

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.integral_packet_eighth_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.shiftMean_packet_normalized_eighth_le
