import BandDensityScale
import FejerPowerLeakage
import FejerSpectrumCover
import NearRootFejerSeparation
import PacketSubgaussian
import LongPrimeBlocks

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private theorem grid_integral_eq {d : ℕ} (hd : 0 < d) (α : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∑ a ∈ range d, ∫ t in (α + (a : ℝ)) / d..(α + ((a + 1 : ℕ) : ℝ)) / d, f t) =
      ∫ t in α / d..α / d + 1, f t := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have he : (α + (d : ℝ)) / d = α / d + 1 := by
    rw [add_div, div_self hdR.ne']
  simpa only [Nat.cast_zero, add_zero, he] using
    (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun a : ℕ => (α + (a : ℝ)) / d) (n := d) (f := f)
      (fun a _ => hf.intervalIntegrable _ _))

/-- A half-height packet forces its prefix over a threshold even when all
omitted cosines are replaced by one. -/
private theorem packet_prefix_leakage {m j : ℕ} (hj : j ≤ m) {t : ℝ}
    (ht : packet j t ≤ (j : ℝ) - (m : ℝ) / 2 - 2) :
    packet m t ≤ (m : ℝ) / 2 - 2 := by
  have hSplit := packet_prefix_tail j (m - j) t
  rw [Nat.add_sub_of_le hj] at hSplit
  have hTail := packet_le_length (m - j) ((2 : ℝ) ^ j * t)
  rw [Nat.cast_sub hj] at hTail
  linarith only [hSplit, hTail, ht]

/-- A pointwise leakage bound off the prefix superlevel set and bounded
oscillation on one grid cell give a uniform shifted sampling estimate. -/
theorem cofactor_grid_average_le_exp {d m j : ℕ} (hd : 0 < d)
    (hLip : 16 * (2 : ℝ) ^ j ≤ d) (α η : ℝ) {w : ℝ → ℝ}
    (hSmall : ∀ t, packet j t ≤ (j : ℝ) - (m : ℝ) / 2 - 2 → w t ≤ η)
    (hBound : ∀ t, w t ≤ 1) (hη : 0 ≤ η) :
    (∑ a ∈ range d, w ((α + (a : ℝ)) / d)) / d ≤
      η + Real.exp ((j : ℝ) / 5000 - ((j : ℝ) - (m : ℝ) / 2 - 3) / 50) := by
  let T : ℝ := (j : ℝ) - (m : ℝ) / 2 - 3
  let f (t : ℝ) := Real.exp (packet j t / 50 - T / 50)
  have hf : Continuous f := by unfold f packet; fun_prop
  have hfPer : Function.Periodic f 1 := by
    intro t
    have hh : packet j (t + 1) = packet j t := by
      simpa only [Int.cast_one] using packet_add_int j t 1
    simp [f, hh]
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let x (a : ℕ) : ℝ := (α + (a : ℝ)) / d
  have hstep (a : ℕ) : x (a + 1) = x a + 1 / d := by
    dsimp [x]
    push_cast
    rw [← add_assoc, add_div]
  have hcell (a : ℕ) : w (x a) / d ≤ η / d + ∫ t in x a..x (a + 1), f t := by
    have hEnds : x a ≤ x (a + 1) := by
      rw [hstep]
      exact le_add_of_nonneg_right (by positivity)
    have hcellPt (t : ℝ) (ht : t ∈ Set.Icc (x a) (x (a+1))) : w (x a) ≤ η + f t := by
      by_cases ha : packet j (x a) ≤ T + 1
      · exact (hSmall (x a) (by dsimp [T] at ha ⊢; linarith only [ha])).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · have htI := ht.2
        rw [hstep] at htI
        have hDist : |x a - t| ≤ 1 / (d : ℝ) := by
          rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
          linarith only [htI]
        have hOsc : packet j (x a) - packet j t ≤ 1 := calc
          _ ≤ |packet j (x a) - packet j t| := le_abs_self _
          _ ≤ 16 * (2 : ℝ)^j * |x a - t| := packet_abs_sub_le _ _ _
          _ ≤ (d : ℝ) * (1 / d) := mul_le_mul hLip hDist (abs_nonneg _) hdR.le
          _ = 1 := by rw [one_div, mul_inv_cancel₀ hdR.ne']
        have hT : 1 ≤ f t := by
          dsimp [f]
          exact Real.one_le_exp_iff.mpr (by linarith only [hOsc, not_le.mp ha])
        exact (hBound (x a)).trans (hT.trans (le_add_of_nonneg_left hη))
    have hi := intervalIntegral.integral_mono_on hEnds
      (intervalIntegrable_const (μ := volume) (c := w (x a)))
      ((continuous_const.add hf).intervalIntegrable (x a) (x (a + 1))) hcellPt
    change (∫ u in x a..x (a + 1), w (x a)) ≤ ∫ u in x a..x (a + 1), η + f u at hi
    rw [intervalIntegral.integral_add intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const, hstep, add_sub_cancel_left,
      smul_eq_mul, smul_eq_mul, mul_comm (1 / (d : ℝ)), mul_comm (1 / (d : ℝ)), ← div_eq_mul_one_div,
      ← div_eq_mul_one_div] at hi
    simpa only [hstep] using hi
  have hfold : (∑ a ∈ range d, ∫ t in x a..x (a + 1), f t) = ∫ t in (0 : ℝ)..1, f t := by
    rw [grid_integral_eq hd α hf]
    simpa only [zero_add] using hfPer.intervalIntegral_add_eq (α / d) 0
  have hI : (∫ t in (0 : ℝ)..1, f t) ≤
      Real.exp ((j : ℝ) / 5000 - T / 50) := by
    have hF : f = fun t => Real.exp (-(T / 50)) * Real.exp ((1 / 50 : ℝ) * packet j t) := by
      funext t
      dsimp only [f]; rw [← Real.exp_add]
      congr 1
      ring
    rw [hF, intervalIntegral.integral_const_mul]
    calc
      _ ≤ Real.exp (-(T / 50)) * Real.exp ((j : ℝ) * ((1 / 50 : ℝ)^2 / 2)) :=
        mul_le_mul_of_nonneg_left (packet_exp_integral_le _ _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  change (∑ a ∈ range d, w (x a)) / d ≤ _
  calc
    _ = ∑ a ∈ range d, w (x a) / d := by rw [sum_div]
    _ ≤ ∑ a ∈ range d, (η / d + ∫ t in x a..x (a + 1), f t) :=
      sum_le_sum (fun a _ => hcell a)
    _ = η + (∫ t in (0 : ℝ)..1, f t) := by
      rw [sum_add_distrib, hfold, sum_const, card_range, nsmul_eq_mul,
        mul_comm (d : ℝ), div_mul_cancel₀ _ hdR.ne']
    _ ≤ _ := add_le_add le_rfl hI

/-- The short-factor size restricts the usable prefix, which contains
strictly more than half of the packet at the lower end of the range. -/
private theorem cofactor_prefix_scale {n d : ℕ} (hn : 4 ≤ n)
    (h32 : (32 : ℝ) ≤ (n : ℝ) ^ (13 / 50 : ℝ))
    (hGrow : 1200 * Real.log 2 ≤ Real.log n)
    (hdLower : (n : ℝ) ^ (13 / 50 : ℝ) ≤ d) (hdUpper : (d : ℝ) ≤ (n : ℝ) ^ (19 / 40 : ℝ)) :
    let j := Nat.log 2 d - 5
    j ≤ length n ∧ (51 / 100 : ℝ) * (length n : ℝ) ≤ (j : ℝ) ∧ 16 * (2 : ℝ) ^ j ≤ d := by
  let j := Nat.log 2 d - 5
  let m := length n
  have hd32 : 32 ≤ d := by exact_mod_cast h32.trans hdLower
  have hd : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL5 : 5 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) (by simpa only using hd32)
  have hLog : j + 5 = Nat.log 2 d := Nat.sub_add_cancel hL5
  have hLogSucc : j + 6 = (Nat.log 2 d).succ := by omega
  have hD₁ : (2 : ℝ) ^ (j + 5) ≤ (d : ℝ) := by
    rw [hLog]
    exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have hD₂ : (d : ℝ) ≤ (2 : ℝ) ^ (j + 6) := by
    rw [hLogSucc]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
  have hJ₁ : ((j : ℝ) + 5) * Real.log 2 ≤ (19 / 40 : ℝ) * Real.log n := by
    have h := Real.log_le_log (show 0 < (2 : ℝ) ^ (j + 5) by positivity) (hD₁.trans hdUpper)
    simpa [Real.log_pow, Real.log_rpow hnR, mul_comm] using h
  have hJ₂ : (13 / 50 : ℝ) * Real.log n ≤ ((j : ℝ) + 6) * Real.log 2 := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hnR _) (hdLower.trans hD₂)
    simpa [Real.log_pow, Real.log_rpow hnR, mul_comm] using h
  have hMlog := packet_length_log_bounds hn
  have hUpperR : (j : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log 2 := by
    have hC := mul_le_mul_of_nonneg_left hMlog.2 (show (0 : ℝ) ≤ 19 / 40 by norm_num)
    have hM₀ : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hL.le
    change (19 / 40 : ℝ) * Real.log n ≤ (19 / 40 : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2) at hC
    nlinarith only [hC, hJ₁, hM₀, hL.le]
  have hLowerR : ((51 / 100 : ℝ) * (m : ℝ)) * Real.log 2 ≤ (j : ℝ) * Real.log 2 := by
    have hC := mul_le_mul_of_nonneg_left hMlog.1 (show (0 : ℝ) ≤ 51 / 200 by norm_num)
    change (51 / 200 : ℝ) * (2 * (m : ℝ) * Real.log 2) ≤ (51 / 200 : ℝ) * Real.log n at hC
    nlinarith only [hC, hJ₂, hGrow]
  have hLip : 16 * (2 : ℝ) ^ j ≤ d := calc
    _ ≤ (2 : ℝ) ^ (j + 5) := by rw [pow_add]; norm_num; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
    _ ≤ _ := hD₁
  exact ⟨Nat.cast_le.mp (le_of_mul_le_mul_right hUpperR hL),
    le_of_mul_le_mul_right hLowerR hL, hLip⟩

/-- The actual power-64 packet weight has a power-saving mean on every
translated grid with short-factor denominator in the indicated range. -/
theorem eventually_cofactor_fejer_grid_average_le :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        ∀ d : ℕ, (n : ℝ) ^ (13 / 50 : ℝ) ≤ d → (d : ℝ) ≤ (n : ℝ) ^ (19 / 40 : ℝ) →
          ∀ α : ℝ, (∑ a ∈ range d, shiftedFejerPowerSum M J 64 ((α + (a : ℝ)) / d)) / d ≤
            (n : ℝ) ^ (-(1 / 80000) : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogGrow := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1200 * Real.log 2)
  have h32 := ((tendsto_rpow_atTop (show (0 : ℝ) < 13 / 50 by norm_num)).comp hNat).eventually_ge_atTop 32
  let C := Real.exp (1201 / 20000 : ℝ)
  have hGrow := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 80000 by norm_num)).comp hNat).eventually_ge_atTop (1 + C)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hLogGrow, h32, hGrow,
    eventually_shiftedFejerPow64_packet_leakage] with n hn hLog hN32 hNGrow hLeak
  intro M m H J hJ hH hClose d hdLower hdUpper α
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd : 0 < d := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hnR _).trans_le hdLower)
  let j := Nat.log 2 d - 5
  obtain ⟨hj, hJLower, hLip⟩ := cofactor_prefix_scale hn hN32 hLog hdLower hdUpper
  let w := shiftedFejerPowerSum M J 64
  have hw (t : ℝ) : w t ≤ 1 :=
    (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).2.trans
      (normalizedFejer_grid_partial_nonneg_le_one (packetFejerMesh_pos n) J hJ t).2
  have hSmall (t : ℝ) (ht : packet j t ≤ (j : ℝ) - (m : ℝ) / 2 - 2) :
      w t ≤ (n : ℝ) ^ (-(1 / 10) : ℝ) :=
    hLeak H J hJ hH hClose t (packet_prefix_leakage hj ht)
  have hRaw := cofactor_grid_average_le_exp hd hLip α _ hSmall hw (Real.rpow_nonneg hnR.le _)
  have hExp : (j : ℝ) / 5000 - ((j : ℝ) - (m : ℝ) / 2 - 3) / 50 ≤
      1201 / 20000 + Real.log n * (-(1 / 40000) : ℝ) := by
    have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hm₀ : 0 ≤ 2 * (m : ℝ) + 2 := by positivity
    have hmLog : Real.log n ≤ 2 * (m : ℝ) + 2 := by
      apply (packet_length_log_bounds hn).2.trans
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left h₂ hm₀)
    change (51 / 100 : ℝ) * (m : ℝ) ≤ (j : ℝ) at hJLower
    linarith only [hmLog, hJLower, Nat.cast_nonneg (α := ℝ) m]
  change (∑ a ∈ range d, w ((α + (a : ℝ)) / d)) / d ≤ _
  calc
    _ ≤ (n : ℝ) ^ (-(1 / 10) : ℝ) +
        Real.exp ((j : ℝ) / 5000 - ((j : ℝ) - (m : ℝ) / 2 - 3) / 50) := hRaw
    _ ≤ (n : ℝ) ^ (-(1 / 40000) : ℝ) +
        Real.exp (1201 / 20000 + Real.log n * (-(1 / 40000) : ℝ)) :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (Real.exp_le_exp.mpr hExp)
    _ = (1 + C) * (n : ℝ) ^ (-(1 / 40000) : ℝ) := by
      rw [Real.exp_add, ← Real.rpow_def_of_pos hnR]
      dsimp [C]
      ring
    _ ≤ (n : ℝ) ^ (1 / 80000 : ℝ) * (n : ℝ) ^ (-(1 / 40000) : ℝ) :=
      mul_le_mul_of_nonneg_right hNGrow (Real.rpow_nonneg hnR.le _)
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num

/-- Averaging the weight on every shifted grid controls the weighted
energy of any nonnegative function of period one grid step. -/
theorem weighted_periodic_integral_le_of_grid_average {d : ℕ} (hd : 0 < d) {w F : ℝ → ℝ}
    (hw : Continuous w) (hF : Continuous F) (hF₀ : ∀ x, 0 ≤ F x)
    (hPer : Function.Periodic F (1 / (d : ℝ))) {δ : ℝ}
    (hAvg : ∀ α : ℝ, (∑ a ∈ range d, w ((α + (a : ℝ)) / d)) / d ≤ δ) :
    (∫ t in (0 : ℝ)..1, w t * F t) ≤ δ * (∫ t in (0 : ℝ)..1, F t) := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let T : ℝ := 1 / (d : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hFull : (∫ t in (0 : ℝ)..1, F t) = (d : ℝ) * ∫ t in (0 : ℝ)..T, F t := by
    have h := hPer.intervalIntegral_add_zsmul_eq (d : ℤ) 0
      (fun x y => hF.intervalIntegrable x y)
    simpa only [T, zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one_div, div_self hdR.ne'] using h
  have hCell (a : ℕ) :
      (∫ t in (a : ℝ) / d..((a + 1 : ℕ) : ℝ) / d, w t * F t) =
        ∫ t in (0 : ℝ)..T, w (t + (a : ℝ) / d) * F t := by
    have hEnds : T + (a : ℝ) / d = ((a + 1 : ℕ) : ℝ) / d := by
      rw [Nat.cast_add, Nat.cast_one, add_div, add_comm]
    have hPerA (t : ℝ) : F (t + (a : ℝ) / d) = F t := by
      simpa only [nsmul_eq_mul, mul_one_div] using hPer.nsmul a t
    have h := intervalIntegral.integral_comp_add_right
      (a := (0 : ℝ)) (b := T) (f := fun t => w t * F t) ((a : ℝ) / d)
    simpa only [zero_add, hEnds, hPerA] using h.symm
  have hFold : (∫ t in (0 : ℝ)..1, w t * F t) =
      ∫ t in (0 : ℝ)..T, (∑ a ∈ range d, w (t + (a : ℝ) / d)) * F t := by
    have h := grid_integral_eq hd 0 (hw.mul hF)
    calc
      _ = ∑ a ∈ range d, ∫ t in (a : ℝ) / d..((a + 1 : ℕ) : ℝ) / d, w t * F t := by
        simpa only [zero_div, zero_add, Pi.mul_apply] using h.symm
      _ = ∑ a ∈ range d, ∫ t in (0 : ℝ)..T, w (t + (a : ℝ) / d) * F t :=
        sum_congr rfl (fun a _ => hCell a)
      _ = _ := by
        simp only [Finset.sum_mul]
        symm
        exact intervalIntegral.integral_finsetSum (fun i _ =>
          ((hw.comp (continuous_id.add continuous_const)).mul hF).intervalIntegrable 0 T)
  have hAvg' (t : ℝ) : ∑ a ∈ range d, w (t + (a : ℝ) / d) ≤ δ * (d : ℝ) := by
    have h := (div_le_iff₀ hdR).mp (hAvg (t * d))
    simpa only [add_div, mul_div_cancel_right₀ _ hdR.ne'] using h
  have hCont : Continuous fun t : ℝ => ∑ a ∈ range d, w (t + (a : ℝ) / d) := by
    fun_prop
  rw [hFold, hFull, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hT ((hCont.mul hF).intervalIntegrable 0 T)
    ((continuous_const.mul hF).intervalIntegrable 0 T)
    (fun t _ => mul_le_mul_of_nonneg_right (hAvg' t) (hF₀ t))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.cofactor_grid_average_le_exp
#print axioms Goldbach.PrivateResearch.eventually_cofactor_fejer_grid_average_le
#print axioms Goldbach.PrivateResearch.weighted_periodic_integral_le_of_grid_average
