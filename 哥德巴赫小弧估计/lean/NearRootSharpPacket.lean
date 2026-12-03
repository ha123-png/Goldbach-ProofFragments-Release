import OddFactorPrimitiveDensity
import PacketSubgaussian
import BandDensityScale

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private theorem shifted_packet_prefix_grid_le {q m j : ℕ} (hq : 0 < q) (hj : j ≤ m)
    (hscale : 16*(2:ℝ)^j ≤ q) (β : ℝ) (w : ℝ → ℝ) (hw : ∀ t, w t ≤ 1)
    (hlow : ∀ t, packet m t ≤ (m:ℝ)/2-2 → w t ≤ 0) :
    (∑ a ∈ range q, w ((a:ℝ)/q+β))/q ≤ Real.exp ((m:ℝ)/4-3*(j:ℝ)/8+3/2) := by
  let x (a : ℕ) := (a:ℝ)/q+β
  let T := (j:ℝ)-(m:ℝ)/2-3
  let f (t : ℝ) := Real.exp ((packet j t-T)/2)
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hf : Continuous f := by dsimp [f,packet]; fun_prop
  have hPer : Function.Periodic f 1 := by
    intro t
    have h := packet_add_int j t 1
    simp only [Int.cast_one] at h
    simp only [f,h]
  have hStep (a : ℕ) : x (a+1) = x a+1/q := by
    simp only [x,Nat.cast_add,Nat.cast_one,add_div]
    ring
  have hCell (a : ℕ) : w (x a)/q ≤ ∫ t in x a..x (a+1), f t := by
    have hab : x a ≤ x (a+1) := by
      rw [hStep]
      exact le_add_of_nonneg_right (by positivity)
    have hPt (t : ℝ) (ht : t ∈ Set.Icc (x a) (x (a+1))) : w (x a) ≤ f t := by
      by_cases ha : packet j (x a) ≤ T+1
      · have hTail := packet_le_length (m-j) ((2:ℝ)^j*x a)
        have hSplit := packet_prefix_tail j (m-j) (x a)
        rw [Nat.add_sub_of_le hj] at hSplit
        rw [Nat.cast_sub hj] at hTail
        have h := hlow (x a) (by dsimp only [T] at ha; linarith only [ha,hTail,hSplit])
        exact h.trans (Real.exp_pos _).le
      · have hDist : |x a-t| ≤ 1/q := by
          have h := ht.2
          rw [hStep] at h
          rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
          linarith only [h]
        have hOsc : packet j (x a)-packet j t ≤ 1 := calc
          _ ≤ |packet j (x a)-packet j t| := le_abs_self _
          _ ≤ 16*(2:ℝ)^j*|x a-t| := packet_abs_sub_le _ _ _
          _ ≤ (q:ℝ)*(1/q) := mul_le_mul hscale hDist (abs_nonneg _) hqR.le
          _ = 1 := by field_simp
        have hOne : 1 ≤ f t := by
          change 1 ≤ Real.exp ((packet j t-T)/2)
          exact Real.one_le_exp_iff.mpr (by linarith only [hOsc,not_le.mp ha])
        exact (hw (x a)).trans hOne
    have hi := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (μ:=volume) (c:=w (x a))) (hf.intervalIntegrable _ _) hPt
    rw [intervalIntegral.integral_const,hStep,add_sub_cancel_left,smul_eq_mul,mul_comm (1/(q:ℝ)),
      ← div_eq_mul_one_div] at hi
    convert hi using 1
    rw [hStep]
  have hFold : (∑ a ∈ range q, ∫ t in x a..x (a+1), f t) = ∫ t in (0:ℝ)..1, f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=x) (n:=q) (f:=f)
      (fun a _ => hf.intervalIntegrable _ _)
    have h0 : x 0 = β := by simp [x]
    have h1 : x q = β+1 := by dsimp [x]; rw [div_self hqR.ne']; ring
    rw [h0,h1] at h
    exact h.trans (by simpa only [zero_add] using hPer.intervalIntegral_add_eq β 0)
  have hI : (∫ t in (0:ℝ)..1, f t) ≤ Real.exp ((m:ℝ)/4-3*(j:ℝ)/8+3/2) := by
    have he : f = fun t => Real.exp (-T/2)*Real.exp ((1/2:ℝ)*packet j t) := by
      funext t
      dsimp [f]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he,intervalIntegral.integral_const_mul]
    calc
      _ ≤ Real.exp (-T/2)*Real.exp ((j:ℝ)*((1/2:ℝ)^2/2)) :=
        mul_le_mul_of_nonneg_left (packet_exp_integral_le _ _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [T]; ring
  change (∑ a ∈ range q, w (x a))/q ≤ _
  rw [sum_div]
  exact (sum_le_sum (fun a _ => hCell a)).trans (hFold.trans_le hI)

/-- The near-root grid supports a prefix of at least 96 percent of the packet.
Using the half-tilt yields a much larger power saving on the whole grid. -/
theorem eventually_near_root_full_grid_density_le :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (n:ℝ)^(49/100:ℝ) ≤ (q:ℝ) →
      ∀ (β : ℝ) (w : ℝ → ℝ), (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) →
      (∑ a ∈ range q, w ((a:ℝ)/q+β))/q ≤ (n:ℝ)^(-(3/40):ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (500:ℝ)
  have h16 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/100)).comp hNat).eventually_ge_atTop (16:ℝ)
  filter_upwards [eventually_ge_atTop (4:ℕ),hLog,h16] with n hn hnLog hn16
  change (500:ℝ) ≤ Real.log (n:ℝ) at hnLog
  intro q hq β w hw hlow
  let m := length n
  let D := Nat.log 2 q
  let j := min m (D-4)
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq16 : 16 ≤ q := by exact_mod_cast (hn16.trans hq)
  have hq0 : 0 < q := by omega
  have hD4 : 4 ≤ D := Nat.le_log_of_pow_le (by decide) (by simpa using hq16)
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb₁ : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9.le]
  have hM := packet_length_log_bounds hn
  change 2*(m:ℝ)*Real.log 2 ≤ Real.log (n:ℝ) ∧
    Real.log (n:ℝ) ≤ (2*(m:ℝ)+2)*Real.log 2 at hM
  have hMupper : Real.log (n:ℝ) ≤ (2*(m:ℝ)+2)*(7/10) :=
    hM.2.trans (mul_le_mul_of_nonneg_left hb₁ (by positivity))
  have hqD : (q:ℝ) ≤ (2:ℝ)^(D+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) q).le
  have hqLog : (49/100:ℝ)*Real.log (n:ℝ) ≤ ((D:ℝ)+1)*Real.log 2 := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hnR _) (hq.trans hqD)
    simpa only [Real.log_rpow hnR,Real.log_pow,Nat.cast_add,Nat.cast_one] using h
  have hDlow : (98/100:ℝ)*(m:ℝ) ≤ (D:ℝ)+1 := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith only [mul_le_mul_of_nonneg_left hM.1 (show (0:ℝ)≤49/100 by norm_num), hqLog]
  have hJlow : (96/100:ℝ)*(m:ℝ) ≤ (j:ℝ) := by
    dsimp only [j]
    rw [Nat.cast_min,Nat.cast_sub hD4]
    push_cast
    exact le_min (by linarith only [Nat.cast_nonneg (α:=ℝ) m]) (by linarith only [hDlow,hMupper,hnLog])
  have hjD : 4+j ≤ D := by have hh : j ≤ D-4 := min_le_right _ _; omega
  have hscale : 16*(2:ℝ)^j ≤ q := calc
    _ = (2:ℝ)^(4+j) := by rw [pow_add]; norm_num
    _ ≤ (2:ℝ)^D := pow_le_pow_right₀ (by norm_num) hjD
    _ ≤ _ := by exact_mod_cast Nat.pow_log_le_self 2 hq0.ne'
  apply (shifted_packet_prefix_grid_le hq0 (min_le_left _ _) hscale β w hw hlow).trans
  rw [Real.rpow_def_of_pos hnR,Real.exp_le_exp]
  change (m:ℝ)/4-3*(j:ℝ)/8+3/2 ≤ Real.log (n:ℝ)*(-(3/40):ℝ)
  linarith only [hJlow,hMupper,hnLog]

/-- At the same scale, the selected primitive fraction saves at least
seven hundredths of a power, uniformly in the displacement. -/
theorem eventually_near_root_primitive_density_sharp :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (n:ℝ)^(49/100:ℝ) ≤ (q:ℝ) → q ≤ n →
      ∀ A : Finset ℕ, A ⊆ range q → ∀ (β : ℝ) (w : ℝ → ℝ),
        (∀ t, 0 ≤ w t) → (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) →
      (∑ a ∈ A, w ((a:ℝ)/q+β))/(q.totient:ℝ) ≤ (n:ℝ)^(-(7/100):ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hNat.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/200 by norm_num)).bound
    (show (0:ℝ)<1/4 by norm_num))
  have h4 := ((tendsto_rpow_atTop (show (0:ℝ)<1/200 by norm_num)).comp hNat).eventually_ge_atTop (4:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hLog,h4,eventually_near_root_full_grid_density_le]
    with n hn hSlow hLarge hGrid
  change (4:ℝ) ≤ (n:ℝ)^(1/200:ℝ) at hLarge
  intro q hq hqn A hA β w hw₀ hw₁ hlow
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hqR : 0 < (q:ℝ) := (Real.rpow_pos_of_pos hnR _).trans_le hq
  have hq0 : 0 < q := Nat.cast_pos.mp hqR
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  have hPow : (2:ℝ)^(Nat.log 2 q) ≤ q := by exact_mod_cast Nat.pow_log_le_self 2 hq0.ne'
  have hQlog := (Real.log_le_log (by positivity) hPow).trans (Real.log_le_log hqR (Nat.cast_le.mpr hqn))
  rw [Real.log_pow] at hQlog
  have hRatio : (q:ℝ)/(q.totient:ℝ) ≤ 2*(1+Real.log (n:ℝ)) := by
    apply (totient_ratio_le_one_add_natLog hq0).trans
    nlinarith only [hQlog, mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 q))
      (show 0 ≤ Real.log 2-1/2 by linarith only [Real.log_two_gt_d9.le])]
  have hSlow' : ‖Real.log (n:ℝ)‖ ≤ 1/4*‖(n:ℝ)^(1/200:ℝ)‖ := hSlow
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg (by positivity)] at hSlow'
  have hPower : 2*(1+Real.log (n:ℝ)) ≤ (n:ℝ)^(1/200:ℝ) := by linarith only [hSlow',hLarge]
  have hW : (∑ a ∈ A, w ((a:ℝ)/q+β)) ≤ (q:ℝ)*(n:ℝ)^(-(3/40):ℝ) := by
    have h := (div_le_iff₀ hqR).mp (hGrid q hq β w hw₁ hlow)
    exact (sum_le_sum_of_subset_of_nonneg hA (fun a _ _ => hw₀ _)).trans
      (by simpa only [mul_comm] using h)
  calc
    _ ≤ ((q:ℝ)*(n:ℝ)^(-(3/40):ℝ))/(q.totient:ℝ) := div_le_div_of_nonneg_right hW hφ.le
    _ = ((q:ℝ)/(q.totient:ℝ))*(n:ℝ)^(-(3/40):ℝ) := by ring
    _ ≤ (n:ℝ)^(1/200:ℝ)*(n:ℝ)^(-(3/40):ℝ) :=
      mul_le_mul_of_nonneg_right (hRatio.trans hPower) (by positivity)
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_near_root_full_grid_density_le
#print axioms Goldbach.PrivateResearch.eventually_near_root_primitive_density_sharp
