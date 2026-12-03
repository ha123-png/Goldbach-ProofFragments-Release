import SparseNearRootBandScale
import PacketCellScale
import LocalPacketDensity
import BandDensityScale

open Filter Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/- The adjacent-cell comparison follows the method of 
NearRootSharpPacket. The public half_tail_with_slack from 
ImprovedPacketTail supplies the stronger, transported exponential bound. -/

private theorem sparseNearRoot_integral_comp_dyadic (j : ℕ) {f : ℝ → ℝ}
    (hPer : Function.Periodic f 1)
    (hInt : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    (∫ t in (0 : ℝ)..1, f ((2 : ℝ) ^ j * t)) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_mul_left f (by positivity : (2 : ℝ) ^ j ≠ 0)]
  simp only [mul_zero, mul_one, smul_eq_mul]
  have h := hPer.intervalIntegral_add_zsmul_eq ((2 ^ j : ℕ) : ℤ) 0 hInt
  have hPower : (((2 ^ j : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ j := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  simp only [zero_add, zsmul_eq_mul, mul_one] at h
  rw [hPower] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ j ≠ 0), one_mul]

/-- At any common displacement, count actual selected grid points with a
high scaled packet. The grid is the original `q`-point grid, so the estimate
does not require coprimality with the dyadic scaling factor. -/
theorem sparseNearRoot_shifted_grid_count {q s j b : ℕ} (hq : 0 < q) (hbs : b ≤ s)
    (hScale : (2 : ℝ) ^ (b + j + 1) ≤ (q : ℝ)) (β : ℝ)
    (A : Finset ℕ) (hA : A ⊆ range q)
    (hPacket : ∀ a ∈ A,
      (s : ℝ) / 2 < packet s ((2 : ℝ) ^ j * ((a : ℝ) / q + β))) :
    (A.card : ℝ) ≤
      (q : ℝ) * (2 * Real.exp (26 / 5)) *
        (sparseNearRootRho ^ b * Real.exp ((13 / 40 : ℝ) * ((s : ℝ) - (b : ℝ)))) := by
  classical
  let x (a : ℕ) := (a : ℝ) / q + β
  let cutoff := (b : ℝ) / 2 - (((s : ℝ) - (b : ℝ)) / 2 + 8)
  let f (u : ℝ) : ℝ := if cutoff < packet b u then 1 else 0
  let F (t : ℝ) := f ((2 : ℝ) ^ j * t)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hStep (a : ℕ) : x (a + 1) = x a + 1 / q := by
    simp only [x, Nat.cast_add, Nat.cast_one, add_div]
    ring
  have hF0 (t : ℝ) : 0 ≤ F t := by dsimp only [F, f]; split <;> norm_num
  have hMeas : MeasurableSet {u : ℝ | cutoff < packet b u} :=
    (isOpen_lt continuous_const (by unfold packet; fun_prop)).measurableSet
  have hInt (u v : ℝ) : IntervalIntegrable f volume u v := by
    change IntervalIntegrable
      ({u : ℝ | cutoff < packet b u}.indicator fun _ => (1 : ℝ)) volume u v
    exact ⟨intervalIntegrable_const.1.indicator hMeas, intervalIntegrable_const.2.indicator hMeas⟩
  have hScaleMeas : MeasurableSet {t : ℝ | cutoff < packet b ((2 : ℝ) ^ j * t)} :=
    (isOpen_lt continuous_const (by unfold packet; fun_prop)).measurableSet
  have hFInt (u v : ℝ) : IntervalIntegrable F volume u v := by
    change IntervalIntegrable
      ({t : ℝ | cutoff < packet b ((2 : ℝ) ^ j * t)}.indicator fun _ => (1 : ℝ)) volume u v
    exact ⟨intervalIntegrable_const.1.indicator hScaleMeas,
      intervalIntegrable_const.2.indicator hScaleMeas⟩
  have hPer : Function.Periodic f 1 := by
    intro u
    have hu : packet b (u + 1) = packet b u := by
      simpa only [Int.cast_one] using packet_add_int b u 1
    simp only [f, hu]
  have hFPer : Function.Periodic F 1 := by
    intro t
    have ht := (hPer.nat_mul (2 ^ j)) ((2 : ℝ) ^ j * t)
    simpa only [F, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, mul_add] using ht
  have hScale' : 16 * (2 : ℝ) ^ (b + j) ≤ 8 * (q : ℝ) := by
    rw [pow_succ] at hScale
    linarith only [hScale]
  have hCell (a : ℕ) :
      (if a ∈ A then (1 : ℝ) else 0) / q ≤ ∫ t in x a..x (a + 1), F t := by
    have hab : x a ≤ x (a + 1) := by
      rw [hStep]
      exact le_add_of_nonneg_right (by positivity)
    have hPoint (t : ℝ) (ht : t ∈ Set.Icc (x a) (x (a + 1))) :
        (if a ∈ A then (1 : ℝ) else 0) ≤ F t := by
      by_cases ha : a ∈ A
      · have hDist : |x a - t| ≤ 1 / (q : ℝ) := by
          have hUpper := ht.2
          rw [hStep] at hUpper
          rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
          linarith only [hUpper]
        have hOsc : packet b ((2 : ℝ) ^ j * x a) - packet b ((2 : ℝ) ^ j * t) ≤ 8 := by
          calc
            _ ≤ |packet b ((2 : ℝ) ^ j * x a) - packet b ((2 : ℝ) ^ j * t)| := le_abs_self _
            _ ≤ 16 * (2 : ℝ) ^ b * |(2 : ℝ) ^ j * x a - (2 : ℝ) ^ j * t| :=
              packet_abs_sub_le _ _ _
            _ = (16 * (2 : ℝ) ^ (b + j)) * |x a - t| := by
              rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ j),
                pow_add]
              ring
            _ ≤ (8 * (q : ℝ)) * (1 / (q : ℝ)) :=
              mul_le_mul hScale' hDist (abs_nonneg _) (by positivity)
            _ = _ := by field_simp [hqR.ne']
        have hSplit := packet_prefix_tail b (s - b) ((2 : ℝ) ^ j * x a)
        rw [Nat.add_sub_of_le hbs] at hSplit
        have hTail := packet_le_length (s - b) ((2 : ℝ) ^ b * ((2 : ℝ) ^ j * x a))
        rw [Nat.cast_sub hbs] at hTail
        have hActive : cutoff < packet b ((2 : ℝ) ^ j * t) := by
          have hHigh := hPacket a ha
          change (s : ℝ) / 2 < packet s ((2 : ℝ) ^ j * x a) at hHigh
          dsimp only [cutoff]
          linarith only [hHigh, hOsc, hTail, hSplit]
        simp only [ite_eq_left ha, F, f, ite_eq_left hActive, le_rfl]
      · simpa only [ite_eq_right ha] using hF0 t
    have h := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (μ := volume) (c := if a ∈ A then (1 : ℝ) else 0))
      (hFInt _ _) hPoint
    rw [intervalIntegral.integral_const, hStep, add_sub_cancel_left, smul_eq_mul,
      mul_comm (1 / (q : ℝ)), ← div_eq_mul_one_div] at h
    simpa only [hStep] using h
  have hFold : (∑ a ∈ range q, ∫ t in x a..x (a + 1), F t) = ∫ t in (0 : ℝ)..1, F t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := q) (f := F)
      (fun _ _ => hFInt _ _)
    have h0 : x 0 = β := by simp [x]
    have h1 : x q = β + 1 := by dsimp only [x]; rw [div_self hqR.ne']; ring
    rw [h0, h1] at h
    exact h.trans (by simpa only [zero_add] using hFPer.intervalIntegral_add_eq β 0)
  have hTail := ImprovedPacketTail.half_tail_with_slack b (((s : ℝ) - (b : ℝ)) / 2 + 8)
  have hTail' : (∫ u in (0 : ℝ)..1, f u) ≤
      2 * Real.exp (26 / 5) *
        (sparseNearRootRho ^ b * Real.exp ((13 / 40 : ℝ) * ((s : ℝ) - (b : ℝ)))) := by
    change (∫ u in (0 : ℝ)..1, f u) ≤
      2 * Real.exp ((13 / 20 : ℝ) * (((s : ℝ) - (b : ℝ)) / 2 + 8)) *
        (3340081 / 4000000 : ℝ) ^ b at hTail
    calc
      _ ≤ _ := hTail
      _ ≤ 2 * Real.exp ((13 / 20 : ℝ) * (((s : ℝ) - (b : ℝ)) / 2 + 8)) *
          sparseNearRootRho ^ b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
          (by norm_num [sparseNearRootRho]) b) (by positivity)
      _ = _ := by
        rw [show (13 / 20 : ℝ) * (((s : ℝ) - (b : ℝ)) / 2 + 8) =
          26 / 5 + (13 / 40 : ℝ) * ((s : ℝ) - (b : ℝ)) by ring, Real.exp_add]
        ring
  have hCount : (∑ a ∈ range q, if a ∈ A then (1 : ℝ) else 0) = A.card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, inter_eq_right.mpr hA]
  have h := sum_le_sum (s := range q) fun a _ => hCell a
  rw [← sum_div, hCount, hFold] at h
  change (A.card : ℝ) / q ≤ (∫ t in (0 : ℝ)..1, f ((2 : ℝ) ^ j * t)) at h
  rw [sparseNearRoot_integral_comp_dyadic j hPer hInt] at h
  exact ((div_le_iff₀ hqR).mp (h.trans hTail')).trans_eq (by ring)

noncomputable def sparseNearRootGridConstant : ℝ :=
  2 * Real.exp (26 / 5) * Real.exp (211 / 140)

theorem sparseNearRootGridConstant_nonneg : 0 ≤ sparseNearRootGridConstant := by
  unfold sparseNearRootGridConstant
  positivity

private theorem eventually_sparseNearRoot_depth_le_log :
    ∀ᶠ n : ℕ in atTop, ∀ q j : ℕ,
      (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ) →
      (j : ℝ) ≤ 56 * Real.log (1 + Real.log (n : ℝ)) + 2 →
      j + 1 ≤ Nat.log 2 q := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hScale : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 hLog
  have hSlow := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 20,
    hScale.eventually hSlow] with n hn hLarge hSlow
  intro q j hq hj
  let l := Real.log (n : ℝ)
  let L := 1 + l
  let u := Nat.log 2 q
  have hl : 0 ≤ l := Real.log_natCast_nonneg n
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hLarge' : 20 ≤ l := hLarge
  change ‖Real.log L‖ ≤ (1 / 1000 : ℝ) * ‖id L‖ at hSlow
  rw [Real.norm_of_nonneg (Real.log_nonneg hL), id_eq,
    Real.norm_of_nonneg (zero_le_one.trans hL)] at hSlow
  have hqUpper : (q : ℝ) ≤ (2 : ℝ) ^ (u + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqLog := Real.log_le_log (Real.rpow_pos_of_pos hn0 (49 / 100 : ℝ)) (hq.trans hqUpper)
  rw [Real.log_rpow hn0, Real.log_pow, Nat.cast_add, Nat.cast_one] at hqLog
  have hBound : (49 / 100 : ℝ) * l ≤ (u : ℝ) + 1 := hqLog.trans
    (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9.le]))
  have h := (show (j : ℝ) + 1 ≤ (u : ℝ) by
    change (j : ℝ) ≤ 56 * Real.log L + 2 at hj
    dsimp only [L] at hSlow
    linarith only [hj, hSlow, hBound, hLarge'])
  exact_mod_cast h

/-- On the full near-root band, at every real shift, a selected half-high
scaled-packet row has cardinal at most `C q n^(-61/500) L^12`. Taking `j=0`
recovers the original frozen half-packet. The selection can also depend on
the true prime spectrum. -/
theorem eventually_sparseNearRoot_shifted_grid_count :
    ∀ᶠ n : ℕ in atTop, ∀ (q j : ℕ),
      (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ) → j ≤ length n →
      (j : ℝ) ≤ 56 * Real.log (1 + Real.log (n : ℝ)) + 2 →
      ∀ (β : ℝ) (A : Finset ℕ), A ⊆ range q →
        (∀ a ∈ A, ((length n - j : ℕ) : ℝ) / 2 <
          packet (length n - j) ((2 : ℝ) ^ j * ((a : ℝ) / q + β))) →
        (A.card : ℝ) ≤
          sparseNearRootGridConstant * (q : ℝ) * (n : ℝ) ^ (-(61 / 500) : ℝ) *
            (1 + Real.log (n : ℝ)) ^ 12 := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_sparseNearRoot_depth_le_log]
    with n hn hDepth
  intro q j hq hjk hj β A hA hφ
  let b := min (length n - j) (Nat.log 2 q - (j + 1))
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hq0 : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn0 _).trans_le hq)
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK := packet_length_log_bounds hn
  have hKupper : (length n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 / 2 := by
    linarith only [(le_div_iff₀ hLog2).mpr hK.1]
  have hKlower : Real.log (n : ℝ) / Real.log 2 / 2 - 1 ≤ (length n : ℝ) := by
    linarith only [(div_le_iff₀ hLog2).mpr hK.2]
  obtain ⟨hb, hLoss, hScale⟩ := sparseNearRoot_visible_block_bounds hn1 hq
    (hDepth q j hq hj) hjk hKlower hKupper
  have hGrid := sparseNearRoot_shifted_grid_count (b := b) hq0 (min_le_left _ _) hScale β A hA hφ
  have hTail := sparseNearRoot_late_tilt_le (Nat.one_le_cast.mpr hn1) hj hb hLoss
  calc
    _ ≤ _ := hGrid
    _ ≤ (q : ℝ) * (2 * Real.exp (26 / 5)) *
        (Real.exp (211 / 140) * (n : ℝ) ^ (-(61 / 500) : ℝ) * (1 + Real.log (n : ℝ)) ^ 12) :=
      mul_le_mul_of_nonneg_left hTail (by positivity)
    _ = _ := by unfold sparseNearRootGridConstant; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sparseNearRoot_shifted_grid_count
#print axioms Goldbach.PrivateResearch.eventually_sparseNearRoot_shifted_grid_count
