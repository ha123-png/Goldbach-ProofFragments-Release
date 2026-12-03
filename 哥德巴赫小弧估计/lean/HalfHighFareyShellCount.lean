import FareyThinArcSampling
import PacketCellScale
import BandDensityScale
import SparseNearRootBandScale

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private theorem halfHigh_farey_packet_power_le {n : ℕ} (hn : 4 ≤ n) :
    (3340081 / 4000000 : ℝ) ^ length n ≤
      Real.exp 1 * (n : ℝ) ^ (-(13 / 100) : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRho : 0 < sparseNearRootRho := by norm_num [sparseNearRootRho]
  have hLogTwo : Real.log (2 : ℝ) ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hLog := (packet_length_log_bounds hn).2
  have hRate := mul_le_mul_of_nonneg_left sparseNearRoot_log_rho_bounds.2
    (show 0 ≤ (length n : ℝ) from Nat.cast_nonneg _)
  have hExp : (length n : ℝ) * Real.log sparseNearRootRho ≤
      1 + Real.log (n : ℝ) * (-(13 / 100) : ℝ) := by
    nlinarith only [hLog, hRate, hLogTwo]
  calc
    _ ≤ sparseNearRootRho ^ length n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num [sparseNearRootRho]) _
    _ = Real.exp ((length n : ℝ) * Real.log sparseNearRootRho) := by
      rw [Real.exp_nat_mul, Real.exp_log hRho]
    _ ≤ Real.exp (1 + Real.log (n : ℝ) * (-(13 / 100) : ℝ)) := Real.exp_le_exp.mpr hExp
    _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hnR]

/-- Count reduced representatives with denominator at most `H` in a relaxed
half-high packet. The pairs store the denominator first and the numerator second. -/
theorem halfHigh_farey_card_le_of_packet {n H : ℕ} (hn : 4 ≤ n)
    (hH : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (slack : ℝ) (S : Finset (ℕ × ℕ))
    (hReduced : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ H ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    (hPacket : ∀ z ∈ S,
      (length n : ℝ) / 2 - slack < packet (length n) ((z.2 : ℝ) / z.1)) :
    (S.card : ℝ) ≤ 2 * Real.exp (1 + (13 / 20 : ℝ) * (slack + 16)) *
      (H : ℝ) ^ 2 * (n : ℝ) ^ (-(13 / 100) : ℝ) := by
  classical
  let c (z : ℕ × ℕ) : ℝ := (z.2 : ℝ) / z.1
  let δ : ℝ := 1 / (H : ℝ) ^ 2
  let cell (z : ℕ × ℕ) : Set ℝ := Set.Ioc (c z) (c z + δ)
  let W := relaxedHalfPacketWindow (length n) (slack + 16)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHpos : (0 : ℝ) < H := (Real.rpow_pos_of_pos hnR _).trans_le hH
  have hHone : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr (Nat.cast_pos.mp hHpos)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hScale : Real.sqrt (n : ℝ) ≤ (H : ℝ) ^ 2 := by
    calc
      _ = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hH 2
  have hLip : (2 : ℝ) ^ length n ≤ (H : ℝ) ^ 2 :=
    (Real.le_sqrt_of_sq_le (packet_length_bounds hn).1).trans hScale
  have hCell (z : ℕ × ℕ) (hz : z ∈ S) : cell z ⊆ W := by
    obtain ⟨hq, hqH, ha, _⟩ := hReduced z hz
    have hqR : (0 : ℝ) < z.1 := Nat.cast_pos.mpr hq
    have hc : 0 ≤ c z := by dsimp [c]; positivity
    have hqSq : (z.1 : ℝ) ≤ (H : ℝ) ^ 2 := by
      have hh : (H : ℝ) ≤ (H : ℝ) ^ 2 := by
        simpa only [pow_one] using pow_le_pow_right₀ hHone (show 1 ≤ (2 : ℕ) by decide)
      exact (Nat.cast_le.mpr hqH).trans hh
    have hδq : δ ≤ 1 / (z.1 : ℝ) := one_div_le_one_div_of_le hqR hqSq
    have hcRight : c z + 1 / (z.1 : ℝ) ≤ 1 := by
      have haR : (z.2 : ℝ) + 1 ≤ z.1 := by exact_mod_cast (show z.2 + 1 ≤ z.1 by omega)
      dsimp only [c]
      rw [← add_div]
      exact (div_le_one hqR).mpr haR
    intro t ht
    obtain ⟨htL, htR⟩ := ht
    have hDist : |c z - t| ≤ δ := by rw [abs_of_neg (sub_neg.mpr htL)]; linarith only [htR]
    have hOsc : packet (length n) (c z) - packet (length n) t ≤ 16 := by
      calc
        _ ≤ |packet (length n) (c z) - packet (length n) t| := le_abs_self _
        _ ≤ 16 * (2 : ℝ) ^ length n * |c z - t| := packet_abs_sub_le _ _ _
        _ ≤ 16 * (H : ℝ) ^ 2 * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLip (by norm_num)) hDist (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [δ]; field_simp
    have hCenter := hPacket z hz
    change (length n : ℝ) / 2 - slack < packet (length n) (c z) at hCenter
    have hRight : c z + δ ≤ 1 := by linarith only [hδq, hcRight]
    refine ⟨⟨hc.trans_lt htL, htR.trans hRight⟩, ?_⟩
    change (length n : ℝ) / 2 - (slack + 16) < packet (length n) t
    linarith only [hOsc, hCenter]
  have hDisj : Set.PairwiseDisjoint (S : Set (ℕ × ℕ)) cell := by
    intro z hz w hw hzw
    have hzS : z ∈ S := hz
    have hwS : w ∈ S := hw
    obtain ⟨hz1, hzH, hz2, hzc⟩ := hReduced z hzS
    obtain ⟨hw1, hwH, hw2, hwc⟩ := hReduced w hwS
    have hne : z.1 ≠ w.1 ∨ z.2 ≠ w.2 := by
      by_contra! h
      exact hzw (Prod.ext h.1 h.2)
    have hSep : δ ≤ |c z - c w| := by
      have h := shifted_farey_spacing (mem_Icc.mpr ⟨hz1, hzH⟩) (mem_Icc.mpr ⟨hw1, hwH⟩)
        (mem_filter.mpr ⟨mem_range.mpr hz2, hzc⟩) (mem_filter.mpr ⟨mem_range.mpr hw2, hwc⟩)
        hne 0 0
      simpa only [δ, c, add_zero, Int.cast_zero, sub_zero] using h
    refine Set.disjoint_left.2 ?_
    intro t htz htw
    obtain ⟨hzL, hzR⟩ := htz
    obtain ⟨hwL, hwR⟩ := htw
    exact (not_lt_of_ge hSep) (abs_lt.mpr ⟨by linarith only [hzR, hwL], by linarith only [hwR, hzL]⟩)
  have hUnion : (⋃ z ∈ S, cell z) ⊆ W := by
    intro t ht
    obtain ⟨z, hz, ht⟩ := Set.mem_iUnion₂.mp ht
    exact hCell z hz ht
  have hWfinite : volume W ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne
      (measure_mono (show W ⊆ Set.Ioc (0 : ℝ) 1 from Set.inter_subset_left))
  have hMass : volume.real (⋃ z ∈ S, cell z) = (S.card : ℝ) * δ := by
    rw [measureReal_biUnion_finset hDisj (fun _ _ => measurableSet_Ioc)
      (fun _ _ => measure_Ioc_lt_top.ne)]
    have hWidth (z : ℕ × ℕ) : volume.real (cell z) = δ := by
      dsimp only [cell]
      rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hδ.le)]
      ring
    simp only [hWidth, sum_const, nsmul_eq_mul]
  have hCount : (S.card : ℝ) * δ ≤
      (2 * Real.exp ((13 / 20 : ℝ) * (slack + 16))) *
        (Real.exp 1 * (n : ℝ) ^ (-(13 / 100) : ℝ)) := by
    rw [← hMass]
    calc
      _ ≤ volume.real W := measureReal_mono hUnion hWfinite
      _ ≤ 2 * Real.exp ((13 / 20 : ℝ) * (slack + 16)) *
          (3340081 / 4000000 : ℝ) ^ length n := relaxedHalfPacket_measure_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (halfHigh_farey_packet_power_le hn) (by positivity)
  calc
    _ ≤ ((2 * Real.exp ((13 / 20 : ℝ) * (slack + 16))) *
        (Real.exp 1 * (n : ℝ) ^ (-(13 / 100) : ℝ))) / δ := (le_div_iff₀ hδ).mpr hCount
    _ = _ := by
      rw [show Real.exp (1 + (13 / 20 : ℝ) * (slack + 16)) =
        Real.exp 1 * Real.exp ((13 / 20 : ℝ) * (slack + 16)) from Real.exp_add _ _]
      dsimp only [δ]
      rw [div_div_eq_mul_div, div_one]
      ring

/-- Count all reduced centers of denominator at most `H` whose distance from
some point of the half-high packet is at most `1 / sqrt n`. -/
theorem halfHigh_farey_card_le_of_near_halfHigh {n H : ℕ} (hn : 4 ≤ n)
    (hH : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (S : Finset (ℕ × ℕ))
    (hReduced : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ H ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    (hNear : ∀ z ∈ S, ∃ t : ℝ, |t - (z.2 : ℝ) / z.1| ≤ 1 / Real.sqrt (n : ℝ) ∧
      (length n : ℝ) / 2 < packet (length n) t) :
    (S.card : ℝ) ≤ 2 * Real.exp (109 / 5) * (H : ℝ) ^ 2 *
      (n : ℝ) ^ (-(13 / 100) : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hScale : (2 : ℝ) ^ length n ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (packet_length_bounds hn).1
  have h := halfHigh_farey_card_le_of_packet hn hH 16 S hReduced (by
    intro z hz
    obtain ⟨t, hDist, hHigh⟩ := hNear z hz
    have hOsc : packet (length n) t - packet (length n) ((z.2 : ℝ) / z.1) ≤ 16 := by
      calc
        _ ≤ |packet (length n) t - packet (length n) ((z.2 : ℝ) / z.1)| := le_abs_self _
        _ ≤ 16 * (2 : ℝ) ^ length n * |t - (z.2 : ℝ) / z.1| := packet_abs_sub_le _ _ _
        _ ≤ (16 * Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hScale (by norm_num)) hDist (abs_nonneg _) (by positivity)
        _ = _ := by field_simp [(Real.sqrt_pos.2 hnR).ne']
    linarith only [hHigh, hOsc])
  convert h using 1
  norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.halfHigh_farey_card_le_of_packet
#print axioms Goldbach.PrivateResearch.halfHigh_farey_card_le_of_near_halfHigh
