import SieveBandIntersections
import BandDensityScale
import NearRootFejerSeparation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter

namespace Goldbach.PrivateResearch

private theorem quotient_gap_lt_frequency_sub {R b c k l : ℕ} (hR : 0 < R)
    (hk : k / R = b) (hl : l / R = c) (hbc : b + 2 ≤ c) :
    (R : ℤ) < (l : ℤ) - (k : ℤ) := by
  have hkHi : k < (b + 1) * R :=
    (Nat.div_lt_iff_lt_mul hR).mp (hk.trans_lt (Nat.lt_succ_self b))
  have hlLo : c * R ≤ l := by
    rw [← hl]
    exact Nat.div_mul_le_self l R
  have hGap : k + R < l := calc
    _ < (b + 1) * R + R := Nat.add_lt_add_right hkHi R
    _ = (b + 2) * R := by ring
    _ ≤ c * R := Nat.mul_le_mul_right R hbc
    _ ≤ l := hlLo
  have hGapZ : (k : ℤ) + (R : ℤ) < (l : ℤ) := by exact_mod_cast hGap
  omega

/-- Nonadjacent product-frequency bands are strictly more than one band
width apart, including both endpoints of the discrete lag range. -/
theorem jointSupport_lag_gt_radius_of_band_gap {n R p r b c k l : ℕ} (hR : 0 < R)
    (hk : k ∈ jointSupport n p R b) (hl : l ∈ jointSupport n r R c)
    (hBand : 1 < |(b : ℤ) - (c : ℤ)|) : (R : ℤ) < |(k : ℤ) - (l : ℤ)| := by
  have hkDiv : k / R = b := (Finset.mem_filter.mp hk).2
  have hlDiv : l / R = c := (Finset.mem_filter.mp hl).2
  have hOrder : b + 2 ≤ c ∨ c + 2 ≤ b := by
    by_contra! h
    exact (not_le_of_gt hBand) (abs_le.mpr ⟨by omega, by omega⟩)
  rcases hOrder with hbc | hcb
  · rw [abs_sub_comm]
    exact (quotient_gap_lt_frequency_sub hR hkDiv hlDiv hbc).trans_le (le_abs_self _)
  · exact (quotient_gap_lt_frequency_sub hR hlDiv hkDiv hcb).trans_le (le_abs_self _)

/-- The factor 64 in the Fejér bandwidth is absorbed by the gap between
the mesh exponent `0.51` and the lag exponent `0.52`. -/
theorem eventually_packetFejer_bandwidth_le_rpow :
    ∀ᶠ n : ℕ in atTop, 64 * ((packetFejerMesh n : ℝ) - 1) ≤ (n : ℝ) ^ (13 / 25 : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp hNat).eventually_ge_atTop 64
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow] with n hn h64
  change (64 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) at h64
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFloor : (⌊(n : ℝ) ^ (51 / 100 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn₀.le _)
  have hMesh : (packetFejerMesh n : ℝ) - 1 ≤ (n : ℝ) ^ (51 / 100 : ℝ) := by
    simpa only [packetFejerMesh, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hFloor
  calc
    _ ≤ 64 * (n : ℝ) ^ (51 / 100 : ℝ) := mul_le_mul_of_nonneg_left hMesh (by norm_num)
    _ ≤ (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (51 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right h64 (Real.rpow_nonneg hn₀.le _)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

/-- Frequency pairs in nonadjacent bands that survive the Fejér truncation
have absolute lag in the stated middle range. -/
theorem eventually_jointSupport_fejer_middle_lag_range :
    ∀ᶠ n : ℕ in atTop, ∀ p r b c k l : ℕ,
      k ∈ jointSupport n p (packetBandRadius n) b → l ∈ jointSupport n r (packetBandRadius n) c →
      1 < |(b : ℤ) - (c : ℤ)| → |(k : ℤ) - (l : ℤ)| ≤ 64 * ((packetFejerMesh n : ℤ) - 1) →
      (n : ℝ) ^ (23 / 100 : ℝ) < ((|(k : ℤ) - (l : ℤ)| : ℤ) : ℝ) ∧
        ((|(k : ℤ) - (l : ℤ)| : ℤ) : ℝ) ≤ (n : ℝ) ^ (13 / 25 : ℝ) := by
  filter_upwards [eventually_packet_band_radius_scale, eventually_packetFejer_bandwidth_le_rpow]
    with n hRadius hBandwidth
  intro p r b c k l hk hl hBand hCut
  have hR : 0 < packetBandRadius n := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hLow : (packetBandRadius n : ℝ) < ((|(k : ℤ) - (l : ℤ)| : ℤ) : ℝ) := by
    exact_mod_cast jointSupport_lag_gt_radius_of_band_gap hR hk hl hBand
  have hHigh : ((|(k : ℤ) - (l : ℤ)| : ℤ) : ℝ) ≤ 64 * ((packetFejerMesh n : ℝ) - 1) := by
    exact_mod_cast hCut
  exact ⟨hRadius.1.trans_lt hLow, hHigh.trans hBandwidth⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.jointSupport_lag_gt_radius_of_band_gap
#print axioms Goldbach.PrivateResearch.eventually_packetFejer_bandwidth_le_rpow
#print axioms Goldbach.PrivateResearch.eventually_jointSupport_fejer_middle_lag_range
