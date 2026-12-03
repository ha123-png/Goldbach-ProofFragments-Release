import FejerFiniteSpectrum
import PacketCellScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset OAI.Problem337

namespace Goldbach.PrivateResearch

open ImprovedPacketTail

/-- Away from every integer, the normalized kernel is bounded by its
geometric-sum envelope. -/
theorem normalizedFejer_le_of_integerDistance {M : ℕ} (hM : 0 < M) {d x : ℝ}
    (hd : 0 < d) (hDist : d ≤ RealPhase.integerDistance x) :
    normalizedFejer M x ≤ (1 / (2*(M : ℝ)*d))^2 := by
  have hDistPos := hd.trans_le hDist
  have hMreal : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hEnv : RealPhase.envelope M x ≤ 1/(2*d) := by
    rw [RealPhase.envelope, ite_eq_right hDistPos.ne']
    exact (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hDist (by norm_num)))
  have hSum := (RealPhase.norm_sum_phase_le_envelope x M).trans hEnv
  have hForm : (1/(2*d)) / (M : ℝ) = 1/(2*(M : ℝ)*d) := by
    rw [div_div]
    ring
  have hNorm := div_le_div_of_nonneg_right hSum hMreal.le
  rw [hForm] at hNorm
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hMreal.le) hNorm 2

/-- A point separated by at least `d` from every translate has a uniform
power-kernel tail bound. -/
theorem shiftedFejerPowerSum_le_of_integerDistance {M : ℕ} (hM : 0 < M)
    {J : Finset ℕ} (hJ : J ⊆ range M) (r : ℕ) {d t : ℝ} (hd : 0 < d)
    (hDist : ∀ j ∈ J, d ≤ RealPhase.integerDistance (t-(j : ℝ)/(M : ℝ))) :
    shiftedFejerPowerSum M J r t ≤ (M : ℝ)*(1/(2*(M : ℝ)*d))^(2*r) := by
  unfold shiftedFejerPowerSum
  have hCard : (J.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.card_le_card hJ).trans_eq (Finset.card_range M)
  calc
    _ ≤ ∑ _j ∈ J, (1/(2*(M : ℝ)*d))^(2*r) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [pow_mul]
      exact pow_le_pow_left₀ (normalizedFejer_nonneg M _)
        (normalizedFejer_le_of_integerDistance hM hd (hDist j hj)) r
    _ = (J.card : ℝ)*(1/(2*(M : ℝ)*d))^(2*r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)

private theorem packet_add_int (m : ℕ) (t : ℝ) (z : ℤ) :
    packet m (t+(z : ℝ)) = packet m t := by
  unfold packet
  apply Finset.sum_congr rfl
  intro j _
  have h : 2*Real.pi*(2 : ℝ)^(j+1)*(t+(z : ℝ)) =
      2*Real.pi*(2 : ℝ)^(j+1)*t + (((2 : ℤ)^(j+1)*z : ℤ) : ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [h, Real.cos_add_int_mul_two_pi]

/-- A low point is separated modulo one from any center near a high point. -/
theorem packet_far_integerDistance {m M : ℕ}
    (hScale : 16*(2 : ℝ)^m ≤ (M : ℝ)) {x t c : ℝ} {z : ℤ}
    (hx : (m : ℝ)/2 < packet m x) (ht : packet m t ≤ (m : ℝ)/2-2)
    (hClose : |x-(c+(z : ℝ))| ≤ 1/(M : ℝ)) :
    1/(16*(2 : ℝ)^m) ≤ RealPhase.integerDistance (t-c) := by
  let L : ℝ := 16*(2 : ℝ)^m
  let z0 : ℤ := round (t-c)
  let y : ℝ := x-(z : ℝ)+(z0 : ℝ)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hGrid : 1/(M : ℝ) ≤ 1/L := one_div_le_one_div_of_le hL hScale
  have hPacket : packet m y = packet m x := by
    have hy : y = x+((z0-z : ℤ) : ℝ) := by
      dsimp only [y]
      push_cast
      ring
    rw [hy, packet_add_int]
  have hyDist : |y-(c+(z0 : ℝ))| ≤ 1/(M : ℝ) := by
    have h : y-(c+(z0 : ℝ)) = x-(c+(z : ℝ)) := by dsimp only [y]; ring
    rw [h]
    exact hClose
  have htDist : |t-(c+(z0 : ℝ))| = RealPhase.integerDistance (t-c) := by
    change |t-(c+(z0 : ℝ))| = |t-c-(z0 : ℝ)|
    congr 1
    ring
  by_contra! hNear
  have htSmall : |c+(z0 : ℝ)-t| < 1/L := by
    rw [abs_sub_comm, htDist]
    exact hNear
  have hDist : |y-t| < 2/L := calc
    _ ≤ |y-(c+(z0 : ℝ))| + |c+(z0 : ℝ)-t| := abs_sub_le _ _ _
    _ < 1/(M : ℝ) + 1/L := add_lt_add_of_le_of_lt hyDist htSmall
    _ ≤ 1/L + 1/L := add_le_add hGrid le_rfl
    _ = _ := by rw [← add_div]; norm_num
  have hOsc : |packet m y-packet m t| < 2 := by
    apply (packet_abs_sub_le m y t).trans_lt
    exact (by simpa only [L, mul_comm] using (lt_div_iff₀ hL).mp hDist)
  linarith only [hPacket, hx, ht, hOsc, le_abs_self (packet m y-packet m t)]

/-- At the mesh of size `floor(n^0.51)+1`, the power-64 packet weight is
negligible at every point more than two raw units below threshold. -/
theorem eventually_shiftedFejerPow64_packet_leakage :
    ∀ᶠ n : ℕ in atTop,
      let M := ⌊(n : ℝ)^(51/100 : ℝ)⌋₊ + 1
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ)/2 < packet m x) →
        (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x-((j : ℝ)/(M : ℝ)+(z : ℝ))| ≤ 1/(M : ℝ)) →
        ∀ t : ℝ, packet m t ≤ (m : ℝ)/2-2 →
          shiftedFejerPowerSum M J 64 t ≤ (n : ℝ)^(-(1/10) : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hG₁ := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/100 by norm_num)).comp hNat)
  have hG₂ := ((tendsto_rpow_atTop (show (0 : ℝ) < 67/100 by norm_num)).comp hNat)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hG₁.eventually_ge_atTop 16,
    hG₂.eventually_ge_atTop (2*(8 : ℝ)^128)] with n hn hGrow₁ hGrow₂
  intro M m H J hJ hH hNear t ht
  have hM : 0 < M := by change 0 < ⌊(n : ℝ)^(51/100 : ℝ)⌋₊ + 1; omega
  have hMreal : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hx := zero_lt_one.trans_le hx1
  have hOnePow : (1 : ℝ) ≤ (n : ℝ)^(51/100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hMeshLower : (n : ℝ)^(51/100 : ℝ) ≤ (M : ℝ) := by
    change (n : ℝ)^(51/100 : ℝ) ≤ ((⌊(n : ℝ)^(51/100 : ℝ)⌋₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hMeshUpper : (M : ℝ) ≤ 2*(n : ℝ)^(51/100 : ℝ) := by
    change ((⌊(n : ℝ)^(51/100 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one]
    have hFloor := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (51/100 : ℝ))
    linarith only [hFloor, hOnePow]
  have hRoot : (2 : ℝ)^m ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (packet_length_bounds hn).1
  have hScale : 16*(2 : ℝ)^m ≤ (M : ℝ) := calc
    _ ≤ 16*Real.sqrt n := mul_le_mul_of_nonneg_left hRoot (by norm_num)
    _ ≤ (n : ℝ)^(1/100 : ℝ)*Real.sqrt n :=
      mul_le_mul_of_nonneg_right hGrow₁ (Real.sqrt_nonneg _)
    _ = (n : ℝ)^(51/100 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      norm_num
    _ ≤ _ := hMeshLower
  let d : ℝ := 1/(16*(2 : ℝ)^m)
  have hL : 0 < 16*(2 : ℝ)^m := by positivity
  have hd : 0 < d := one_div_pos.mpr hL
  have hDist (j : ℕ) (hj : j ∈ J) :
      d ≤ RealPhase.integerDistance (t-(j : ℝ)/(M : ℝ)) := by
    obtain ⟨x,hxH,z,hClose⟩ := hNear j hj
    exact packet_far_integerDistance hScale (hH x hxH) ht hClose
  have hBase : 1/(2*(M : ℝ)*d) ≤ 8*(n : ℝ)^(-(1/100) : ℝ) := calc
    _ = (8*(2 : ℝ)^m)/(M : ℝ) := by
      dsimp only [d]
      field_simp [hMreal.ne', hL.ne']
      ring
    _ ≤ (8*Real.sqrt n)/(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot (by norm_num)) hMreal.le
    _ ≤ (8*Real.sqrt n)/(n : ℝ)^(51/100 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hMeshLower
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
      norm_num
  calc
    _ ≤ (M : ℝ)*(1/(2*(M : ℝ)*d))^128 :=
      shiftedFejerPowerSum_le_of_integerDistance hM hJ 64 hd hDist
    _ ≤ (2*(n : ℝ)^(51/100 : ℝ))*(8*(n : ℝ)^(-(1/100) : ℝ))^128 :=
      mul_le_mul hMeshUpper (pow_le_pow_left₀ (by positivity) hBase _) (by positivity) (by positivity)
    _ = (2*(8 : ℝ)^128)*(n : ℝ)^(-(77/100) : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      calc
        _ = (2*(8 : ℝ)^128)*((n : ℝ)^(51/100 : ℝ)*(n : ℝ)^((-(1/100) : ℝ)*(128 : ℕ))) := by
          exact mul_mul_mul_comm _ _ _ _
        _ = _ := by
          rw [← Real.rpow_add hx,
            show (51/100 : ℝ) + (-(1/100) : ℝ)*(128 : ℕ) = -(77/100) by norm_num]
    _ ≤ (n : ℝ)^(67/100 : ℝ)*(n : ℝ)^(-(77/100) : ℝ) :=
      mul_le_mul_of_nonneg_right hGrow₂ (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shiftedFejerPowerSum_le_of_integerDistance
#print axioms Goldbach.PrivateResearch.eventually_shiftedFejerPow64_packet_leakage
