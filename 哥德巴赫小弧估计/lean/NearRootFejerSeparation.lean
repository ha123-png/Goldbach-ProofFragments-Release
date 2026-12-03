import PacketSamplingScale
import NearRootVaughanTypeI
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter

namespace Goldbach.PrivateResearch

noncomputable def packetFejerMesh (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (51 / 100 : ℝ)⌋₊ + 1

theorem packetFejerMesh_pos (n : ℕ) : 0 < packetFejerMesh n := Nat.succ_pos _

theorem rpow_lt_packetFejerMesh (n : ℕ) :
    (n : ℝ) ^ (51 / 100 : ℝ) < (packetFejerMesh n : ℝ) := by
  simpa only [packetFejerMesh, Nat.cast_add, Nat.cast_one] using
    Nat.lt_floor_add_one ((n : ℝ) ^ (51 / 100 : ℝ))

/-- The mesh resolves the packet, and its 64th Fejér power stays below the long-prime cutoff. -/
theorem eventually_packetFejerMesh_scale :
    ∀ᶠ n : ℕ in atTop,
      16 * (2 : ℝ) ^ ImprovedPacketTail.length n ≤ (packetFejerMesh n : ℝ) ∧
      64 * ((packetFejerMesh n : ℝ) - 1) < (n : ℝ) ^ (21 / 40 : ℝ) ∧
      (packetFejerMesh n : ℝ) ≤ 2 * (n : ℝ) ^ (51 / 100 : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp hNat).eventually_ge_atTop 65
  filter_upwards [eventually_ge_atTop (4 : ℕ), hLarge] with n hn hGrow
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hFloor : (⌊(n : ℝ) ^ (51 / 100 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) :=
    Nat.floor_le (by positivity)
  have hPacket : (2 : ℝ) ^ ImprovedPacketTail.length n ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (packet_length_bounds hn).1
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 16 * Real.sqrt n := mul_le_mul_of_nonneg_left hPacket (by norm_num)
      _ ≤ (n : ℝ) ^ (1 / 100 : ℝ) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right ((by norm_num : (16 : ℝ) ≤ 65).trans hGrow) (by positivity)
      _ = (n : ℝ) ^ (51 / 100 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]
        norm_num
      _ ≤ _ := (rpow_lt_packetFejerMesh n).le
  · have h64 : (64 : ℝ) < (n : ℝ) ^ (3 / 200 : ℝ) :=
      ((by norm_num : (64 : ℝ) < 65).trans_le hGrow).trans_le
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
    have hSub : (packetFejerMesh n : ℝ) - 1 = (⌊(n : ℝ) ^ (51 / 100 : ℝ)⌋₊ : ℝ) := by
      simp only [packetFejerMesh, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [hSub]
    calc
      _ ≤ 64 * (n : ℝ) ^ (51 / 100 : ℝ) := mul_le_mul_of_nonneg_left hFloor (by norm_num)
      _ < (n : ℝ) ^ (3 / 200 : ℝ) * (n : ℝ) ^ (51 / 100 : ℝ) :=
        mul_lt_mul_of_pos_right h64 (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  · simp only [packetFejerMesh, Nat.cast_add, Nat.cast_one]
    have hOne : 1 ≤ (n : ℝ) ^ (51 / 100 : ℝ) := Real.one_le_rpow hn₁ (by norm_num)
    linarith only [hFloor, hOne]

/-- A reduced fraction is separated from every fraction with a smaller positive denominator. -/
theorem reduced_fraction_gap_of_lt_denominator {a q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.Coprime q) (hrq : r < q) (b : ℤ) :
    1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
  have hDet : (a : ℤ) * (r : ℤ) - b * (q : ℤ) ≠ 0 := by
    intro h
    have hDvdInt : (q : ℤ) ∣ (r : ℤ) := ha.isCoprime.symm.dvd_of_dvd_mul_left
      ⟨b, (sub_eq_zero.mp h).trans (mul_comm b (q : ℤ))⟩
    have hDvd : q ∣ r := Int.natCast_dvd_natCast.mp hDvdInt
    exact (not_le_of_gt hrq) (Nat.le_of_dvd hr hDvd)
  have hAbs : (1 : ℝ) ≤ |(a : ℝ) * r - (b : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hDet
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [div_sub_div _ _ hqR.ne' hrR.ne', mul_comm (q : ℝ) (b : ℝ), abs_div,
    abs_of_pos (mul_pos hqR hrR)]
  exact div_le_div_of_nonneg_right hAbs (mul_pos hqR hrR).le

/-- The gap holds uniformly over every integer lift of the mesh point. -/
theorem fejer_grid_separation_of_rational_bounds {a q r : ℕ} {b z k : ℤ} {s x t c : ℝ}
    (hq : 0 < q) (hr : 0 < r) (ha : a.Coprime q) (hrq : r < q)
    (hqS : (q : ℝ) ≤ s) (hrS : 4 * (r : ℝ) ≤ s)
    (hx : |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * s))
    (hc : |x - (c + (z : ℝ))| ≤ 1 / (4 * (r : ℝ) * s))
    (ht : |t - (b : ℝ) / r| ≤ 1 / (4 * (r : ℝ) * s)) :
    1 / (4 * (r : ℝ) * s) ≤ |t - (c + (k : ℝ))| := by
  let b' : ℤ := b + (z - k) * (r : ℤ)
  let y := t + (z : ℝ) - (k : ℝ)
  let D := 1 / (4 * ((q : ℝ) * r))
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hB' : (b' : ℝ) / r = (b : ℝ) / r + ((z : ℝ) - (k : ℝ)) := by
    dsimp only [b']
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hrR.ne']
  have hY : |y - (b' : ℝ) / r| = |t - (b : ℝ) / r| := by
    rw [hB']
    apply congrArg abs
    dsimp only [y]
    ring
  have hGap : |(c + (z : ℝ)) - y| = |t - (c + (k : ℝ))| := by
    rw [abs_sub_comm (c + (z : ℝ)) y]
    apply congrArg abs
    dsimp only [y]
    ring
  have hD : 1 / (4 * (r : ℝ) * s) ≤ D := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ = (4 * (r : ℝ)) * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hqS (by positivity)
  have hDx : 1 / ((q : ℝ) * s) ≤ D := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ = (q : ℝ) * (4 * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrS hqR.le
  have hFour : 1 / ((q : ℝ) * r) = 4 * D := by
    dsimp only [D]
    field_simp [hqR.ne', hrR.ne']
  have hTri : |(a : ℝ) / q - (b' : ℝ) / r| ≤
      |(a : ℝ) / q - x| + |x - (c + (z : ℝ))| + |t - (c + (k : ℝ))| + |t - (b : ℝ) / r| := by
    have h₁ := abs_sub_le ((a : ℝ) / q) x ((b' : ℝ) / r)
    have h₂ := abs_sub_le x (c + (z : ℝ)) ((b' : ℝ) / r)
    have h₃ := abs_sub_le (c + (z : ℝ)) y ((b' : ℝ) / r)
    rw [hGap, hY] at h₃
    linarith only [h₁, h₂, h₃]
  have hXA : |(a : ℝ) / q - x| ≤ D := by rw [abs_sub_comm]; exact hx.trans hDx
  have hBound := (reduced_fraction_gap_of_lt_denominator hq hr ha hrq b').trans hTri
  exact hD.trans (by linarith only [hBound, hFour, hXA, hc.trans hD, ht.trans hD])

/-- Near-root points select centers separated from narrow arcs about every
denominator at most `n ^ 0.002`, uniformly over the lifts of the centers. -/
theorem eventually_nearRoot_fejer_grid_separation :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ),
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
        |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) →
      ∀ (r : ℕ) (b : ℤ) (t : ℝ), 0 < r → (r : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) →
        |t - (b : ℝ) / r| ≤ 1 / (4 * (r : ℝ) * Real.sqrt n) →
        ∀ j ∈ J, ∀ k : ℤ, 1 / (4 * (r : ℝ) * Real.sqrt n) ≤
          |t - ((j : ℝ) / (packetFejerMesh n : ℝ) + (k : ℝ))| := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 125)).comp hNat).eventually_ge_atTop 4
  have hLog := eventually_logScale_le_rpow (ε := 1 / 1000) (a := 1) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hLarge, hLog] with n hn hGrow hLogN
  intro H J hNear hBack r b t hr hSmall ht j hj k
  obtain ⟨x, hx, z, hCenter⟩ := hBack j hj
  obtain ⟨a, q, hq, hLo, hHi, ha, hArc⟩ := hNear x hx
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 < L := by dsimp only [L]; linarith [Real.log_nonneg hn₁.le]
  have hLN : L ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by simpa only [one_mul] using hLogN
  have hFour : 4 * (r : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := calc
    _ ≤ (n : ℝ) ^ (1 / 125 : ℝ) * (n : ℝ) ^ (1 / 500 : ℝ) :=
      mul_le_mul hGrow hSmall (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hPowerRoot : (n : ℝ) ^ (1 / 100 : ℝ) < Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hn₁ (by norm_num)
  have hRL : (r : ℝ) * L ^ 8 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := calc
    _ ≤ (n : ℝ) ^ (1 / 500 : ℝ) * ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (8 : ℕ) :=
      mul_le_mul hSmall (pow_le_pow_left₀ hL.le hLN 8) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]; norm_num
  have hrq : r < q := Nat.cast_lt.mp
    (((lt_div_iff₀ (pow_pos hL 8)).mpr (hRL.trans_lt hPowerRoot)).trans_le hLo)
  have hMesh : 4 * (r : ℝ) * Real.sqrt n ≤ (packetFejerMesh n : ℝ) := calc
    _ ≤ (n : ℝ) ^ (1 / 100 : ℝ) * Real.sqrt n := mul_le_mul_of_nonneg_right hFour (by positivity)
    _ = (n : ℝ) ^ (51 / 100 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]; norm_num
    _ ≤ _ := (rpow_lt_packetFejerMesh n).le
  have hCenter' := hCenter.trans (one_div_le_one_div_of_le
    (by positivity : 0 < 4 * (r : ℝ) * Real.sqrt n) hMesh)
  exact fejer_grid_separation_of_rational_bounds hq hr ha hrq hHi (hFour.trans hPowerRoot.le)
    hArc hCenter' ht

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_packetFejerMesh_scale
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_fejer_grid_separation
