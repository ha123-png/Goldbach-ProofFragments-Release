import NearRootFejerSeparation
import FejerPowerLeakage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset OAI.Problem337

namespace Goldbach.PrivateResearch

/-- Near-root centers force power-kernel leakage to be small throughout every
narrow arc about a denominator at most `n^(1/500)`. -/
theorem eventually_nearRoot_fejerPow64_small_rational_le :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ Finset.range (packetFejerMesh n) →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
        |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) →
      ∀ (r : ℕ) (b : ℤ) (t : ℝ), 0 < r → (r : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) →
        |t - (b : ℝ) / r| ≤ 1 / (4 * (r : ℝ) * Real.sqrt n) →
        shiftedFejerPowerSum (packetFejerMesh n) J 64 t ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 500)).comp hNat).eventually_ge_atTop
    (2 * (2 : ℝ) ^ 128)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nearRoot_fejer_grid_separation,
    eventually_packetFejerMesh_scale, hGrow] with n hn hSeparate hScale hnGrow
  intro H J hJ hNear hBack r b t hr hSmall ht
  let M := packetFejerMesh n
  let d : ℝ := 1 / (4 * (r : ℝ) * Real.sqrt n)
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM : 0 < M := packetFejerMesh_pos n
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hx
  have hd : 0 < d := by dsimp only [d]; positivity
  have hDistance (j : ℕ) (hj : j ∈ J) : d ≤ RealPhase.integerDistance (t - (j : ℝ) / M) := by
    let k : ℤ := round (t - (j : ℝ) / M)
    have h := hSeparate H J hNear hBack r b t hr hSmall ht j hj k
    change d ≤ |t - (j : ℝ) / M - (k : ℝ)|
    rw [show t - (j : ℝ) / M - (k : ℝ) = t - ((j : ℝ) / M + (k : ℝ)) by ring]
    exact h
  have hBase : 1 / (2 * (M : ℝ) * d) ≤ 2 * (n : ℝ) ^ (-(1 / 125) : ℝ) := calc
    _ = (2 * (r : ℝ) * Real.sqrt n) / (M : ℝ) := by
      dsimp only [d]
      field_simp [hm.ne', hrR.ne', hs.ne']
      ring
    _ ≤ (2 * (n : ℝ) ^ (1 / 500 : ℝ) * Real.sqrt n) / (M : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by norm_num)) hs.le) hm.le
    _ ≤ (2 * (n : ℝ) ^ (1 / 500 : ℝ) * Real.sqrt n) / (n : ℝ) ^ (51 / 100 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _)
        (rpow_lt_packetFejerMesh n).le
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hx, mul_div_assoc, ← Real.rpow_sub hx]
      norm_num
  change (2 * (2 : ℝ) ^ 128) ≤ (n : ℝ) ^ (7 / 500 : ℝ) at hnGrow
  calc
    _ ≤ (M : ℝ) * (1 / (2 * (M : ℝ) * d)) ^ 128 :=
      shiftedFejerPowerSum_le_of_integerDistance hM hJ 64 hd hDistance
    _ ≤ (2 * (n : ℝ) ^ (51 / 100 : ℝ)) * (2 * (n : ℝ) ^ (-(1 / 125) : ℝ)) ^ 128 :=
      mul_le_mul hScale.2.2 (pow_le_pow_left₀ (by positivity) hBase _) (by positivity) (by positivity)
    _ = (2 * (2 : ℝ) ^ 128) * (n : ℝ) ^ (-(257 / 500) : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      calc
        _ = (2 * (2 : ℝ) ^ 128) *
            ((n : ℝ) ^ (51 / 100 : ℝ) * (n : ℝ) ^ ((-(1 / 125) : ℝ) * (128 : ℕ))) :=
          mul_mul_mul_comm _ _ _ _
        _ = _ := by rw [← Real.rpow_add hx]; norm_num
    _ ≤ (n : ℝ) ^ (7 / 500 : ℝ) * (n : ℝ) ^ (-(257 / 500) : ℝ) :=
      mul_le_mul_of_nonneg_right hnGrow (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_fejerPow64_small_rational_le
