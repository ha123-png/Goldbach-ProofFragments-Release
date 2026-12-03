import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch

private theorem halfHighFareyLayer_factorization {x : ℝ} (hx : 0 < x) (u v σ C : ℝ) :
    2 * (x ^ σ)^2 * (x ^ v / x) *
        (x ^ (1 / 4 : ℝ) + 2 * C * x ^ (-(13 / 100) : ℝ) * x ^ u) =
      (2 * x ^ (2 * σ + v - 7 / 4) + 4 * C * x ^ (2 * σ + u + v - 213 / 100)) * x := by
  have hσ : (x ^ σ)^2 = x ^ (2 * σ) := by
    rw [pow_two, ← Real.rpow_add hx, two_mul]
  have hFirst : x ^ (2 * σ) * x ^ (v - 1) * x ^ (1 / 4 : ℝ) =
      x ^ (2 * σ + v - 7 / 4) * x := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have hSecond : x ^ (2 * σ) * x ^ (v - 1) * x ^ (-(13 / 100) : ℝ) * x ^ u =
      x ^ (2 * σ + u + v - 213 / 100) * x := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add_one hx.ne']
    congr 1
    ring
  rw [hσ, ← Real.rpow_sub_one hx.ne']
  calc
    _ = 2 * (x ^ (2 * σ) * x ^ (v - 1) * x ^ (1 / 4 : ℝ)) +
        4 * C * (x ^ (2 * σ) * x ^ (v - 1) * x ^ (-(13 / 100) : ℝ) * x ^ u) := by ring
    _ = _ := by rw [hFirst, hSecond]; ring

/-- Both terms in the Farey-layer budget are sublinear under the two strict
exponent inequalities. -/
theorem eventually_halfHighFareyLayer_bound {u v σ C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hFirst : 2 * σ + v < 7 / 4)
    (hSecond : 2 * σ + u + v < 213 / 100) :
    ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) ^ σ)^2 * ((n : ℝ) ^ v / (n : ℝ)) *
          ((n : ℝ) ^ (1 / 4 : ℝ) + 2 * C * (n : ℝ) ^ (-(13 / 100) : ℝ) * (n : ℝ) ^ u) ≤
        ε * (n : ℝ) := by
  let e₁ := 2 * σ + v - 7 / 4
  let e₂ := 2 * σ + u + v - 213 / 100
  let η := ε / (2 + 4 * C)
  have hd : 0 < 2 + 4 * C := by linarith only [hC]
  have hη : 0 < η := div_pos hε hd
  have hTendsto (e : ℝ) (he : e < 0) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop (𝓝 0) := by
    have hReal : Tendsto (fun x : ℝ => x ^ e) atTop (𝓝 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr he)
    exact hReal.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (hTendsto e₁ (sub_neg.mpr hFirst)).eventually_lt_const hη,
    (hTendsto e₂ (sub_neg.mpr hSecond)).eventually_lt_const hη] with n hn h₁ h₂
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [halfHighFareyLayer_factorization hnR u v σ C]
  apply mul_le_mul_of_nonneg_right _ hnR.le
  calc
    2 * (n : ℝ) ^ e₁ + 4 * C * (n : ℝ) ^ e₂ ≤ 2 * η + 4 * C * η :=
      add_le_add (mul_le_mul_of_nonneg_left h₁.le (by norm_num))
        (mul_le_mul_of_nonneg_left h₂.le (by positivity))
    _ = ε := by
      dsimp [η]
      field_simp [hd.ne']

/-- When both exponents are at most `w`, the layer has an explicit power bound. -/
theorem halfHighFareyLayer_power_bound {x C u v σ w : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C)
    (hA : 2 * σ + v - 3 / 4 ≤ w) (hB : 2 * σ + u + v - 113 / 100 ≤ w) :
    2 * (x ^ σ)^2 * (x ^ v / x) *
        (x ^ (1 / 4 : ℝ) + 2 * C * x ^ (-(13 / 100) : ℝ) * x ^ u) ≤
      (2 + 4 * C) * x ^ w := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rw [halfHighFareyLayer_factorization hx₀ u v σ C]
  have hMonA : x ^ (2 * σ + v - 7 / 4) ≤ x ^ (w - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hA])
  have hMonB : x ^ (2 * σ + u + v - 213 / 100) ≤ x ^ (w - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hB])
  calc
    _ ≤ (2 * x ^ (w - 1) + 4 * C * x ^ (w - 1)) * x :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hMonA (by norm_num))
        (mul_le_mul_of_nonneg_left hMonB (by positivity))) hx₀.le
    _ = (2 + 4 * C) * (x ^ (w - 1) * x) := by ring
    _ = _ := by rw [← Real.rpow_add_one hx₀.ne', sub_add_cancel]

/-- The concrete layer with denominator exponent `0.46`, width exponent
`0.5` and amplitude exponent `0.584`. -/
theorem halfHighFareyLayer_explicit_bound {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C) :
    2 * (x ^ (73 / 125 : ℝ))^2 * (x ^ (1 / 2 : ℝ) / x) *
        (x ^ (1 / 4 : ℝ) + 2 * C * x ^ (-(13 / 100) : ℝ) * x ^ (23 / 50 : ℝ)) ≤
      (2 + 4 * C) * x ^ (499 / 500 : ℝ) := by
  exact halfHighFareyLayer_power_bound (u := 23 / 50) (v := 1 / 2)
    (σ := 73 / 125) (w := 499 / 500) hx hC (by norm_num) (by norm_num)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_halfHighFareyLayer_bound
#print axioms Goldbach.PrivateResearch.halfHighFareyLayer_explicit_bound

