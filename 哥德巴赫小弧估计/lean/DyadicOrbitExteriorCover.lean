import DyadicOrbitDenominator
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace Goldbach.PrivateResearch

/-- A translated arc reaching the closed unit interval has a reduced center
in that interval once its half-width is below the reciprocal denominator cutoff. -/
theorem shifted_dyadic_arc_reduced_on_unit {depth W : ℕ} {r t : ℝ} {origin : ℚ}
    (hcutoff : origin.den ≤ W / 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hgap : r * ((2 ^ depth * W : ℕ) : ℝ) < 1) (z : ℤ)
    (hclose : |t + (z : ℝ) / (2 : ℝ) ^ depth - (origin : ℝ)| ≤ r) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ 2 ^ depth * W ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ r ∧ (ArithmeticFunction.moebius q ≠ 0 → q ≤ W) := by
  let center := dyadicOrbitCenter origin (-z) depth 0
  have hcenter : |t - (center : ℝ)| ≤ r := by
    have hshift : t - (center : ℝ) = t + (z : ℝ) / (2 : ℝ) ^ depth - (origin : ℝ) := by
      rw [cast_dyadicOrbitCenter, Int.cast_neg, Int.cast_zero, sub_zero, neg_div]
      ring
    rwa [hshift]
  have hq : 0 < (center.den : ℝ) := Nat.cast_pos.mpr center.pos
  have hden : center.den ≤ 2 ^ depth * W := by
    calc
      center.den ≤ 2 ^ depth * origin.den :=
        Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) origin.pos)
          (dyadicOrbitCenter_den_dvd origin (-z) depth 0)
      _ ≤ _ := Nat.mul_le_mul_left _ (hcutoff.trans (Nat.div_le_self _ _))
  have hr : 0 ≤ r := (abs_nonneg _).trans hcenter
  have hdenR : (center.den : ℝ) ≤ ((2 ^ depth * W : ℕ) : ℝ) := by exact_mod_cast hden
  rw [Rat.cast_def] at hcenter
  have hscaled : |t * (center.den : ℝ) - center.num| < 1 := by
    have h := mul_le_mul_of_nonneg_right hcenter hq.le
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, sub_mul,
      div_mul_cancel₀ _ hq.ne'] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hdenR hr)).trans_lt hgap
  obtain ⟨hl, hu⟩ := abs_lt.mp hscaled
  have ht₀ : 0 ≤ t * (center.den : ℝ) := mul_nonneg ht.1 hq.le
  have ht₁ : t * (center.den : ℝ) ≤ center.den := by
    simpa using mul_le_mul_of_nonneg_right ht.2 hq.le
  have hNum0 : (-1 : ℤ) < center.num := by
    exact_mod_cast (show (-1 : ℝ) < center.num by linarith)
  have hNum1 : center.num < (center.den : ℤ) + 1 := by
    exact_mod_cast (show (center.num : ℝ) < center.den + 1 by linarith)
  have hNumInt : (center.num.natAbs : ℤ) = center.num := Int.natAbs_of_nonneg (by omega)
  have hNumReal : (center.num.natAbs : ℝ) = center.num := calc
    _ = ((center.num.natAbs : ℤ) : ℝ) := by simp
    _ = _ := congrArg (fun i : ℤ => (i : ℝ)) hNumInt
  have hNumLe : center.num.natAbs ≤ center.den := by
    exact_mod_cast (show (center.num.natAbs : ℤ) ≤ center.den by omega)
  exact ⟨center.den, center.num.natAbs, center.pos, hden, hNumLe, center.reduced,
    by simpa only [hNumReal] using hcenter, dyadicOrbitCenter_den_le_of_moebius_ne_zero hcutoff⟩

/-- An actual dyadic orbit hit in an arbitrary subfamily of small arcs has an
admissible center in the uniform deduplicated family `0 ≤ a ≤ q`. -/
theorem dyadicOrbit_hit_reduced_cover {depth W : ℕ} {r t : ℝ} {B : Set ℝ}
    (hB : ∀ u ∈ B, ∃ q a : ℕ, 0 < q ∧ q ≤ W / 2 ∧ a.Coprime q ∧
      |u - (a : ℝ) / q| ≤ r)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hgap : r * ((2 ^ depth * W : ℕ) : ℝ) < 1)
    (hhit : ∃ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ depth ∈ B) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ 2 ^ depth * W ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ r ∧ (ArithmeticFunction.moebius q ≠ 0 → q ≤ W) := by
  obtain ⟨z, hz⟩ := hhit
  obtain ⟨q, a, hq, hqW, hcop, hArc⟩ := hB _ hz
  let origin : ℚ := Rat.mk' (a : ℤ) q hq.ne' (by simpa only [Int.natAbs_natCast] using hcop)
  have horigin : (origin : ℝ) = (a : ℝ) / q := by
    rw [Rat.cast_def]
    simp [origin]
  exact shifted_dyadic_arc_reduced_on_unit (origin := origin) hqW ht hgap z
    (by simpa only [horigin] using hArc)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shifted_dyadic_arc_reduced_on_unit
#print axioms Goldbach.PrivateResearch.dyadicOrbit_hit_reduced_cover
