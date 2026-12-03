import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Goldbach.PrivateResearch

private theorem one_div_den_le_abs_rat_cast {a : ℚ} (ha : a ≠ 0) :
    1 / (a.den : ℝ) ≤ |(a : ℝ)| := by
  have hnum : (1 : ℝ) ≤ |(a.num : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr ha)
  rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg a.den : (0 : ℝ) ≤ a.den)]
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)

/-- A rational shift of denominator at most `g` changes the denominator of
a Dirichlet approximant by at most a factor `2 * g` in either direction. -/
theorem reduced_approximation_after_rational_shift (x : ℝ) (origin shift : ℚ) {g : ℕ}
    (hg : shift.den ≤ g) (hx : |x - (origin : ℝ)| ≤ 1 / (origin.den : ℝ) ^ 2) :
    ∃ target : ℚ, origin.den ≤ 2 * g * target.den ∧
      target.den ≤ 2 * g * origin.den ∧
      |x + (shift : ℝ) - (target : ℝ)| ≤ 1 / (target.den : ℝ) ^ 2 := by
  let H := 2 * g * origin.den
  have hgpos : 0 < g := shift.pos.trans_le hg
  have hH : 0 < H := Nat.mul_pos (Nat.mul_pos (by decide) hgpos) origin.pos
  obtain ⟨target, htarget, htargetH⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le (x + (shift : ℝ)) hH
  have htargetpos : (0 : ℝ) < target.den := Nat.cast_pos.mpr target.pos
  have hHR : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have htargetHR : (target.den : ℝ) ≤ H := by exact_mod_cast htargetH
  refine ⟨target, ?_, htargetH, htarget.trans ?_⟩
  · by_cases hsame : origin + shift = target
    · have horigin : origin = target - shift := eq_sub_of_add_eq hsame
      have hden := Rat.sub_den_dvd target shift
      rw [← horigin] at hden
      calc
        origin.den ≤ target.den * shift.den :=
          Nat.le_of_dvd (Nat.mul_pos target.pos shift.pos) hden
        _ ≤ target.den * g := Nat.mul_le_mul_left _ hg
        _ = g * target.den := Nat.mul_comm _ _
        _ ≤ 2 * g * target.den := by
          exact Nat.mul_le_mul_right _ (by omega)
    · let δ : ℚ := origin + shift - target
      have hδ : δ ≠ 0 := sub_ne_zero.mpr hsame
      have hden : δ.den ≤ origin.den * g * target.den := calc
        δ.den ≤ (origin + shift).den * target.den :=
          Nat.le_of_dvd (Nat.mul_pos (origin + shift).pos target.pos) (Rat.sub_den_dvd _ _)
        _ ≤ (origin.den * shift.den) * target.den := by
          exact Nat.mul_le_mul_right _
            (Nat.le_of_dvd (Nat.mul_pos origin.pos shift.pos) (Rat.add_den_dvd _ _))
        _ ≤ (origin.den * g) * target.den := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
      have hδpos : (0 : ℝ) < δ.den := Nat.cast_pos.mpr δ.pos
      have hdenR : (δ.den : ℝ) ≤ (origin.den : ℝ) * g * target.den := by
        exact_mod_cast hden
      have hlower : 1 / ((origin.den : ℝ) * g * target.den) ≤ |(δ : ℝ)| :=
        (one_div_le_one_div_of_le hδpos hdenR).trans (one_div_den_le_abs_rat_cast hδ)
      have hupper : |(δ : ℝ)| ≤ 1 / (((H : ℝ) + 1) * target.den) +
          1 / (origin.den : ℝ) ^ 2 := calc
        |(δ : ℝ)| = |(x + (shift : ℝ) - (target : ℝ)) - (x - (origin : ℝ))| := by
          push_cast [δ]
          congr 1
          ring
        _ ≤ |x + (shift : ℝ) - (target : ℝ)| + |x - (origin : ℝ)| := by
          rw [sub_eq_add_neg (x + (shift : ℝ) - (target : ℝ))]
          simpa only [abs_neg] using
            abs_add_le (x + (shift : ℝ) - (target : ℝ)) (-(x - (origin : ℝ)))
        _ ≤ _ := add_le_add htarget hx
      by_contra! htooSmall
      have hsmallR : (2 : ℝ) * g * target.den ≤ origin.den := by
        exact_mod_cast htooSmall.le
      have horiginR : (0 : ℝ) < origin.den := Nat.cast_pos.mpr origin.pos
      have hproduct : (H : ℝ) * target.den ≤ (origin.den : ℝ) ^ 2 := calc
        (H : ℝ) * target.den = (2 * (g : ℝ) * target.den) * origin.den := by
          push_cast [H]
          ring
        _ ≤ (origin.den : ℝ) * origin.den := mul_le_mul_of_nonneg_right hsmallR horiginR.le
        _ = _ := (pow_two _).symm
      have hfirst : 1 / (((H : ℝ) + 1) * target.den) < 1 / ((H : ℝ) * target.den) :=
        one_div_lt_one_div_of_lt (mul_pos hHR htargetpos)
          (mul_lt_mul_of_pos_right (lt_add_one _) htargetpos)
      have hsecond : 1 / (origin.den : ℝ) ^ 2 ≤ 1 / ((H : ℝ) * target.den) :=
        one_div_le_one_div_of_le (mul_pos hHR htargetpos) hproduct
      have hdouble : 1 / ((H : ℝ) * target.den) + 1 / ((H : ℝ) * target.den) =
          1 / ((origin.den : ℝ) * g * target.den) := by
        rw [← add_div]
        apply (div_eq_div_iff (mul_ne_zero hHR.ne' htargetpos.ne') (by positivity)).mpr
        push_cast [H]
        ring
      exact (not_lt_of_ge (hlower.trans hupper)) ((add_lt_add_of_lt_of_le hfirst hsecond).trans_eq hdouble)
  · apply one_div_le_one_div_of_le (pow_pos htargetpos 2)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (htargetHR.trans (lt_add_one _).le) htargetpos.le

/-- Integer-numerator version for shifting `x` by an arbitrary `j / g`. -/
theorem reduced_approximation_after_small_denominator_shift {x : ℝ} {a : ℤ} {r g : ℕ}
    (hr : 0 < r) (hg : 0 < g) (ha : a.natAbs.Coprime r)
    (hx : |x - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) (j : ℤ) :
    ∃ (c : ℤ) (s : ℕ), 0 < s ∧ c.natAbs.Coprime s ∧ r ≤ 2 * g * s ∧
      s ≤ 2 * g * r ∧ |x + (j : ℝ) / g - (c : ℝ) / s| ≤ 1 / (s : ℝ) ^ 2 := by
  let origin : ℚ := Rat.mk' a r hr.ne' ha
  let shift : ℚ := Rat.divInt j (g : ℤ)
  have hden : shift.den ∣ g := by
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd j g)
  have hshift : (shift : ℝ) = (j : ℝ) / g := by simp only [shift, Rat.cast_divInt, Int.cast_natCast]
  have horigin : (origin : ℝ) = (a : ℝ) / r := Rat.cast_def origin
  have hx' : |x - (origin : ℝ)| ≤ 1 / (origin.den : ℝ) ^ 2 := by rw [horigin]; exact hx
  obtain ⟨target, hlower, hupper, happ⟩ :=
    reduced_approximation_after_rational_shift x origin shift (Nat.le_of_dvd hg hden) hx'
  exact ⟨target.num, target.den, target.pos, target.reduced, hlower, hupper,
    by simpa only [hshift, Rat.cast_def target] using happ⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.reduced_approximation_after_small_denominator_shift
