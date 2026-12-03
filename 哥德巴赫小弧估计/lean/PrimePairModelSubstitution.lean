import FejerModelPerturbation
import OddPrimeSparseCriterion

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

noncomputable def signedPrimePairErrorWithModel (n M : ℕ) (J : Finset ℕ) (S : Finset ℤ)
    (ρ : ℤ → ℝ) (F : ℤ → ℂ) : ℝ :=
  ∑ h ∈ S, ρ h * (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h *
    ((oddPrimeLogShift n h:ℂ) - ((n:ℂ)-(↑|h|:ℂ))*F h)).re

/-- Substitution of a model on a selected subset, with an arbitrary real
multiplier between zero and one, costs at most its weighted l¹ difference. -/
theorem signedPrimePairErrorWithModel_le (n M : ℕ) (J : Finset ℕ) (S : Finset ℤ)
    (ρ : ℤ → ℝ) (F G : ℤ → ℂ) (hρ : ∀ h ∈ S, 0 ≤ ρ h ∧ ρ h ≤ 1) :
    signedPrimePairErrorWithModel n M J S ρ F ≤ signedPrimePairErrorWithModel n M J S ρ G +
      ∑ h ∈ S, ‖((n:ℂ)-(↑|h|:ℂ))*(intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h *
        (G h-F h))‖ := by
  let w := shiftedFejerPowerSum M J 64
  unfold signedPrimePairErrorWithModel
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro h hh
  let m := intervalWeightFourierMoment w h
  let l := (n:ℂ)-(↑|h|:ℂ)
  let a : ℂ := oddPrimeLogShift n h
  have hi : m*(a-l*F h) = m*(a-l*G h) + l*(m*(G h-F h)) := by ring
  change ρ h * (m*(a-l*F h)).re ≤ ρ h * (m*(a-l*G h)).re + ‖l*(m*(G h-F h))‖
  rw [hi,Complex.add_re,mul_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ρ h * ‖l*(m*(G h-F h))‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hρ h hh).1
    _ ≤ 1 * ‖l*(m*(G h-F h))‖ := mul_le_mul_of_nonneg_right (hρ h hh).2 (norm_nonneg _)
    _ = _ := one_mul _

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.signedPrimePairErrorWithModel_le
