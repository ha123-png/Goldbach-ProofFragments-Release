import OddPrimeSparseCriterion
import SlidingFejerLagWindow

open MeasureTheory Finset Filter

namespace Goldbach.PrivateResearch

noncomputable def taperedPrimePairError (n M Q r : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ h ∈ (evenFejerShifts M).filter (fun h : ℤ => (r:ℤ) < |h|),
    (1-plateauLagWeight r h) * (weightedOddPrimeError n M Q J h).re

theorem plateauWeight_between_zero_one {r : ℕ} (hr : 0 < r) (h : ℤ) :
    0 ≤ plateauLagWeight r h ∧ plateauLagWeight r h ≤ 1 := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  by_cases hsmall : |h| ≤ (r:ℤ)
  · rw [plateauLagWeight_eq_one hr hsmall]
    exact ⟨zero_le_one,le_rfl⟩
  have hlow : (r:ℝ) < |(h:ℝ)| := by exact_mod_cast lt_of_not_ge hsmall
  unfold plateauLagWeight triangularLagWeight
  push_cast
  rw [max_eq_left (by linarith only [hlow] : (r:ℝ)-|(h:ℝ)| ≤ 0),zero_div,sub_zero]
  by_cases hhi : 0 ≤ 2*(r:ℝ)-|(h:ℝ)|
  · rw [max_eq_right hhi]
    refine ⟨by positivity,?_⟩
    rw [← mul_div_assoc]
    exact (div_le_one (by positivity)).mpr (by linarith only [hlow])
  · rw [max_eq_left (le_of_not_ge hhi),zero_div,mul_zero]
    exact ⟨le_rfl,zero_le_one⟩

/-- Both triangle cutoffs act on the complete ordinary two-prime
correlation at a fixed h. No restriction on the starting prime remains. -/
theorem oddPrime_energy_eq_tapered_error (n M Q r : ℕ) (hr : 0 < r) (J : Finset ℕ) :
    let w := shiftedFejerPowerSum M J 64
    let F := weightedSmallCenterModel n M Q J
    (∫ t in (0:ℝ)..1, w t * ‖oddPrimeLogSeries n t‖^2) =
      plateauGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n)) +
      (∑ h ∈ evenFejerShifts M, F h).re -
      (∑ h ∈ evenFejerShifts M, plateauLagWeight r h * (F h).re) +
      taperedPrimePairError n M Q r J := by
  let B : ℤ := 64*((M:ℤ)-1)
  let T := evenFejerShifts M
  let w := shiftedFejerPowerSum M J 64
  let A (h : ℤ) := intervalWeightFourierMoment w h * (oddPrimeLogShift n h:ℂ)
  let F := weightedSmallCenterModel n M Q J
  let P := plateauLagWeight r
  let E := weightedOddPrimeError n M Q J
  have hSplit (h : ℤ) : E h = A h - F h := by
    dsimp only [E,A,w,F,weightedOddPrimeError,weightedSmallCenterModel]
    ring
  have hEven : ∑ h ∈ Icc (-B) B, (1-P h)*(A h).re = ∑ h ∈ T, (1-P h)*(A h).re := by
    symm
    apply sum_subset (filter_subset _ _)
    intro h hh hout
    have ho : Odd h := Int.not_even_iff_odd.mp (fun he => hout (mem_filter.mpr ⟨hh,he⟩))
    simp only [A,oddPrimeLogShift_eq_zero_of_odd n ho,Complex.ofReal_zero,mul_zero,
      Complex.zero_re]
  have hCut : taperedPrimePairError n M Q r J = ∑ h ∈ T, (1-P h)*(E h).re := by
    apply sum_subset (filter_subset _ _)
    intro h hh hout
    have hs : |h| ≤ (r:ℤ) := le_of_not_gt (fun hl => hout (mem_filter.mpr ⟨hh,hl⟩))
    simp only [plateauLagWeight_eq_one hr hs,sub_self,zero_mul]
  dsimp only
  rw [oddPrimeFejerEnergy_eq_plateau_add_tail]
  change _ + (∑ h ∈ Icc (-B) B, (1-P h)*(A h).re) =
    _ + (∑ h ∈ T, F h).re - (∑ h ∈ T, P h * (F h).re) + taperedPrimePairError n M Q r J
  rw [hEven,hCut,Complex.re_sum]
  have hTail : (∑ h ∈ T, (1-P h)*(A h).re) =
      (∑ h ∈ T, (F h).re) - (∑ h ∈ T, P h*(F h).re) + (∑ h ∈ T, (1-P h)*(E h).re) := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun h _ => ?_)
    rw [hSplit,Complex.sub_re]
    ring
  rw [hTail]
  ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.plateauWeight_between_zero_one
#print axioms Goldbach.PrivateResearch.oddPrime_energy_eq_tapered_error
