module

public import MaskedFourierEnergy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

open Finset

namespace Goldbach.PrivateResearch

/-- Absolute lag correlation on a finite set of integer frequencies. -/
noncomputable def lagMass (I : Finset ℤ) (c : ℤ → ℂ) (h : ℤ) : ℝ :=
  ∑ k ∈ I.filter (fun k => k+h ∈ I), ‖c k‖ * ‖c (k+h)‖

theorem lagMass_le_sum_norm_sq (I : Finset ℤ) (c : ℤ → ℂ) (h : ℤ) :
    lagMass I c h ≤ ∑ k ∈ I, ‖c k‖^2 := by
  let J := I.filter (fun k => k+h ∈ I)
  have hShift : J.image (fun k => k+h) ⊆ I := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hk).2
  have hFirst : (∑ k ∈ J, ‖c k‖^2) ≤ ∑ k ∈ I, ‖c k‖^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hSecond : (∑ k ∈ J, ‖c (k+h)‖^2) ≤ ∑ k ∈ I, ‖c k‖^2 := calc
    _ = ∑ u ∈ J.image (fun k => k+h), ‖c u‖^2 := by
      symm
      apply Finset.sum_image
      intro k _ l _ hkl
      exact add_right_cancel hkl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hShift (fun _ _ _ => sq_nonneg _)
  calc
    lagMass I c h ≤ ∑ k ∈ J, (‖c k‖^2 + ‖c (k+h)‖^2) / 2 := by
      apply Finset.sum_le_sum
      intro k _
      nlinarith only [sq_nonneg (‖c k‖ - ‖c (k+h)‖)]
    _ = ((∑ k ∈ J, ‖c k‖^2) + (∑ k ∈ J, ‖c (k+h)‖^2)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ _ := by linarith only [hFirst, hSecond]

theorem lagMass_weighted_sum_le (I S : Finset ℤ) (c : ℤ → ℂ)
    (w : ℤ → ℝ) (hw : ∀ h ∈ S, 0 ≤ w h) :
    (∑ h ∈ S, lagMass I c h * w h) ≤
      (∑ k ∈ I, ‖c k‖^2) * (∑ h ∈ S, w h) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h hh =>
    mul_le_mul_of_nonneg_right (lagMass_le_sum_norm_sq I c h) (hw h hh)

theorem sum_absolute_masked_lags_le (I S : Finset ℤ) (c : ℤ → ℂ) (H : Set ℝ) :
    (∑ h ∈ S, ∑ k ∈ I.filter (fun k => k+h ∈ I),
      ‖c k‖ * ‖c (k+h)‖ * ‖maskFourierCoeff H h‖) ≤
        (∑ k ∈ I, ‖c k‖^2) * (∑ h ∈ S, ‖maskFourierCoeff H h‖) := by
  simp_rw [← Finset.sum_mul]
  exact lagMass_weighted_sum_le I S c (fun h => ‖maskFourierCoeff H h‖)
    (fun h _ => norm_nonneg (maskFourierCoeff H h))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.lagMass_le_sum_norm_sq
#print axioms Goldbach.PrivateResearch.sum_absolute_masked_lags_le
