import ShortMaskLagBudget
import ShortWindowCover
import FrozenPrimeCrossResidueFourier

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- On the actual packet mask, the log-weighted prime pairs from any family
of short windows with fewer than n^α centers, α < 1/2000, have negligible
absolute contribution, uniformly in the placement and overlap of the windows. -/
theorem eventually_frozenPrime_short_window_cover {α ε : ℝ} (hα : α < 1 / 2000) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (A S : Finset ℤ),
      MeasurableSet H → H ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (A.card : ℝ) ≤ (n : ℝ)^α →
      (∀ h ∈ S, ∃ a ∈ A, a ≤ h ∧ h < a + (shortPacketBandRadius n : ℤ)) →
      (∑ h ∈ S, |frozenPrimeDifferenceWeight n h| * ‖maskFourierCoeff H h‖) ≤
        ε * n / (1 + Real.log n)^2 := by
  filter_upwards [eventually_short_mask_fourier_mass, eventually_short_window_log_budget hα hε]
    with n hLocal hScale
  intro H A S hH hSub hCard hCover
  have hMass := short_window_cover_mass A S (shortPacketBandRadius n : ℤ)
    (fun h => ‖maskFourierCoeff H h‖) (2 * (n : ℝ)^(-(1 / 2000) : ℝ))
    (fun _ => norm_nonneg _) (fun a T => hLocal H a T hH hSub) hCover
  let B := ((n : ℝ) + 1) * (1 + Real.log n)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ h ∈ S, B * ‖maskFourierCoeff H h‖ :=
      sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (abs_frozenPrimeDifferenceWeight_le n h) (norm_nonneg _)
    _ = B * (∑ h ∈ S, ‖maskFourierCoeff H h‖) := (mul_sum ..).symm
    _ ≤ B * ((A.card : ℝ) * (2 * (n : ℝ)^(-(1 / 2000) : ℝ))) := mul_le_mul_of_nonneg_left hMass hB
    _ ≤ _ := hScale _ hCard

/-- After paying for the covered differences the other terms keep their signs. -/
theorem eventually_frozenPrime_cross_le_uncovered {α ε : ℝ} (hα : α < 1 / 2000) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (A S : Finset ℤ) (j : ℕ),
      MeasurableSet H → H ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      H ⊆ Set.Icc 0 1 → (A.card : ℝ) ≤ (n : ℝ)^α →
      (∀ h ∈ S, ∃ a ∈ A, a ≤ h ∧ h < a + (shortPacketBandRadius n : ℤ)) →
      (∫ t in H, frozenPrimeCrossResidue n j t) ≤
        2 * (∑ h ∈ frozenPrimeCrossFrequencies n j \ S,
          frozenPrimeDifferenceWeight n h * (maskFourierCoeff H h).re) +
        2 * (ε * n / (1 + Real.log n)^2) := by
  filter_upwards [eventually_frozenPrime_short_window_cover hα hε] with n hn
  intro H A S j hH hSub hIcc hCard hCover
  have hPaid := hn H A S hH hSub hCard hCover
  have hCross := integral_frozenPrimeCrossResidue_le_sdiff hIcc n j S
  linarith only [hPaid, hCross]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozenPrime_short_window_cover
#print axioms Goldbach.PrivateResearch.eventually_frozenPrime_cross_le_uncovered
