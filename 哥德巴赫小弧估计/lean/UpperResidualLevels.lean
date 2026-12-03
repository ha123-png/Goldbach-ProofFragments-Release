import FrontierArcInclusion
import PrimeToMangoldt
import FarResidualBudget
import Conjectures.Goldbach.FrontierDeepThreeQuartersSaving

open Filter Set GoldbachResonantMajorArc
open scoped Topology

namespace Goldbach.PrivateResearch

/-- This uses the inclusive prime sum of the community three-quarter theorem.
The width comparison transfers its estimate onto the actual far region. -/
theorem scaled_mangoldt_on_far {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ lateFarRegion n →
      256 * ‖lateMangoldt n t‖ ^ 2 ≤ (n : ℝ) ^ (3 / 2 + ε) := by
  have hη : 0 < ε / 4 := by positivity
  obtain ⟨N, hPrime⟩ := Conjectures.Goldbach.FrontierDeepThreeQuartersSaving (ε / 4) hη
  have hSquare := eventually_mangoldt_scaled_square_of_prime (C := 1) hη.le
    (show 2 * (ε / 4) < ε by linarith)
  filter_upwards [eventually_ge_atTop N, eventually_frontier_arcs_subset, hSquare]
    with n hn hArcs hSq
  intro t ht hFar
  have hOutside : t ∉ lateFirstExterior n := hFar.1.2
  have h := hPrime n hn t ht (fun h => hOutside (hArcs h))
  have hP : ‖fullPrimeLogSeries n t‖ ≤ 1 * (n : ℝ) ^ (3 / 4 + ε / 4) := by
    rw [fullPrimeLogSeries_eq_sum, one_mul]
    exact h
  have hBound := hSq t hP
  rw [fullMangoldtSeries_eq_sum] at hBound
  exact hBound

/-- All residual levels at and above the three-halves power with an arbitrary
positive exponent margin eventually satisfy the budget for this claim. -/
theorem upper_residual_levels {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, (n : ℝ) ^ (3 / 2 + ε) ≤ y →
      y * (∫ t in (0 : ℝ)..1, (lateFarPrimeResidualBand n y).indicator (fun _ => (1 : ℝ)) t) ≤
        lateBudgetUnit n / 4 := by
  filter_upwards [eventually_high_residual_budget, scaled_mangoldt_on_far hε] with n hBudget hBound
  intro y hy
  exact hBudget y fun t ht hFar => (hBound t ht hFar).trans hy

/-- A budget only on the intermediate levels would now supply the full
upper-height hypothesis used by late_frozen_grid_from_primeResidual. -/
theorem residual_from_middle {ε : ℝ} (hε : 0 < ε)
    (hMid : ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      2601 * lateLength n + 20000 < 10000 * j →
      lateHeight n j < (n : ℝ) ^ (3 / 2 + ε) →
      lateHeight n j * (∫ t in (0 : ℝ)..1,
        (lateFarPrimeResidualBand n (lateHeight n j)).indicator (fun _ => (1 : ℝ)) t) ≤
          lateBudgetUnit n / 4) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 2601 * lateLength n + 20000 < 10000 * j →
      lateHeight n j * (∫ t in (0 : ℝ)..1,
        (lateFarPrimeResidualBand n (lateHeight n j)).indicator (fun _ => (1 : ℝ)) t) ≤
          lateBudgetUnit n / 4 := by
  filter_upwards [hMid, upper_residual_levels hε] with n hLow hHigh
  intro hn j hj
  rcases lt_or_ge (lateHeight n j) ((n : ℝ) ^ (3 / 2 + ε)) with hl | hh
  · exact hLow hn j hj hl
  · exact hHigh _ hh

end Goldbach.PrivateResearch
