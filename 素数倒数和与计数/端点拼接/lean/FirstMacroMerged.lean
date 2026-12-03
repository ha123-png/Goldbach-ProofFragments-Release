import FirstMacroStrict
import TightCriticalCellStrict

namespace MertensModularStrict

open Finset MertensHighSquares

theorem frozen_critical_and_first_macro :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes),
      (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), 110485486652 ≤ x2 → x2 ≤ 110512464901 →
      Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤
        ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro n hl hr
  by_cases hs : 110485487615 ≤ n
  · exact frozen_first_macro n hs hr
  · exact frozen_tight_critical_cell n hl (by omega)

theorem merged_window_highCount {n : ℕ} (hl : 110485486652 ≤ n) (hr : n ≤ 110512464901) :
    HighCountBound n := by
  by_cases hs : 110485487615 ≤ n
  · exact MertensFirstDelta.first_macro_highCount hs hr
  · exact MertensFirstDelta.tight_critical_cell_highCount hl (by omega)

abbrev CheckCounts (count : ℕ → Prop) : Prop :=
  (∀ n : ℕ, 100000692369 ≤ n → n ≤ 110485486651 → count n) ∧
    ∀ n : ℕ, 110512464902 ≤ n → n ≤ 10^12 → count n

theorem high_counts_of_checks (h : CheckCounts HighCountBound)
    (n : ℕ) (hl : 100000692368 < n) (hr : n ≤ 10^12) : HighCountBound n := by
  by_cases hleft : n < 110485486652
  · exact h.1 n (by omega) (by omega)
  by_cases hright : n ≤ 110512464901
  · exact merged_window_highCount (by omega) hright
  · exact h.2 n (by omega) hr

theorem frozen_of_check_counts (count : ℕ → Prop)
    (hLow : ∀ n : ℕ, 10^10 < n → n ≤ 100000692368 → StrictTarget n)
    (count_to_strict : ∀ n : ℕ, 10^11 ≤ n → n ≤ 10^12 → count n → StrictTarget n)
    (h : CheckCounts count) :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes),
      (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), (10 : ℕ) ^ (10 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) →
      Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤
        ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro n hl hr
  change StrictTarget n
  by_cases hlow : n ≤ 100000692368
  · exact hLow n hl hlow
  have hhi : 10^11 ≤ n := (by decide : 10^11 ≤ 100000692368).trans (Nat.le_of_not_ge hlow)
  by_cases hleft : n < 110485486652
  · exact count_to_strict n hhi hr (h.1 n (by omega) (by omega))
  by_cases hright : n ≤ 110512464901
  · exact frozen_critical_and_first_macro n (by omega) hright
  · exact count_to_strict n hhi hr (h.2 n (by omega) hr)

end MertensModularStrict

#print axioms MertensModularStrict.frozen_critical_and_first_macro
#print axioms MertensModularStrict.merged_window_highCount
#print axioms MertensModularStrict.frozen_of_check_counts
