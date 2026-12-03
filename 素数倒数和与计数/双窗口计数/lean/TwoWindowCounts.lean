import MacroEdgeEndpoint
import RegionalCountCover
import SecondCenterWindow

namespace MertensRegionalCount

open MertensHighSquares

abbrev InWindows (n : ℕ) : Prop :=
  (110485370256 ≤ n ∧ n ≤ 110512867998) ∨
    (717161916518 ≤ n ∧ n ≤ 717164926069)

abbrev RemainingOutsideWindows : Prop :=
  ∀ n : ℕ, 100000692368 < n → n ≤ 10^12 → ¬ InWindows n →
    RelaxedHighCountBound (coefficient n) n

theorem checked_windows {n : ℕ} (h : InWindows n) : RelaxedHighCountBound (coefficient n) n := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hloc : 108570250000 ≤ n ∧ n ≤ 110889000000 := by omega
    rw [show coefficient n = 1.9526 by simp [coefficient, hloc]]
    by_cases hprev : n ≤ 110512464901
    · exact relaxed_count_mono (j := 1.914) (by norm_num) (count_in_window hl hprev)
    · exact MertensMacroEdge.count_19526 n (by omega) hr
  · have hout : ¬ (108570250000 ≤ n ∧ n ≤ 110889000000) := by omega
    simpa [coefficient, hout] using MertensSecondCenter.window_count hl hr

theorem remaining_of_outside_windows (h : RemainingOutsideWindows) : RemainingCounts := by
  intro n hl hr _
  by_cases hw : InWindows n
  · exact checked_windows hw
  · exact h n hl hr hw

theorem outside_windows_of_original (h : MertensFrozenAssembly.CountCertificates) : RemainingOutsideWindows := by
  intro n hl hr hw
  apply remaining_of_original h n hl hr
  unfold InWindows at hw
  omega

end MertensRegionalCount

#print axioms MertensRegionalCount.checked_windows
#print axioms MertensRegionalCount.remaining_of_outside_windows
#print axioms MertensRegionalCount.outside_windows_of_original
