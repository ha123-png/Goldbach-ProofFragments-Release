import RegisteredHighCount
import TightCriticalCell

namespace MertensModularStrict

theorem frozen_tight_critical_cell :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes),
      (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), 110485486652 ≤ x2 → x2 ≤ 110485512992 →
      Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤
        ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro n hl hr
  exact strict_of_high_count ((by decide : 10 ^ 11 ≤ 110485486652).trans hl)
    (hr.trans (by decide)) (MertensFirstDelta.tight_critical_cell_highCount hl hr)

end MertensModularStrict

#print axioms MertensModularStrict.frozen_tight_critical_cell
