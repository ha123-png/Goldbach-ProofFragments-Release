import FirstMacroTableBridge
import MacroRelativeData
import DeltaRowsBins

namespace MertensFirstDelta

open MertensPiPsi.FirstMacro (A U)

/-- The exact anchor and certified page table cover the entire first macro. -/
theorem first_macro_highCount {n : Nat} (ha : A ≤ n) (hb : n ≤ U) :
    MertensHighSquares.HighCountBound n :=
  highCount_of_pageWord MertensPrimeProductWindow.first_macro_selected_prime
    (fun _ hi => MertensDeltaRows.observed_count_lower hi) ha hb

end MertensFirstDelta

#print axioms MertensFirstDelta.first_macro_highCount
