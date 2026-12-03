import FirstAnchorCount
import GridLiEnvelope

namespace MertensFirstDelta

open MertensPiPsi (gridIntervalThreshold highCountBound_of_gridIntervalThreshold)

private theorem primeCounting_succ_le (n : Nat) :
    Nat.primeCounting (n + 1) ≤ Nat.primeCounting n + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ]
  split
  · exact Finset.card_insert_le _ _
  · exact Nat.le_succ _

private theorem primeCounting_add_le (n k : Nat) :
    Nat.primeCounting (n + k) ≤ Nat.primeCounting n + k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact (primeCounting_succ_le (n + k)).trans (Nat.add_le_add_right ih 1)

theorem tight_critical_left_count_lower : 4531195914 ≤ Nat.primeCounting 110485486652 := by
  have hEndpoint : (110485486652 : Nat) + 963 = 110485487615 := rfl
  have hFromAnchor : 4531196877 ≤ Nat.primeCounting 110485486652 + 963 := by
    calc
      4531196877 = Nat.primeCounting 110485487615 :=
        MertensFirstAnchor.first_actual_prime_count.symm
      _ = Nat.primeCounting (110485486652 + 963) := congrArg Nat.primeCounting hEndpoint.symm
      _ ≤ Nat.primeCounting 110485486652 + 963 := primeCounting_add_le 110485486652 963
  exact Nat.le_of_add_le_add_right (show 4531195914 + 963 ≤ _ from hFromAnchor)

theorem tight_critical_cell_threshold : gridIntervalThreshold 110485486652 110485512992 =
    4531187646 := by decide +kernel

/-- The verified rational Li envelope covers both endpoints and every integer between them.
The physical bounds are those of exponent 106653404 in `compact-grid-full-high.json`. -/
theorem tight_critical_cell_highCount {n : Nat} (ha : 110485486652 ≤ n) (hb : n ≤ 110485512992) :
    MertensHighSquares.HighCountBound n := by
  refine highCountBound_of_gridIntervalThreshold 110485486652 n 110485512992
    (by decide) ha hb (by decide) ?_
  exact tight_critical_cell_threshold.le.trans
    ((by decide : 4531187646 ≤ 4531195914).trans tight_critical_left_count_lower)

end MertensFirstDelta

#print axioms MertensFirstDelta.tight_critical_left_count_lower
#print axioms MertensFirstDelta.tight_critical_cell_threshold
#print axioms MertensFirstDelta.tight_critical_cell_highCount
