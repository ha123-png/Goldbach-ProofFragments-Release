import FrozenGeometricPrimeDeviation
import TightOddLagDeletion

/- TightOddLagDeletion.lean proves
   tightPrimeDifferenceDeviation_eq_zero_of_odd for n ≥ 8. We use it
   on the geometric weight, including sums with other lags already removed. -/

open Finset

namespace Goldbach.PrivateResearch.FrozenFarey

/-- Odd lags can be dropped from any finite geometric pairing at scale at least eight. -/
theorem sum_geometricPrimeDeviation_eq_filter_even {n : ℕ} (hn : 8 ≤ n) (O : Finset ℕ) :
    (∑ h ∈ O, tightPrimeDifferenceDeviation n h * geometricLagWeight n h) =
      ∑ h ∈ O.filter Even, tightPrimeDifferenceDeviation n h * geometricLagWeight n h := by
  symm
  apply sum_subset (filter_subset _ _)
  intro h hh hMissing
  have hOdd : Odd h := Nat.not_even_iff_odd.mp fun hEven =>
    hMissing (mem_filter.mpr ⟨hh, hEven⟩)
  rw [tightPrimeDifferenceDeviation_eq_zero_of_odd hn hOdd, zero_mul]

/-- The full two-orientation geometric deviation uses only positive even lags. -/
theorem geometricPrimeDeviation_eq_filter_even {n : ℕ} (hn : 8 ≤ n) :
    geometricPrimeDeviation n =
      2 * ∑ h ∈ (Icc 1 n).filter Even,
        tightPrimeDifferenceDeviation n h * geometricLagWeight n h := by
  unfold geometricPrimeDeviation
  rw [sum_geometricPrimeDeviation_eq_filter_even hn]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.sum_geometricPrimeDeviation_eq_filter_even
#print axioms Goldbach.PrivateResearch.FrozenFarey.geometricPrimeDeviation_eq_filter_even
