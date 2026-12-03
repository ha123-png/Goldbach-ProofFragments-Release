import FirstAnchorInterval
import PairDeltaFirstPage

namespace MertensFirstAnchor

open MertensPiPsi MertensHighSquares

theorem second_actual_prime_count : Nat.primeCounting 110485553151 = 4531199508 := by
  rw [MertensPairDelta.firstPage_primeCounting_add, first_actual_prime_count]

theorem extended_high_window {n : Nat} (ha : 110485487615 ≤ n) (hb : n ≤ 110485808710) :
    HighCountBound n := by
  by_cases h : 110485553151 ≤ n
  · exact high_extra_of_count second_actual_prime_count.ge h hb
  · exact first_high_window ha (by omega)

theorem extended_strict_window (F : ℝ → ℝ) (hp : PrimitiveIdentity F) (hb : PrimitiveBound F)
    (hs : SeedPsiBounds) (hPi : PiRHBound) (hLim : MertensLimit)
    {n : Nat} (hl : 110485487615 ≤ n) (hr : n ≤ 110485808710) (ht : TailBound n) : StrictTarget n :=
  high_from_count F hp hb hs hPi hLim n ((by decide : 10^11 ≤ 110485487615).trans hl)
    (hr.trans (by decide)) ht (extended_high_window hl hr)

end MertensFirstAnchor

#print axioms MertensFirstAnchor.second_actual_prime_count
#print axioms MertensFirstAnchor.extended_high_window
#print axioms MertensFirstAnchor.extended_strict_window
