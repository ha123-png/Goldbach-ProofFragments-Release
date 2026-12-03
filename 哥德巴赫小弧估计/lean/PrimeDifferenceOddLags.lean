import TightGuardedSingularSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/- The series and its absolute summability are from 
   PrimeDifferenceRamanujanTail.lean
   (SHA-256 742be219c6be25cb342824f31f010e48bb27e2effe29ea75acf6851aaa366168).
   The deviation is the one in its TightGuardedSingularSeries.lean
   (SHA-256 e238f9f19395909cebdfae503309137eea5d477283bc48a774cdfb520190c2b6). -/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

private theorem primeDifferenceRamanujanCoeff_twice_odd {h s : ℕ} (hh : Odd h) (hs : Odd s) :
    primeDifferenceRamanujanCoeff h (2 * s) = -primeDifferenceRamanujanCoeff h s := by
  have hC := Nat.coprime_two_left.mpr hs
  have hG := (Nat.coprime_two_left.mpr hh).gcd_mul_left_cancel s
  have hDivide := Nat.mul_div_assoc 2 (Nat.gcd_dvd_left s h)
  have hQ := hC.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left s h))
  have hMu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hC
  have hMuDiv := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hQ
  have hTotient := Nat.totient_mul hC
  have hTotientTwo : (2 : ℕ).totient = 1 := by decide
  unfold primeDifferenceRamanujanCoeff
  rw [hG, hDivide, hMu, hMuDiv, hTotient, hTotientTwo,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  push_cast
  ring

private theorem primeDifferenceRamanujanCoeff_four_mul (h r : ℕ) :
    primeDifferenceRamanujanCoeff h (2 * (2 * r)) = 0 := by
  have hNot : ¬ Squarefree (2 * (2 * r)) := by
    intro hSq
    exact (Nat.squarefree_iff_prime_squarefree.mp hSq 2 Nat.prime_two) ⟨r, by ring⟩
  simp [primeDifferenceRamanujanCoeff, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hNot]

/-- The complete model is exactly zero on every positive odd lag. -/
theorem primeDifferenceSingularSeries_eq_zero_of_odd {h : ℕ} (hh : Odd h) :
    primeDifferenceSingularSeries h = 0 := by
  let a := primeDifferenceRamanujanCoeff h
  have hhPos : 0 < h := by obtain ⟨q, hq⟩ := hh; omega
  have hNorm : Summable (fun s => ‖a s‖) := by
    simpa only [a, Real.norm_eq_abs] using summable_abs_primeDifferenceRamanujanCoeff hhPos
  have hA : Summable a := hNorm.of_norm
  have hEven : Summable (fun s : ℕ => a (2 * s)) :=
    hA.comp_injective (show Function.Injective (fun s : ℕ => 2 * s) by intro x y; omega)
  have hOdd : Summable (fun s : ℕ => a (2 * s + 1)) :=
    hA.comp_injective (show Function.Injective (fun s : ℕ => 2 * s + 1) by intro x y; omega)
  have hFour : Summable (fun s : ℕ => a (2 * (2 * s))) :=
    hEven.comp_injective (show Function.Injective (fun s : ℕ => 2 * s) by intro x y; omega)
  have hTwiceOdd : Summable (fun s : ℕ => a (2 * (2 * s + 1))) :=
    hEven.comp_injective (show Function.Injective (fun s : ℕ => 2 * s + 1) by intro x y; omega)
  have hSplit := (tsum_even_add_odd (f := a) hEven hOdd).symm
  have hSplitEven := (tsum_even_add_odd (f := fun r => a (2 * r)) hFour hTwiceOdd).symm
  have hFourZero (s : ℕ) : a (2 * (2 * s)) = 0 := primeDifferenceRamanujanCoeff_four_mul h s
  have hPair (s : ℕ) : a (2 * (2 * s + 1)) = -a (2 * s + 1) :=
    primeDifferenceRamanujanCoeff_twice_odd hh ⟨s, rfl⟩
  change (∑' s : ℕ, a s) = 0
  rw [hSplit, hSplitEven]
  simp only [hFourZero, hPair, tsum_zero, zero_add, tsum_neg, neg_add_cancel]

namespace FrozenFarey

private theorem odd_of_mem_cubeRetainedPrimes {n p : ℕ} (hn : 8 ≤ n)
    (hp : p ∈ cubeRetainedPrimes n) : Odd p := by
  have hpc := (mem_filter.mp hp).2
  apply hpc.1.odd_of_ne_two
  intro he
  have hCube : n < 2 ^ (3 : ℕ) := he ▸ hpc.2
  omega

theorem retainedPrimeDifferenceMass_eq_zero_of_odd {n h : ℕ} (hn : 8 ≤ n) (hh : Odd h) :
    retainedPrimeDifferenceMass n h = 0 := by
  unfold retainedPrimeDifferenceMass
  apply sum_eq_zero
  intro p hp
  have hNo : p + h ∉ cubeRetainedPrimes n := by
    intro hq
    exact (Nat.not_even_iff_odd.mpr (odd_of_mem_cubeRetainedPrimes hn hq))
      ((odd_of_mem_cubeRetainedPrimes hn hp).add_odd hh)
  simp only [hNo, ite_false]

theorem tightPrimeDifferenceDeviation_eq_zero_of_odd {n h : ℕ} (hn : 8 ≤ n)
    (hh : Odd h) : tightPrimeDifferenceDeviation n h = 0 := by
  simp [tightPrimeDifferenceDeviation, retainedPrimeDifferenceMass_eq_zero_of_odd hn hh,
    primeDifferenceSingularSeries_eq_zero_of_odd hh]

/-- The positive-lag deviation may be restricted to the even lags for any signed weight. -/
theorem sum_tightPrimeDifferenceDeviation_eq_even {n : ℕ} (hn : 8 ≤ n) (K : ℕ → ℝ) :
    (∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h * K h) =
      ∑ h ∈ (Icc 1 n).filter (fun h => Even h), tightPrimeDifferenceDeviation n h * K h := by
  rw [sum_filter]
  apply sum_congr rfl
  intro h _
  by_cases hh : Even h
  · simp only [hh, ite_true]
  · simp only [hh, ite_false,
      tightPrimeDifferenceDeviation_eq_zero_of_odd hn (Nat.not_even_iff_odd.mp hh), zero_mul]

end FrozenFarey

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.primeDifferenceSingularSeries_eq_zero_of_odd
#print axioms Goldbach.PrivateResearch.FrozenFarey.sum_tightPrimeDifferenceDeviation_eq_even
