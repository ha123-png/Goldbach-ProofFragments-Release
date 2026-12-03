import TightPrimeDifferenceAverageMargin
import TightFejerKernelMultiplier
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

private theorem ramanujanCoeff_double_of_odd {h s : ℕ} (hh : Odd h) (hs : Odd s) :
    primeDifferenceRamanujanCoeff h (2 * s) = -primeDifferenceRamanujanCoeff h s := by
  have hgcd : (2 * s).gcd h = s.gcd h :=
    Nat.Coprime.gcd_mul_left_cancel s hh.coprime_two_left
  have hquot : (2 * s) / (s.gcd h) = 2 * (s / s.gcd h) :=
    Nat.mul_div_assoc 2 (Nat.gcd_dvd_left s h)
  have hcop : (2 : ℕ).Coprime (s / s.gcd h) :=
    hs.coprime_two_left.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left s h))
  have hμ (j : ℕ) (hj : (2 : ℕ).Coprime j) : μ (2 * j) = -μ j := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hj,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, neg_one_mul]
  simp only [primeDifferenceRamanujanCoeff, hgcd, hquot, hμ s hs.coprime_two_left,
    hμ (s / s.gcd h) hcop, Nat.totient_mul hs.coprime_two_left,
    show Nat.totient 2 = 1 by decide, one_mul, Int.cast_neg, neg_sq]
  ring

private theorem ramanujanCoeff_eq_zero_of_four_dvd (h : ℕ) {s : ℕ} (hs : 4 ∣ s) :
    primeDifferenceRamanujanCoeff h s = 0 := by
  have hsq : ¬ Squarefree s := fun hsf =>
    (Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two) hs
  simp [primeDifferenceRamanujanCoeff, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

/-- On an odd lag, each odd modulus cancels its double in the absolutely
convergent model. Moduli divisible by four have zero coefficient. -/
theorem primeDifferenceSingularSeries_eq_zero_of_odd {h : ℕ} (hh : Odd h) :
    primeDifferenceSingularSeries h = 0 := by
  have hp : 0 < h := by obtain ⟨k, hk⟩ := hh; omega
  let f := primeDifferenceRamanujanCoeff h
  have hNorm : Summable (fun k : ℕ => ‖f k‖) := by
    simpa only [f, Real.norm_eq_abs] using summable_abs_primeDifferenceRamanujanCoeff hp
  have hS : Summable f := hNorm.of_norm
  have hEvenInj : Function.Injective (fun k : ℕ => 2 * k) := fun _ _ hEq => by omega
  have hOddInj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun _ _ hEq => by omega
  have hEven : Summable (fun k : ℕ => f (2 * k)) := hS.comp_injective hEvenInj
  have hOdd : Summable (fun k : ℕ => f (2 * k + 1)) := hS.comp_injective hOddInj
  have hEvenEven : Summable (fun k : ℕ => f (2 * (2 * k))) := hEven.comp_injective hEvenInj
  have hEvenOdd : Summable (fun k : ℕ => f (2 * (2 * k + 1))) := hEven.comp_injective hOddInj
  have hz (k : ℕ) : f (2 * (2 * k)) = 0 :=
    ramanujanCoeff_eq_zero_of_four_dvd h ⟨k, by omega⟩
  have hc (k : ℕ) : f (2 * (2 * k + 1)) = -f (2 * k + 1) :=
    ramanujanCoeff_double_of_odd hh ⟨k, rfl⟩
  have hPair : (∑' k, f (2 * k)) = -(∑' k, f (2 * k + 1)) := by
    rw [← tsum_even_add_odd (f := fun k => f (2 * k)) hEvenEven hEvenOdd]
    simp only [hz, hc, tsum_zero, zero_add, tsum_neg]
  change (∑' k, f k) = 0
  rw [← tsum_even_add_odd hEven hOdd, hPair, neg_add_cancel]

namespace FrozenFarey

/-- At scale at least eight the strict cube cutoff discards the only even
prime. Therefore the true positive-lag correlation vanishes on odd lags. -/
theorem retainedPrimeDifferenceMass_eq_zero_of_odd {n h : ℕ} (hn : 8 ≤ n)
    (hh : Odd h) : retainedPrimeDifferenceMass n h = 0 := by
  have hPrime (p : ℕ) (hp : p ∈ cubeRetainedPrimes n) : Odd p := by
    obtain ⟨hPrime, hCube⟩ := (mem_filter.mp hp).2
    apply hPrime.odd_of_ne_two
    intro hTwo
    subst p
    norm_num at hCube
    omega
  unfold retainedPrimeDifferenceMass
  apply sum_eq_zero
  intro p hp
  have hNot : p + h ∉ cubeRetainedPrimes n := by
    intro hh'
    exact (Nat.not_odd_iff_even.mpr ((hPrime p hp).add_odd hh)) (hPrime (p + h) hh')
  rw [if_neg hNot]

theorem tightPrimeDifferenceDeviation_eq_zero_of_odd {n h : ℕ} (hn : 8 ≤ n)
    (hh : Odd h) : tightPrimeDifferenceDeviation n h = 0 := by
  simp only [tightPrimeDifferenceDeviation, retainedPrimeDifferenceMass_eq_zero_of_odd hn hh,
    primeDifferenceSingularSeries_eq_zero_of_odd hh, mul_zero, sub_zero]

theorem tightExtendedPrimeDifferenceDeviation_eq_zero_of_odd {n : ℕ} (hn : 8 ≤ n)
    (twoSided : Bool) {h : ℤ} (hh : Odd h) :
    tightExtendedPrimeDifferenceDeviation n twoSided h = 0 := by
  unfold tightExtendedPrimeDifferenceDeviation
  split
  · exact tightPrimeDifferenceDeviation_eq_zero_of_odd hn hh.natAbs
  · rfl

theorem tightHighpassPrimeDifferenceDeviation_eq_zero_of_odd
    {ι : Type*} {n : ℕ} (hn : 8 ≤ n) (twoSided : Bool) (I : Finset ι)
    (κ : ι → ℝ) (shift : ι → ℤ) (hShift : ∀ v ∈ I, Even (shift v))
    {h : ℤ} (hh : Odd h) :
    tightHighpassPrimeDifferenceDeviation n twoSided I κ shift h = 0 := by
  have hMean : (∑ v ∈ I, κ v * tightExtendedPrimeDifferenceDeviation n twoSided
      (h - shift v)) = 0 := by
    apply sum_eq_zero
    intro v hv
    rw [tightExtendedPrimeDifferenceDeviation_eq_zero_of_odd hn twoSided
      (hh.sub_even (hShift v hv)), mul_zero]
  rw [tightHighpassPrimeDifferenceDeviation, hMean,
    tightExtendedPrimeDifferenceDeviation_eq_zero_of_odd hn twoSided hh, sub_zero]

/-- All odd outputs can be removed at once. The finite output set is
arbitrary, so it can already have a separately deleted set of lags. -/
theorem sum_tightHighpassPrimeDifferenceDeviation_eq_filter_even
    {ι : Type*} {n : ℕ} (hn : 8 ≤ n) (twoSided : Bool) (I : Finset ι)
    (κ : ι → ℝ) (shift : ι → ℤ) (hShift : ∀ v ∈ I, Even (shift v))
    (O : Finset ℤ) (K : ℤ → ℝ) :
    (∑ h ∈ O, tightHighpassPrimeDifferenceDeviation n twoSided I κ shift h * K h) =
      ∑ h ∈ O.filter Even, tightHighpassPrimeDifferenceDeviation n twoSided I κ shift h * K h := by
  symm
  apply sum_subset (filter_subset _ _)
  intro h hh hNot
  have hOdd : Odd h := Int.not_even_iff_odd.mp (fun he => hNot (mem_filter.mpr ⟨hh, he⟩))
  rw [tightHighpassPrimeDifferenceDeviation_eq_zero_of_odd hn twoSided I κ shift hShift hOdd, zero_mul]

theorem tightFejerHighpass_pairing_eq_filter_even {n : ℕ} (hn : 8 ≤ n)
    (twoSided : Bool) (H : ℕ) {d : ℤ} (hd : Even d) (D : Finset ℤ) (A : ℕ → Finset ℕ) :
    let O := tightTranslatedLagSupport n (tightFejerShiftPairs H) (tightFejerShiftOffset d) \ D
    let Z := tightHighpassPrimeDifferenceDeviation n twoSided (tightFejerShiftPairs H)
      (tightFejerShiftWeight H) (tightFejerShiftOffset d)
    (∑ h ∈ O, Z h * tightDifferenceKernel n A h) =
      ∑ h ∈ O.filter Even, Z h * tightDifferenceKernel n A h := by
  dsimp only
  exact sum_tightHighpassPrimeDifferenceDeviation_eq_filter_even hn twoSided
    (tightFejerShiftPairs H) (tightFejerShiftWeight H) (tightFejerShiftOffset d)
    (fun v _ => hd.mul_right _) _ _

end FrozenFarey
end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.primeDifferenceSingularSeries_eq_zero_of_odd
#print axioms Goldbach.PrivateResearch.FrozenFarey.retainedPrimeDifferenceMass_eq_zero_of_odd
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightFejerHighpass_pairing_eq_filter_even
