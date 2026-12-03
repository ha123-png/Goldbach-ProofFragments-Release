import NearRootCompositePrimeSpectrum
import VaughanLongPrimeDiagonal
import SharpPolynomialParseval
import PeriodicMaskSampling
import Mathlib.Tactic.FunProp

open Finset MeasureTheory
open scoped BigOperators

namespace Goldbach.PrivateResearch

noncomputable def longBlockPrimes (n : ℕ) : Finset ℕ :=
  (Ioc ⌊(n : ℝ) ^ (21/40 : ℝ)⌋₊ n).filter Nat.Prime

def primeBlockSupport (n p : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun k => 0 < k ∧ p ∣ k

noncomputable def longPrimeBlock (n W p : ℕ) : ℝ → ℂ :=
  residualPolynomial (primeBlockSupport n p) (fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ))

private theorem block_support_disjoint (n : ℕ) :
    Set.PairwiseDisjoint (↑(longBlockPrimes n) : Set ℕ) (primeBlockSupport n) := by
  intro p hp r hr hpr
  apply Finset.disjoint_left.mpr
  intro k hkp hkr
  obtain ⟨hkn,hk,hpd⟩ := mem_filter.mp hkp
  have hkn' := Nat.le_of_lt_succ (mem_range.mp hkn)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (hk.trans_le hkn')
  have hLarge (u : ℕ) (hu : u ∈ longBlockPrimes n) : Real.sqrt n < u := by
    have hl := (mem_Ioc.mp (mem_filter.mp hu).1).1
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/2:ℝ) ≤ 21/40)).trans_lt
      ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hl))
  exact hpr (largePrime_dvd_unique hk hkn' (mem_filter.mp hp).2 (mem_filter.mp hr).2
    hpd (mem_filter.mp hkr).2.2 (hLarge p hp) (hLarge r hr))

private theorem nonzero_coeff_in_blocks {n W k : ℕ} (hkn : k ≤ n)
    (hc : asymmetricUnitLongPrimeCoeff n W k ≠ 0) :
    k ∈ (longBlockPrimes n).biUnion (primeBlockSupport n) := by
  obtain ⟨dm, hdm, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨hPair, _, hv, hp, _⟩ := Finset.mem_filter.mp hdm
  obtain ⟨hProd,hk⟩ := Nat.mem_divisorsAntidiagonal.mp hPair
  have hk' := Nat.pos_of_ne_zero hk
  have hd : dm.2 ∣ k := ⟨dm.1, hProd.symm.trans (mul_comm _ _)⟩
  exact mem_biUnion.mpr ⟨dm.2, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hv,
    (Nat.le_of_dvd hk' hd).trans hkn⟩, hp⟩, mem_filter.mpr ⟨mem_range.mpr (by omega),hk',hd⟩⟩

theorem sum_over_long_blocks {M : Type*} [AddCommMonoid M] (n W : ℕ) (f : ℕ → M)
    (hf : ∀ k, asymmetricUnitLongPrimeCoeff n W k = 0 → f k = 0) :
    (∑ p ∈ longBlockPrimes n, ∑ k ∈ primeBlockSupport n p, f k) =
      ∑ k ∈ range (n+1), f k := by
  rw [← sum_biUnion (block_support_disjoint n)]
  apply Finset.sum_subset
  · intro k hk
    obtain ⟨p,_,hkp⟩ := mem_biUnion.mp hk
    exact (mem_filter.mp hkp).1
  · intro k hk hnk
    apply hf
    by_contra hc
    exact hnk (nonzero_coeff_in_blocks (Nat.le_of_lt_succ (mem_range.mp hk)) hc)

theorem compositePrimeSpectrum_eq_sum_blocks (n W : ℕ) (t : ℝ) :
    compositePrimeSpectrum n W t = ∑ p ∈ longBlockPrimes n, longPrimeBlock n W p t := by
  simp_rw [compositePrimeSpectrum, longPrimeBlock, residualPolynomial_eq_sum]
  symm
  apply sum_over_long_blocks n W
  intro k hk
  change ((asymmetricUnitLongPrimeCoeff n W k : ℝ) : ℂ) * _ = 0
  simp [hk]

theorem continuous_longPrimeBlock (n W p : ℕ) : Continuous (longPrimeBlock n W p) := by
  change Continuous (fun t => longPrimeBlock n W p t)
  simp_rw [longPrimeBlock, residualPolynomial_eq_sum]
  fun_prop

theorem periodic_residualPolynomial_dvd (S : Finset ℕ) (c : ℕ → ℂ) {p : ℕ}
    (hp : 0 < p) (hd : ∀ k ∈ S, p ∣ k) :
    Function.Periodic (residualPolynomial S c) (1/(p : ℝ)) := by
  intro t
  simp_rw [residualPolynomial_eq_sum]
  apply sum_congr rfl
  intro k hk
  obtain ⟨b,rfl⟩ := hd k hk
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have h : (((p*b : ℕ) : ℝ) * (t + 1/(p : ℝ))) = ((p*b : ℕ) : ℝ)*t + b := by
    push_cast
    field_simp
  rw [h]
  congr 1
  have he : (((2 * Real.pi * (((p*b : ℕ) : ℝ)*t + b) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (((p*b : ℕ) : ℝ)*t) : ℝ) : ℂ) * Complex.I) +
      (b : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem periodic_longPrimeBlock (n W : ℕ) {p : ℕ} (hp : 0 < p) :
    Function.Periodic (longPrimeBlock n W p) (1/(p : ℝ)) :=
  periodic_residualPolynomial_dvd _ _ hp (fun _ hk => (mem_filter.mp hk).2.2)

theorem sum_longPrimeBlock_parseval (n W : ℕ) :
    (∑ p ∈ longBlockPrimes n, ∫ t in (0:ℝ)..1, ‖longPrimeBlock n W p t‖^2) =
      ∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2 := by
  simp_rw [longPrimeBlock, residualPolynomial_eq_sum, finite_polynomial_parseval]
  apply sum_over_long_blocks n W
  intro k hk
  simp [hk]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.compositePrimeSpectrum_eq_sum_blocks
#print axioms Goldbach.PrivateResearch.periodic_longPrimeBlock
#print axioms Goldbach.PrivateResearch.sum_longPrimeBlock_parseval
