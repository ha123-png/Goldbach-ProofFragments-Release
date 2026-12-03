module

public import VaughanNativeLongCoeff
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

@[expose] public section

open OAI.Problem337
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators

namespace Goldbach.PrivateResearch

/-- The short Möbius function at cutoff one is the convolution identity. -/
private theorem shortPart_one_moebius : Vaughan.shortPart 1 (μ : ArithmeticFunction ℝ) = 1 := by
  ext k
  rcases k with _ | k
  · simp
  rcases k with _ | k
  · simp
  rw [Vaughan.shortPart_apply, ite_eq_right (by omega), ArithmeticFunction.one_apply_ne (by omega)]

/-- The actual long Möbius convolution is exactly minus one at every product
factor larger than one when the short cutoff is one. -/
theorem vaughanLongMu_one_of_one_lt {d : ℕ} (hd : 1 < d) : vaughanLongMu 1 d = -1 := by
  have hd₀ : d ≠ 0 := by omega
  rw [vaughanLongMu_eq_native, Vaughan.typeIICoefficient, Vaughan.longPart_eq_sub_shortPart,
    shortPart_one_moebius, sub_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  simp [ArithmeticFunction.one_apply_ne hd.ne', ArithmeticFunction.zeta_apply_ne hd₀]

/-- The factor pairs retained after the product-frequency unit projection. -/
def unitLongPrimePairs (V k Q : ℕ) : Finset (ℕ × ℕ) :=
  k.divisorsAntidiagonal.filter fun dm =>
    1 < dm.1 ∧ V < dm.2 ∧ dm.2.Prime ∧ (dm.1 * dm.2).Coprime Q

/-- Only a constant times the positive prime logarithm remains in the
unit-projected coefficient. -/
theorem unit_typeIILongCoeff_one_primeOnly (V k Q : ℕ) :
    (if k.Coprime Q then typeIILongCoeff 1 V k primeOnlyLog else 0) =
      ∑ dm ∈ unitLongPrimePairs V k Q, -Real.log (dm.2 : ℝ) := by
  by_cases hk : k.Coprime Q
  · rw [ite_eq_left hk, typeIILongCoeff, unitLongPrimePairs]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro dm hdm
    have hProd := (Nat.mem_divisorsAntidiagonal.mp hdm).1
    have hc : (dm.1 * dm.2).Coprime Q := by simpa only [hProd] using hk
    by_cases hd : 1 < dm.1
    · rw [vaughanLongMu_one_of_one_lt hd]
      by_cases hm : V < dm.2 <;> by_cases hp : dm.2.Prime <;>
        simp only [hd, hm, hp, primeOnlyLog, true_and, false_and, and_true,
          ite_true, ite_false, mul_zero, neg_one_mul]
      rw [ite_eq_left hc]
    · simp [hd]
  · rw [ite_eq_right hk]
    symm
    apply Finset.sum_eq_zero
    intro dm hdm
    obtain ⟨hpair, _, _, _, hc⟩ := Finset.mem_filter.mp hdm
    have hProd := (Nat.mem_divisorsAntidiagonal.mp hpair).1
    exact (hk (by simpa only [hProd] using hc)).elim

theorem native_unit_typeII_one_primeOnly (V k Q : ℕ) :
    (if k.Coprime Q then
      (Vaughan.typeIICoefficient 1 * Vaughan.longPart V primeOnlyLogAF) k else 0) =
      ∑ dm ∈ unitLongPrimePairs V k Q, -Real.log (dm.2 : ℝ) := by
  rw [← typeIILongCoeff_eq_native 1 V k primeOnlyLogAF]
  rw [primeOnlyLogAF_coe]
  exact unit_typeIILongCoeff_one_primeOnly V k Q

/-- Two prime divisors of a positive `k ≤ n` cannot both exceed `sqrt n`. -/
theorem largePrime_dvd_unique {n k p r : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hp : p.Prime) (hr : r.Prime) (hpDvd : p ∣ k) (hrDvd : r ∣ k)
    (hpLarge : Real.sqrt (n : ℝ) < (p : ℝ)) (hrLarge : Real.sqrt (n : ℝ) < (r : ℝ)) :
    p = r := by
  by_contra hne
  have hcop : p.Coprime r := hp.coprime_iff_not_dvd.mpr
    (fun hpDvdR => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpDvdR))
  have hprod : p * r ∣ k := hcop.mul_dvd_of_dvd_of_dvd hpDvd hrDvd
  have hle : (p : ℝ) * (r : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_dvd hk hprod).trans hkn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hk.trans_le hkn))
  have hlt : (n : ℝ) < (p : ℝ) * (r : ℝ) := by
    calc
      _ = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ < (p : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hpLarge hs
      _ ≤ _ := mul_le_mul_of_nonneg_left hrLarge.le (Nat.cast_nonneg p)
  exact (not_lt_of_ge hle) hlt

/-- At the asymmetric cutoff, the long prime and the complementary factor
form at most one admissible pair for each product. -/
theorem card_asymmetric_unitLongPrimePairs_le_one (n k Q : ℕ) (hkn : k ≤ n) :
    (unitLongPrimePairs ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ k Q).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxPair, _, hxV, hxPrime, _⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyPair, _, hyV, hyPrime, _⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxProd, hk₀⟩ := Nat.mem_divisorsAntidiagonal.mp hxPair
  have hyProd := (Nat.mem_divisorsAntidiagonal.mp hyPair).1
  have hk : 0 < k := Nat.pos_of_ne_zero hk₀
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (hk.trans_le hkn)
  have hPow : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (21 / 40 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hLarge (p : ℕ) (hp : ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ < p) : Real.sqrt (n : ℝ) < p :=
    hPow.trans_lt ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hp))
  have hxDvd : x.2 ∣ k := ⟨x.1, hxProd.symm.trans (mul_comm _ _)⟩
  have hyDvd : y.2 ∣ k := ⟨y.1, hyProd.symm.trans (mul_comm _ _)⟩
  have hSecond := largePrime_dvd_unique hk hkn hxPrime hyPrime hxDvd hyDvd
    (hLarge x.2 hxV) (hLarge y.2 hyV)
  have hFirst : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right hyPrime.pos (by
    rw [← hSecond, hxProd, hSecond, hyProd])
  exact Prod.ext hFirst hSecond

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.vaughanLongMu_one_of_one_lt
#print axioms Goldbach.PrivateResearch.native_unit_typeII_one_primeOnly
#print axioms Goldbach.PrivateResearch.card_asymmetric_unitLongPrimePairs_le_one
