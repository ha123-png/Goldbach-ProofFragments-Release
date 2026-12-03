module

public import VaughanUnitLongPrimeCoeff
public import SparsePrimeResidual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open OAI.Problem337 Finset
open scoped BigOperators

namespace Goldbach.PrivateResearch

/-- Every long prime exceeds the product of the near-root denominator and
the permitted auxiliary modulus. -/
theorem nearRoot_extraModulus_le_longCutoff {n q W : ℕ} (hn : 1 ≤ n)
    (hq : (q : ℝ) ≤ Real.sqrt (n : ℝ)) (hW : (W : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ)) :
    q * W ≤ ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) :=
      mul_le_mul hq hW (Nat.cast_nonneg W) (Real.sqrt_nonneg _)
    _ = (n : ℝ) ^ (501 / 1000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)

/-- Coprimality of the long prime with the modulus leaves exactly the unit
condition on the complementary factor. -/
theorem long_prime_mul_coprime_iff {d p Q : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hpQ : Q < p) :
    (d * p).Coprime Q ↔ d.Coprime Q := by
  have hpc : p.Coprime Q := hp.coprime_iff_not_dvd.mpr
    (fun hDvd => (not_le_of_gt hpQ) (Nat.le_of_dvd hQ hDvd))
  rw [Nat.coprime_mul_iff_left]
  exact and_iff_left hpc

/-- The cutoff-one spectrum on unit products, reindexed with the actual
short divisor on the outside and the long prime on the inside. -/
theorem unitLongPrimePairSpectrum_eq_nested (n V Q : ℕ) (hQ : 0 < Q) (hQV : Q ≤ V) (t : ℝ) :
    residualPolynomial (Finset.range (n + 1))
      (fun k => ((∑ dm ∈ unitLongPrimePairs V k Q, -Real.log (dm.2 : ℝ) : ℝ) : ℂ)) t =
      -∑ d ∈ (Finset.Ioc 1 n).filter (fun d => d.Coprime Q),
        ∑ p ∈ (Finset.Ioc V (n / d)).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (((d * p : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  let e (k : ℕ) := Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
  let F (k d p : ℕ) : ℂ :=
    if 1 < d ∧ V < p ∧ p.Prime ∧ (d * p).Coprime Q then -(Real.log (p : ℝ) : ℂ) * e k else 0
  have hOuter : ((Finset.Icc 1 n).filter (fun d => 1 < d ∧ d.Coprime Q)) =
      (Finset.Ioc 1 n).filter (fun d => d.Coprime Q) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · exact fun ⟨⟨_, hdN⟩, hd, hc⟩ => ⟨⟨hd, hdN⟩, hc⟩
    · exact fun ⟨⟨hd, hdN⟩, hc⟩ => ⟨⟨hd.le, hdN⟩, hd, hc⟩
  have hInner (d : ℕ) : ((Finset.Icc 1 (n / d)).filter (fun p => V < p ∧ p.Prime)) =
      (Finset.Ioc V (n / d)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · exact fun ⟨⟨_, hpN⟩, hpV, hp⟩ => ⟨⟨hpV, hpN⟩, hp⟩
    · exact fun ⟨⟨hpV, hpN⟩, hp⟩ => ⟨⟨hp.one_lt.le, hpN⟩, hpV, hp⟩
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ∑ dm ∈ k.divisorsAntidiagonal, F k dm.1 dm.2 := by
      rw [residualPolynomial_eq_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Complex.ofReal_sum, Finset.sum_mul, unitLongPrimePairs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro dm _
      by_cases h : 1 < dm.1 ∧ V < dm.2 ∧ dm.2.Prime ∧ (dm.1 * dm.2).Coprime Q
      · simp only [F, e, ite_eq_left h, Complex.ofReal_neg]
      · simp only [F, ite_eq_right h]
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ dm ∈ k.divisorsAntidiagonal, F k dm.1 dm.2 := by
      symm
      apply Finset.sum_subset
      · intro k hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
      · intro k hk hk'
        have hkN := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hk0 : k = 0 := by
          by_contra hnz
          exact hk' (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hnz, hkN⟩)
        simp [hk0]
    _ = ∑ dm ∈ Vaughan.hyperbola n, F (dm.1 * dm.2) dm.1 dm.2 := Vaughan.sum_divisor_fibers n F
    _ = ∑ d ∈ Finset.Icc 1 n, ∑ p ∈ Finset.Icc 1 (n / d), F (d * p) d p :=
      Vaughan.sum_hyperbola_eq_nested n (fun d p => F (d * p) d p)
    _ = ∑ d ∈ (Finset.Icc 1 n).filter (fun d => 1 < d ∧ d.Coprime Q),
        ∑ p ∈ (Finset.Icc 1 (n / d)).filter (fun p => V < p ∧ p.Prime),
          -((Real.log (p : ℝ) : ℂ) * e (d * p)) := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : 1 < d ∧ d.Coprime Q
      · rw [ite_eq_left hd]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : V < p ∧ p.Prime
        · have hc : (d * p).Coprime Q :=
            (long_prime_mul_coprime_iff hQ hp.2 (hQV.trans_lt hp.1)).mpr hd.2
          dsimp only [F]
          rw [ite_eq_left ⟨hd.1, hp.1, hp.2, hc⟩, ite_eq_left hp, neg_mul]
        · have hbad : ¬ (1 < d ∧ V < p ∧ p.Prime ∧ (d * p).Coprime Q) :=
            fun h => hp ⟨h.2.1, h.2.2.1⟩
          dsimp only [F]
          rw [ite_eq_right hbad, ite_eq_right hp]
      · rw [ite_eq_right hd]
        apply Finset.sum_eq_zero
        intro p _
        have hbad : ¬ (1 < d ∧ V < p ∧ p.Prime ∧ (d * p).Coprime Q) :=
          fun h => hd ⟨h.1, (Nat.coprime_mul_iff_left.mp h.2.2.2).1⟩
        dsimp only [F]
        rw [ite_eq_right hbad]
    _ = _ := by simp only [hOuter, hInner, Finset.sum_neg_distrib, e]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.nearRoot_extraModulus_le_longCutoff
#print axioms Goldbach.PrivateResearch.long_prime_mul_coprime_iff
#print axioms Goldbach.PrivateResearch.unitLongPrimePairSpectrum_eq_nested
