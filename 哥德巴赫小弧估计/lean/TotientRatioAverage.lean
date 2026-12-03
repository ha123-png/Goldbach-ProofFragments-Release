import NearRootRationalModel
import Mathlib.Analysis.PSeries

open Finset

namespace Goldbach.PrivateResearch

private theorem totientRatio_eq_sum_squarefree_divisors {q : ℕ} (hq : 0 < q) :
    (q : ℝ) / q.totient = ∑ d ∈ q.divisors with Squarefree d, 1 / (d.totient : ℝ) := by
  classical
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hFactor (p : ℕ) (hp : p ∈ q.primeFactors) : 1 < (p : ℝ) :=
    Nat.one_lt_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt
  have hProd : 0 < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    prod_pos fun p hp => sub_pos.mpr (hFactor p hp)
  have hEuler : (q.totient : ℝ) * (∏ p ∈ q.primeFactors, (p : ℝ)) =
      (q : ℝ) * (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.totient_mul_prod_primeFactors q)
    push_cast at h
    rw [h]
    congr 1
    apply prod_congr rfl
    intro p hp
    exact Nat.cast_sub (Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  calc
    _ = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) :=
      (div_eq_div_iff hφ.ne' hProd.ne').mpr (by linarith only [hEuler])
    _ = ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      rw [← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      field_simp [sub_ne_zero.mpr (hFactor p hp).ne']
      ring
    _ = _ := by
      rw [prod_one_add, Nat.sum_divisors_filter_squarefree hq.ne', Nat.factors_eq]
      apply sum_congr rfl
      intro s hs
      have hPrime (p : ℕ) (hp : p ∈ s) : p.Prime :=
        Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
      have hProdNat : 0 < ∏ p ∈ s, p := prod_pos (fun p hp => (hPrime p hp).pos)
      have hTotient : (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
        rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hPrime,
          Nat.div_self hProdNat, one_mul]
      rw [s.prod_val, Function.id_def, hTotient, prod_div_distrib]
      simp only [prod_const_one, Nat.cast_prod]
      congr 1
      exact prod_congr rfl (fun p hp => (Nat.cast_sub (hPrime p hp).one_lt.le).symm)

/-- The ratio of a positive denominator to its totient has bounded mean. -/
theorem sum_totientRatio_le_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, (∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient) ≤ C * Q := by
  classical
  obtain ⟨C, hC, hTau⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 2) (by norm_num)
  let dWeight (d : ℕ) : ℝ := 1 / (d.totient : ℝ)
  let pWeight (d : ℕ) : ℝ := (d : ℝ) ^ (-3 / 2 : ℝ)
  let K := ∑' d : ℕ, pWeight d
  have hSum : Summable pWeight := Real.summable_nat_rpow.mpr (by norm_num)
  have hK : 1 ≤ K := by
    simpa [pWeight, K] using
      (hSum.sum_le_tsum ({1} : Finset ℕ) (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _))
  refine ⟨C * K, mul_pos hC (zero_lt_one.trans_le hK), ?_⟩
  intro Q
  have hWeight (d : ℕ) (hd : 0 < d) : dWeight d / d ≤ C * pWeight d := by
    have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hφ : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
    have hDiv : dWeight d ≤ (d.divisors.card : ℝ) / d := by
      unfold dWeight
      apply (div_le_div_iff₀ hφ hdR).mpr
      rw [one_mul, mul_comm]
      exact_mod_cast le_totient_mul_divisorCard hd
    calc
      _ ≤ ((d.divisors.card : ℝ) / d) / d := div_le_div_of_nonneg_right hDiv hdR.le
      _ ≤ (C * (d : ℝ) ^ (1 / 2 : ℝ) / d) / d :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hTau d hd.ne') hdR.le) hdR.le
      _ = C * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 : ℝ) / (d : ℝ) ^ (1 : ℝ)) := by
        simp only [Real.rpow_one, mul_div_assoc]
      _ = _ := by
        rw [← Real.rpow_sub hdR, ← Real.rpow_sub hdR]
        unfold pWeight
        norm_num
  have hDivisorFilter (q : ℕ) (hq : q ∈ Icc 1 Q) :
      q.divisors = (Icc 1 Q).filter (fun d => d ∣ q) := by
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hq1, (Nat.le_of_dvd hq1 hd).trans hqQ⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  have hDivisorCard (d : ℕ) :
      ((Icc 1 Q).filter (fun q => d ∣ q)).card = Q / d := by
    rw [← Nat.card_multiples' Q d]
    congr 1
    ext q
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, dWeight d := by
      apply sum_le_sum
      intro q hq
      rw [totientRatio_eq_sum_squarefree_divisors (mem_Icc.mp hq).1]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by
        positivity)
    _ = ∑ q ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q, if d ∣ q then dWeight d else 0 := by
      exact sum_congr rfl (fun q hq => by rw [hDivisorFilter q hq, sum_filter])
    _ = ∑ d ∈ Icc 1 Q, ((Q / d : ℕ) : ℝ) * dWeight d := by
      rw [sum_comm]
      exact sum_congr rfl (fun d _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, hDivisorCard])
    _ ≤ ∑ d ∈ Icc 1 Q, (Q : ℝ) * (C * pWeight d) := by
      apply sum_le_sum
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      calc
        _ ≤ ((Q : ℝ) / d) * dWeight d :=
          mul_le_mul_of_nonneg_right (Nat.cast_div_le) (by unfold dWeight; positivity)
        _ = (Q : ℝ) * (dWeight d / d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hWeight d hd0) (Nat.cast_nonneg Q)
    _ = ((Q : ℝ) * C) * ∑ d ∈ Icc 1 Q, pWeight d := by
      simp only [mul_assoc, mul_sum]
    _ ≤ ((Q : ℝ) * C) * K :=
      mul_le_mul_of_nonneg_left (hSum.sum_le_tsum _ (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _))
        (by positivity)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_totientRatio_le_linear
