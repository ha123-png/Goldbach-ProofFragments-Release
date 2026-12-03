import FejerMangoldtCorrelationLimit
import Mathlib.NumberTheory.Primorial
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Filter Finset
open scoped Topology

namespace Goldbach.PrivateResearch

private noncomputable def hardyLittlewoodPrimeIncrement (h : ℤ) (p : ℕ) : ℂ :=
  (if p ∣ h.natAbs then (p : ℂ) - 1 else -1) / ((p : ℂ) - 1) ^ 2

/-- The Euler factor at a prime for the two-point Hardy–Littlewood series. -/
noncomputable def hardyLittlewoodLocalFactor (h : ℤ) (p : ℕ) : ℂ :=
  1 + hardyLittlewoodPrimeIncrement h p

theorem hardyLittlewoodLocalFactor_eq (h : ℤ) {p : ℕ} (hp : p.Prime) :
    hardyLittlewoodLocalFactor h p =
      if p ∣ h.natAbs then 1 + 1 / ((p : ℂ) - 1) else 1 - 1 / ((p : ℂ) - 1) ^ 2 := by
  have hp₁ : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  by_cases hd : p ∣ h.natAbs
  · simp only [hardyLittlewoodLocalFactor, hardyLittlewoodPrimeIncrement, ite_eq_left hd]
    field_simp [hp₁, pow_two]
  · simp only [hardyLittlewoodLocalFactor, hardyLittlewoodPrimeIncrement, ite_eq_right hd,
      neg_div, sub_eq_add_neg]

private theorem complex_totient_eq_primeFactors_prod {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℂ) = ∏ p ∈ q.primeFactors, ((p : ℂ) - 1) := by
  have hNat : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_prod_factorization hq.ne_zero]
    apply prod_congr rfl
    intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    simp [Nat.factorization_eq_one_of_squarefree hq hpPrime (Nat.dvd_of_mem_primeFactors hp)]
  rw [hNat, Nat.cast_prod]
  exact prod_congr rfl fun _ hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le

private theorem complex_moebius_eq_primeFactors_prod {q : ℕ} (hq : Squarefree q) :
    (ArithmeticFunction.moebius q : ℂ) = ∏ _p ∈ q.primeFactors, (-1 : ℂ) := by
  rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hq, Int.cast_prod]
  apply prod_congr rfl
  intro p hp
  rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp), Int.cast_neg, Int.cast_one]

private theorem mangoldtDenominatorTerm_eq_primeFactors_prod (h : ℤ) {q : ℕ} (hq : Squarefree q) :
    mangoldtDenominatorTerm h q = ∏ p ∈ q.primeFactors, hardyLittlewoodPrimeIncrement h p := by
  let k := h.natAbs
  let d := q.gcd k
  let r := q / d
  have hdq : d ∣ q := Nat.gcd_dvd_left q k
  have hdk : d ∣ k := Nat.gcd_dvd_right q k
  have hrq : r ∣ q := Nat.div_dvd_of_dvd hdq
  have hd : Squarefree d := Squarefree.squarefree_of_dvd hdq hq
  have hr : Squarefree r := Squarefree.squarefree_of_dvd hrq hq
  have hqr : q = d * r := (Nat.mul_div_cancel' hdq).symm
  have hCop : r.Coprime k := Nat.coprime_div_gcd_of_squarefree hq
  have hdFactors : d.primeFactors = q.primeFactors.filter (fun p => p ∣ k) := by
    rw [← Nat.primeFactors_filter_dvd_of_dvd hq.ne_zero hdq]
    apply filter_congr
    intro p hp
    simp only [d, Nat.dvd_gcd_iff, Nat.dvd_of_mem_primeFactors hp, true_and]
  have hrFactors : r.primeFactors = q.primeFactors.filter (fun p => ¬p ∣ k) := by
    ext p
    simp only [Nat.mem_primeFactors, mem_filter]
    constructor
    · rintro ⟨hp, hpr, _⟩
      exact ⟨⟨hp, hpr.trans hrq, hq.ne_zero⟩, hp.coprime_iff_not_dvd.mp (hCop.coprime_dvd_left hpr)⟩
    · rintro ⟨⟨hp, hpq, _⟩, hn⟩
      have hpdr : p ∣ d * r := hqr ▸ hpq
      exact ⟨hp, (hp.dvd_mul.mp hpdr).resolve_left (fun hpd => hn (hpd.trans hdk)), hr.ne_zero⟩
  rw [mangoldtDenominatorTerm_eq_of_squarefree h hq]
  change ((d.totient : ℂ) * (ArithmeticFunction.moebius r : ℂ)) / (q.totient : ℂ) ^ 2 = _
  rw [complex_totient_eq_primeFactors_prod hd, complex_totient_eq_primeFactors_prod hq,
    complex_moebius_eq_primeFactors_prod hr, hdFactors, hrFactors, ← Finset.prod_ite,
    ← Finset.prod_pow, ← Finset.prod_div_distrib]
  rfl

/-- The Euler product over a finite prime set equals the exact sum over all
denominators dividing the product of the selected primes. -/
theorem finite_hardyLittlewoodEulerProduct_eq_sum_divisors (h : ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, hardyLittlewoodLocalFactor h p) =
      ∑ q ∈ (∏ p ∈ P, p).divisors, mangoldtDenominatorTerm h q := by
  let D := ∏ p ∈ P, p
  have hD : Squarefree D := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun a ha b hb hab => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP a ha) (hP b hb)).mpr hab))
    (fun p hp => (hP p hp).squarefree)
  have hdFactors : D.primeFactors = P := Nat.primeFactors_prod hP
  let f := ArithmeticFunction.prodPrimeFactors (hardyLittlewoodPrimeIncrement h)
  have hf : f.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  calc
    _ = ∏ p ∈ D.primeFactors, (1 + f p) := by
      rw [hdFactors]
      apply prod_congr rfl
      intro p hp
      simp [hardyLittlewoodLocalFactor, f, ArithmeticFunction.prodPrimeFactors_apply (hP p hp).ne_zero,
        (hP p hp).primeFactors]
    _ = ∑ q ∈ D.divisors, f q := hf.prodPrimeFactors_one_add_of_squarefree hD
    _ = _ := by
      apply sum_congr rfl
      intro q hq
      have hqSq := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq) hD
      rw [mangoldtDenominatorTerm_eq_primeFactors_prod h hqSq]
      exact ArithmeticFunction.prodPrimeFactors_apply hqSq.ne_zero

private theorem finite_hardyLittlewoodEulerProduct_sub_cutoff (h : ℤ) (P : Finset ℕ) (Q : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hContains : Nat.primesLE Q ⊆ P) :
    (∏ p ∈ P, hardyLittlewoodLocalFactor h p) - smallDenominatorMangoldtCorrelation Q h =
      ∑ q ∈ (∏ p ∈ P, p).divisors.filter (fun q => Q < q), mangoldtDenominatorTerm h q := by
  let D := ∏ p ∈ P, p
  let L := D.divisors.filter (fun q => q ≤ Q)
  have hD : D ≠ 0 := (Finset.prod_pos fun p hp => (hP p hp).pos).ne'
  have hClip : L ⊆ Icc 1 Q := fun q hq =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  have hSharp : (∑ q ∈ L, mangoldtDenominatorTerm h q) =
      ∑ q ∈ Icc 1 Q, mangoldtDenominatorTerm h q := by
    apply sum_subset hClip
    intro q hq hOutside
    apply mangoldtDenominatorTerm_eq_zero_of_not_squarefree h
    intro hqSq
    have hqQ := (mem_Icc.mp hq).2
    have hPrimDvd : primorial Q ∣ D := by
      rw [primorial_eq_prod_primesLE]
      exact prod_dvd_prod_of_subset _ _ id hContains
    have hDvd : q ∣ D := (hqSq.dvd_primorial.trans (primorial_dvd_primorial hqQ)).trans hPrimDvd
    exact hOutside (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hDvd, hD⟩, hqQ⟩)
  have hSplit : (∑ q ∈ D.divisors, mangoldtDenominatorTerm h q) =
      (∑ q ∈ L, mangoldtDenominatorTerm h q) +
        ∑ q ∈ D.divisors.filter (fun q => Q < q), mangoldtDenominatorTerm h q := by
    simpa only [L, not_le] using
      (sum_filter_add_sum_filter_not D.divisors (fun q => q ≤ Q) (mangoldtDenominatorTerm h)).symm
  rw [finite_hardyLittlewoodEulerProduct_eq_sum_divisors h P hP,
    smallDenominatorMangoldtCorrelation_eq_denominator_sum, ← hSharp]
  change (∑ q ∈ D.divisors, mangoldtDenominatorTerm h q) - _ = _
  rw [hSplit, add_sub_cancel_left]

private theorem hasProd_hardyLittlewoodFactors_over_nat {h : ℤ} (hh : h ≠ 0) :
    HasProd (fun p : ℕ => if p.Prime then hardyLittlewoodLocalFactor h p else 1)
      (infiniteMangoldtCorrelation h) := by
  obtain ⟨C, _, hTail⟩ := sum_norm_mangoldtDenominatorTerm_tail_le
  have hCast : Tendsto (fun Q : ℕ => (Q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 49 / 50)).comp hCast
  have hZero : Tendsto (fun Q : ℕ => C * (h.natAbs : ℝ) * (Q : ℝ) ^ (-(49 / 50) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := C * (h.natAbs : ℝ))).mul hPow
  change Tendsto (fun S : Finset ℕ => ∏ p ∈ S, if p.Prime then hardyLittlewoodLocalFactor h p else 1)
    atTop (𝓝 (infiniteMangoldtCorrelation h))
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hNear := Metric.tendsto_nhds.1 (tendsto_smallDenominatorMangoldtCorrelation hh) (ε / 2) (half_pos hε)
  have hSmall := hZero.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨Q, hQ, hQNear, hQSmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and (hNear.and hSmall)).exists
  filter_upwards [eventually_ge_atTop (Nat.primesLE Q)] with S hQS
  let P := S.filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hContains : Nat.primesLE Q ⊆ P := fun p hp =>
    mem_filter.mpr ⟨hQS hp, (Nat.mem_primesLE.mp hp).2⟩
  have hProduct : (∏ p ∈ S, if p.Prime then hardyLittlewoodLocalFactor h p else 1) =
      ∏ p ∈ P, hardyLittlewoodLocalFactor h p := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hClose : dist (∏ p ∈ P, hardyLittlewoodLocalFactor h p) (smallDenominatorMangoldtCorrelation Q h) <
      ε / 2 := by
    rw [dist_eq_norm, finite_hardyLittlewoodEulerProduct_sub_cutoff h P Q hP hContains]
    exact (norm_sum_le _ _).trans_lt ((hTail _ Q h hQ hh (fun _ hq => (mem_filter.mp hq).2)).trans_lt hQSmall)
  rw [hProduct]
  exact (dist_triangle _ (smallDenominatorMangoldtCorrelation Q h) _).trans_lt
    ((add_lt_add hClose hQNear).trans_eq (add_halves ε))

/-- At every nonzero shift the actual denominator model converges to the
unconditional product of the classical local Euler factors. -/
theorem hasProd_hardyLittlewoodLocalFactors {h : ℤ} (hh : h ≠ 0) :
    HasProd (fun p : {p : ℕ // p.Prime} => hardyLittlewoodLocalFactor h p.val)
      (infiniteMangoldtCorrelation h) := by
  let f (p : ℕ) := if p.Prime then hardyLittlewoodLocalFactor h p else 1
  have hOne (p : ℕ) (hp : p ∉ Set.range (Subtype.val : {p : ℕ // p.Prime} → ℕ)) : f p = 1 := by
    exact ite_eq_right (fun hPrime => hp ⟨⟨p, hPrime⟩, rfl⟩)
  have hf : f ∘ (Subtype.val : {p : ℕ // p.Prime} → ℕ) = fun p => hardyLittlewoodLocalFactor h p.val := by
    funext p
    exact ite_eq_left p.property
  rw [← hf]
  exact (Subtype.val_injective.hasProd_iff hOne).mpr (hasProd_hardyLittlewoodFactors_over_nat hh)

theorem infiniteMangoldtCorrelation_eq_eulerProduct {h : ℤ} (hh : h ≠ 0) :
    infiniteMangoldtCorrelation h = ∏' p : {p : ℕ // p.Prime}, hardyLittlewoodLocalFactor h p.val :=
  (hasProd_hardyLittlewoodLocalFactors hh).tprod_eq.symm

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.hardyLittlewoodLocalFactor_eq
#print axioms Goldbach.PrivateResearch.finite_hardyLittlewoodEulerProduct_eq_sum_divisors
#print axioms Goldbach.PrivateResearch.hasProd_hardyLittlewoodLocalFactors
#print axioms Goldbach.PrivateResearch.infiniteMangoldtCorrelation_eq_eulerProduct
