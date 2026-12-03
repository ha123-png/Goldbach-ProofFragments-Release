import StaticPrimitivePrimePairBudget
import OddFactorPrimitiveDensity
import RetainedPrimeCharacterLargeValues
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open Finset
open BombieriVinogradov.LargeSieve (primitiveCharacters)

namespace Goldbach.PrivateResearch

private theorem sum_Ioc_inv_sq_le (Q n : ℕ) :
    (∑ k ∈ Ioc Q n, 1 / (k : ℝ) ^ 2) ≤ 2 / ((Q : ℝ) + 1) := by
  let f (k : ℕ) : ℝ := 2 / (k : ℝ)
  by_cases h : Q ≤ n
  · have hIco : Ioc Q n = Ico (Q + 1) (n + 1) := by
      ext k
      simp only [mem_Ico, mem_Ioc]
      omega
    calc
      _ ≤ ∑ k ∈ Ioc Q n, (f k - f (k + 1)) := by
        apply sum_le_sum
        intro k hk
        have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr ((Nat.zero_le Q).trans_lt (mem_Ioc.mp hk).1)
        have hk₁ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        simp only [f, Nat.cast_add, Nat.cast_one]
        field_simp
        nlinarith only [hk₀, (show (1 : ℝ) ≤ k from
          Nat.one_le_cast.mpr (Nat.succ_le_of_lt ((Nat.zero_le Q).trans_lt (mem_Ioc.mp hk).1)))]
      _ = f (Q + 1) - f (n + 1) := by
        rw [hIco]
        have hle := Nat.succ_le_succ h
        rw [sum_Ico_eq_sub _ hle]
        have ht (b : ℕ) : (∑ k ∈ range b, (f k - f (k + 1))) = f 0 - f b := by
          induction b with
          | zero => simp
          | succ b ih =>
            rw [sum_range_succ, ih]
            ring
        rw [ht, ht]
        ring
      _ ≤ _ := by
        simp only [f, Nat.cast_add, Nat.cast_one]
        have hn : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
        linarith only [hn]
  · rw [Ioc_eq_empty (show ¬ Q < n from fun hlt => h hlt.le), sum_empty]
    positivity

/-- Reindex long denominators divisible by a fixed conductor by the cofactor. -/
private theorem longMultiples_eq_image (Q n : ℕ) {s : ℕ} (hs : 0 < s) :
    (Ioc Q n).filter (fun q => s ∣ q) =
      (Ioc (Q / s) (n / s)).image (fun k => s * k) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq, k, rfl⟩ := mem_filter.mp hq
    have hBounds := mem_Ioc.mp hq
    refine mem_image.mpr ⟨k, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hs).mpr (by simpa only [mul_comm] using hBounds.1)
    · exact (Nat.le_div_iff_mul_le hs).mpr (by simpa only [mul_comm] using hBounds.2)
  · intro hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    have hBounds := mem_Ioc.mp hk
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right s k⟩
    · simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul hs).mp hBounds.1
    · simpa only [mul_comm] using (Nat.le_div_iff_mul_le hs).mp hBounds.2

/-- Finite long-row dispersion of the Gauss weight of a fixed original conductor.
The logarithm is an explicit, uniform bound for the cofactor totient ratio. -/
theorem static_longGauss_conductor_weight_le (Q n : ℕ) {s : ℕ} (hs : 0 < s) :
    (∑ q ∈ (Ioc Q n).filter (fun q => s ∣ q),
        staticDirichletWidth n q * ((s : ℝ) / q.totient)) ≤
      (4 * (1 + (Nat.log 2 n : ℝ)) / (((n : ℝ) + 1) * ((Q : ℝ) + 1))) *
        ((s : ℝ) / s.totient) := by
  classical
  let L : ℝ := 1 + (Nat.log 2 n : ℝ)
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsφ : (0 : ℝ) < s.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hs)
  have hnR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hL : 0 ≤ L := by positivity
  have hqdiv : (Q : ℝ) + 1 ≤ (s : ℝ) * (((Q / s : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show Q + 1 ≤ s * (Q / s + 1) from by
      have h := Nat.lt_mul_div_succ Q hs
      omega)
  rw [longMultiples_eq_image Q n hs, sum_image]
  · calc
      _ ≤ ∑ k ∈ Ioc (Q / s) (n / s),
          (2 * L / (((n : ℝ) + 1) * s.totient)) * (1 / (k : ℝ) ^ 2) := by
        apply sum_le_sum
        intro k hk
        have hk₀ : 0 < k := (Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1
        have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk₀
        have hkφ : (0 : ℝ) < k.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk₀)
        have hkN : k ≤ n := (mem_Ioc.mp hk).2.trans (Nat.div_le_self _ _)
        have hlog : (Nat.log 2 k : ℝ) ≤ Nat.log 2 n := by
          exact_mod_cast Nat.log_mono_right hkN
        have hratio : (k : ℝ) / k.totient ≤ L :=
          (totient_ratio_le_one_add_natLog hk₀).trans (add_le_add_right hlog 1)
        have hφ : (s.totient : ℝ) * k.totient ≤ (s * k).totient := by
          exact_mod_cast Nat.totient_super_multiplicative s k
        have hlhs :
            staticDirichletWidth n (s * k) * ((s : ℝ) / (s * k).totient) =
              2 / (((n : ℝ) + 1) * k) * (1 / ((s * k).totient : ℝ)) := by
          unfold staticDirichletWidth
          push_cast
          field_simp
        rw [hlhs]
        calc
          _ ≤ 2 / (((n : ℝ) + 1) * k) * (1 / ((s.totient : ℝ) * k.totient)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos hsφ hkφ) hφ) (by positivity)
          _ = (2 / (((n : ℝ) + 1) * s.totient)) *
                ((k : ℝ) / k.totient) * (1 / (k : ℝ) ^ 2) := by field_simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc
              _ ≤ (2 / (((n : ℝ) + 1) * s.totient)) * L :=
                mul_le_mul_of_nonneg_left hratio (by positivity)
              _ = _ := by ring
      _ ≤ (2 * L / (((n : ℝ) + 1) * s.totient)) *
          (2 / (((Q / s : ℕ) : ℝ) + 1)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le (Q / s) (n / s)) (by positivity)
      _ ≤ (2 * L / (((n : ℝ) + 1) * s.totient)) *
          (2 * ((s : ℝ) / ((Q : ℝ) + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hk : 0 < ((Q / s : ℕ) : ℝ) + 1 := by positivity
        field_simp
        linarith only [hqdiv]
      _ = _ := by dsimp [L]; field_simp; ring
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hs hab

/-- The retained real prime mass on the nonunits of a positive modulus is at
most the logarithm of that modulus. -/
theorem retainedPrime_nonunit_log_mass_le (n q : ℕ) (hq : 0 < q) :
    (∑ p ∈ (cubeRetainedPrimes n).filter (fun p => p ∣ q), Real.log p) ≤ Real.log q := by
  have hsub : (cubeRetainedPrimes n).filter (fun p => p ∣ q) ⊆ q.primeFactors := by
    intro p hp
    have hprime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2.1
    exact Nat.mem_primeFactors.mpr ⟨hprime, (mem_filter.mp hp).2, hq.ne'⟩
  calc
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.log_natCast_nonneg _)
    _ = Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ _ := by
      apply Real.log_le_log
      · exact Nat.cast_pos.mpr (prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors hp))
      · exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

/-- The discrepancy between the original prime character sum and its
induction to a larger modulus comes only from primes dividing that modulus. -/
theorem retainedPrimeCharacterSum_changeLevel_sub_norm_le (n : ℕ) {s q : ℕ}
    (hq : 0 < q) (hsq : s ∣ q) (χ : DirichletCharacter ℂ s) :
    ‖retainedPrimeCharacterSum n χ -
      retainedPrimeCharacterSum n (χ.changeLevel hsq)‖ ≤ Real.log q := by
  have hterm (p : ℕ) (hp : p ∈ cubeRetainedPrimes n) :
      (Real.log p : ℂ) * χ (p : ZMod s) -
          (Real.log p : ℂ) * χ.changeLevel hsq (p : ZMod q) =
        if p ∣ q then (Real.log p : ℂ) * χ (p : ZMod s) else 0 := by
    by_cases h : p ∣ q
    · have hnunit : ¬ IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_left h]
        exact ((mem_filter.mp hp).2.1).ne_one
      simp only [ite_eq_left h, MulChar.map_nonunit _ hnunit, mul_zero, sub_zero]
    · have hc : p.Coprime q := (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr h
      have hi : IsCoprime (p : ℤ) (q : ℤ) := by
        simpa [Int.isCoprime_iff_nat_coprime] using hc
      have he := χ.changeLevel_eq_cast_of_dvd' hsq hi
      push_cast at he
      rw [he, sub_self, ite_eq_right h]
  unfold retainedPrimeCharacterSum
  rw [← sum_sub_distrib, sum_congr rfl hterm, ← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ (cubeRetainedPrimes n).filter (fun p => p ∣ q), Real.log p := by
      apply sum_le_sum
      intro p _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact mul_le_of_le_one_right (Real.log_natCast_nonneg _) (χ.norm_le_one _)
    _ ≤ _ := retainedPrime_nonunit_log_mass_le n q hq

/-- Any nonnegative retained mass on original conductors can be summed first
over the long modulus rows or over the conductors. -/
theorem static_longGauss_weighted_mass_le (Q n : ℕ) (X : ℕ → ℝ) (hX : ∀ s, 0 ≤ X s) :
    (∑ q ∈ Ioc Q n, staticDirichletWidth n q *
      ∑ s ∈ q.divisors, ((s : ℝ) / q.totient) * X s) ≤
    (4 * (1 + (Nat.log 2 n : ℝ)) / (((n : ℝ) + 1) * ((Q : ℝ) + 1))) *
      ∑ s ∈ Icc 1 n, ((s : ℝ) / s.totient) * X s := by
  classical
  have hDiv (q : ℕ) (hq : q ∈ Ioc Q n) :
      q.divisors = (Icc 1 n).filter (fun s => s ∣ q) := by
    have hq₀ : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1
    ext s
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hq₀,
      (Nat.le_of_dvd hq₀ h.1).trans (mem_Ioc.mp hq).2⟩, h.1⟩, fun h => ⟨h.2, hq₀.ne'⟩⟩
  calc
    _ = ∑ q ∈ Ioc Q n, ∑ s ∈ Icc 1 n,
          if s ∣ q then (staticDirichletWidth n q * ((s : ℝ) / q.totient)) * X s else 0 := by
        apply sum_congr rfl
        intro q hq
        rw [hDiv q hq, mul_sum, sum_filter]
        exact sum_congr rfl fun s _ => by split <;> simp [mul_assoc, *]
    _ = ∑ s ∈ Icc 1 n,
          (∑ q ∈ (Ioc Q n).filter (fun q => s ∣ q),
            staticDirichletWidth n q * ((s : ℝ) / q.totient)) * X s := by
        rw [sum_comm]
        apply sum_congr rfl
        intro s _
        rw [sum_mul, sum_filter]
    _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro s hs
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (static_longGauss_conductor_weight_le Q n (mem_Icc.mp hs).1) (hX s)

/-- The actual primitive retained prime coefficients above a threshold have
this finite transported Gauss budget over all long modulus rows. -/
theorem static_longGauss_primitive_large_values_le (Q n : ℕ) (hn : 1 ≤ n)
    {T : ℝ} (hT : 0 < T) :
    (∑ q ∈ Ioc Q n, staticDirichletWidth n q *
      ∑ s ∈ q.divisors, ((s : ℝ) / q.totient) *
        ∑ χ ∈ (primitiveCharacters s).filter (fun χ => T < ‖retainedPrimeCharacterSum n χ‖),
          ‖retainedPrimeCharacterSum n χ‖ ^ 2) ≤
    (4 * (1 + (Nat.log 2 n : ℝ)) / (((n : ℝ) + 1) * ((Q : ℝ) + 1))) *
      ((256 * (n : ℝ) ^ 2 * (Real.log 4 * n * Real.log n) ^ 2) / T ^ 2) := by
  classical
  refine (static_longGauss_weighted_mass_le Q n _ (fun _ => sum_nonneg (fun _ _ => sq_nonneg _))).trans ?_
  exact mul_le_mul_of_nonneg_left (retainedPrimeCharacter_large_values_energy_le n hn hT) (by positivity)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.static_longGauss_conductor_weight_le
#print axioms Goldbach.PrivateResearch.retainedPrime_nonunit_log_mass_le
#print axioms Goldbach.PrivateResearch.retainedPrimeCharacterSum_changeLevel_sub_norm_le
#print axioms Goldbach.PrivateResearch.static_longGauss_primitive_large_values_le

