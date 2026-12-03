import FrozenFareyMeanBudget
import Mathlib.NumberTheory.DirichletCharacter.Basic

open Finset

namespace Goldbach.PrivateResearch

private def retainedPrimeProductPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  cubeRetainedPrimes n ×ˢ cubeRetainedPrimes n

private def primePairProduct (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) * (z.2 : ℤ)

private def retainedPrimeProductFiber (n : ℕ) (m : ℤ) : Finset (ℕ × ℕ) :=
  (retainedPrimeProductPairs n).filter (fun z => primePairProduct z = m)

private theorem retainedPrimeProduct_mem_interval {n : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ retainedPrimeProductPairs n) :
    primePairProduct z ∈ Ioc (0 : ℤ) ((n ^ 2 : ℕ) : ℤ) := by
  obtain ⟨hp, hl⟩ := mem_product.mp hz
  obtain ⟨hp', hP, _⟩ := mem_filter.mp hp
  obtain ⟨hl', hL, _⟩ := mem_filter.mp hl
  refine mem_Ioc.mpr ⟨?_,?_⟩
  · unfold primePairProduct
    exact_mod_cast Nat.mul_pos hP.pos hL.pos
  · unfold primePairProduct
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul (Nat.le_of_lt_succ (mem_range.mp hp'))
      (Nat.le_of_lt_succ (mem_range.mp hl'))

private theorem prime_product_ordered_unique {p l r s : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (h : p * l = r * s) :
    (p,l) = (r,s) ∨ (p,l) = (s,r) := by
  have hD : p ∣ r * s := ⟨l,h.symm⟩
  rcases hp.dvd_mul.mp hD with hR | hS
  · have hrp := (Nat.prime_dvd_prime_iff_eq hp hr).mp hR
    subst r
    exact Or.inl (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos h))
  · have hsp := (Nat.prime_dvd_prime_iff_eq hp hs).mp hS
    subst s
    exact Or.inr (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_comm r p))))

private theorem retainedPrimeProductFiber_card_le_two (n : ℕ) (m : ℤ) :
    (retainedPrimeProductFiber n m).card ≤ 2 := by
  let F := retainedPrimeProductFiber n m
  by_cases hF : F.Nonempty
  · obtain ⟨⟨r,s⟩,hrs⟩ := hF
    have hSub : F ⊆ {(r,s),(s,r)} := by
      rintro ⟨p,l⟩ hpl
      obtain ⟨hrs',hrseq⟩ := mem_filter.mp hrs
      obtain ⟨hpl',hpleq⟩ := mem_filter.mp hpl
      have hp := (mem_filter.mp (mem_product.mp hpl').1).2.1
      have hr := (mem_filter.mp (mem_product.mp hrs').1).2.1
      have hs := (mem_filter.mp (mem_product.mp hrs').2).2.1
      have he : p * l = r * s := by
        have h := hpleq.trans hrseq.symm
        unfold primePairProduct at h
        exact_mod_cast h
      simpa only [mem_insert, mem_singleton] using prime_product_ordered_unique hp hr hs he
    exact (card_le_card hSub).trans (by simpa only [card_singleton] using card_insert_le (r,s) ({(s,r)} : Finset (ℕ × ℕ)))
  · rw [show retainedPrimeProductFiber n m = ∅ from not_nonempty_iff_eq_empty.mp hF]
    simp

private noncomputable def primePairLogWeight (z : ℕ × ℕ) : ℝ :=
  Real.log z.1 * Real.log z.2

/-- Coefficient of the ordered semiprime convolution of the exact frozen
prime spectrum. -/
noncomputable def retainedPrimeSemiprimeCoefficient (n : ℕ) (m : ℤ) : ℝ :=
  ∑ z ∈ retainedPrimeProductFiber n m, primePairLogWeight z

/-- Unique factorization costs at most two in the squared coefficient mass. -/
theorem retainedPrimeSemiprimeCoefficient_norm_sq_le (n : ℕ) :
    (∑ m ∈ Ioc (0 : ℤ) ((n ^ 2 : ℕ) : ℤ), ‖(retainedPrimeSemiprimeCoefficient n m : ℂ)‖ ^ 2) ≤
      2 * (∑ p ∈ cubeRetainedPrimes n, (Real.log p) ^ 2) ^ 2 := by
  let B := Ioc (0 : ℤ) ((n ^ 2 : ℕ) : ℤ)
  let f := primePairLogWeight
  have hEach (m : ℤ) : ‖(retainedPrimeSemiprimeCoefficient n m : ℂ)‖ ^ 2 ≤
      2 * ∑ z ∈ retainedPrimeProductFiber n m, (f z) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold retainedPrimeSemiprimeCoefficient
    let Z := retainedPrimeProductFiber n m
    have hC : (Z.card : ℝ) ≤ 2 := by exact_mod_cast retainedPrimeProductFiber_card_le_two n m
    have hSchwarz := sum_mul_sq_le_sq_mul_sq Z (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hSchwarz
    exact hSchwarz.trans (mul_le_mul_of_nonneg_right hC (sum_nonneg (fun _ _ => sq_nonneg _)))
  calc
    _ ≤ ∑ m ∈ B, 2 * ∑ z ∈ retainedPrimeProductFiber n m, (f z) ^ 2 :=
      sum_le_sum (fun m _ => hEach m)
    _ = 2 * ∑ z ∈ retainedPrimeProductPairs n, (f z) ^ 2 := by
      rw [← mul_sum]
      exact congrArg (2 * ·) (sum_fiberwise_of_maps_to
        (fun z hz => retainedPrimeProduct_mem_interval hz) (fun z => (f z) ^ 2))
    _ = _ := by
      unfold retainedPrimeProductPairs
      rw [sum_product]
      simp only [f, primePairLogWeight, mul_pow, ← mul_sum, ← sum_mul, ← pow_two]

/-- Squaring the retained prime character sum changes it to the above
semiprime coefficient sequence on the interval (0,n^2]. -/
theorem retainedPrimeCharacterSum_sq_eq_semiprime {q : ℕ} (n : ℕ)
    (χ : DirichletCharacter ℂ q) :
    (∑ p ∈ cubeRetainedPrimes n, (Real.log p : ℂ) * χ (p : ZMod q)) ^ 2 =
      ∑ m ∈ Ioc (0 : ℤ) ((n ^ 2 : ℕ) : ℤ),
        (retainedPrimeSemiprimeCoefficient n m : ℂ) * χ (m : ZMod q) := by
  let k (z : ℕ × ℕ) := (primePairLogWeight z : ℂ) * χ (primePairProduct z : ZMod q)
  calc
    _ = ∑ z ∈ retainedPrimeProductPairs n, k z := by
      unfold retainedPrimeProductPairs
      rw [pow_two, sum_mul, sum_product]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      simp only [k, primePairLogWeight, primePairProduct, Complex.ofReal_mul,
        Int.cast_mul, Int.cast_natCast, map_mul]
      ring
    _ = ∑ m ∈ Ioc (0 : ℤ) ((n ^ 2 : ℕ) : ℤ), ∑ z ∈ retainedPrimeProductFiber n m, k z :=
      (sum_fiberwise_of_maps_to (fun _ hz => retainedPrimeProduct_mem_interval hz) k).symm
    _ = _ := by
      apply sum_congr rfl
      intro m _
      rw [retainedPrimeSemiprimeCoefficient, Complex.ofReal_sum, sum_mul]
      apply sum_congr rfl
      intro z hz
      have he : primePairProduct z = m := (mem_filter.mp hz).2
      simp only [k,he]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.retainedPrimeSemiprimeCoefficient_norm_sq_le
#print axioms Goldbach.PrivateResearch.retainedPrimeCharacterSum_sq_eq_semiprime

