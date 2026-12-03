import DivisibilityProjection
import FareySmallExtraShift
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Goldbach.PrivateResearch

/-- The unit coefficients are the Möbius combination including the unshifted
polynomial from the divisor `1`. -/
theorem coprime_polynomial_eq_shift_averages (I : Finset ℕ) (F : ℕ → ℂ)
    {W : ℕ} (hW : 0 < W) (t : ℝ) :
    residualPolynomial (I.filter fun k => k.Coprime W) F t =
      ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ((∑ j ∈ Finset.range d, residualPolynomial I F (t + j / (d : ℝ))) / (d : ℂ)) := by
  have hsplit : residualPolynomial (I.filter fun k => k.Coprime W) F t +
      residualPolynomial (I.filter fun k => ¬ k.Coprime W) F t = residualPolynomial I F t := by
    simp only [residualPolynomial_eq_sum]
    exact Finset.sum_filter_add_sum_filter_not I _ _
  have hOne : 1 ∈ W.divisors := Nat.mem_divisors.mpr ⟨one_dvd W, hW.ne'⟩
  apply eq_sub_of_add_eq at hsplit
  rw [hsplit, noncoprime_polynomial_eq_shift_averages I F hW, sub_neg_eq_add,
    ← Finset.sum_erase_add _ _ hOne]
  simp [add_comm]

private theorem norm_extra_shift_average_le (P : ℝ → ℂ) (t R C : ℝ)
    {a : ℤ} {q W n d : ℕ} (hq : 0 < q) (hW : 0 < W) (hd : 0 < d) (hdW : d ≤ W)
    (ha : IsCoprime a (q : ℤ)) (hH : 2 * W * q ≤ n) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hLocal : ∀ (x : ℝ) (c : ℤ) (r : ℕ), 0 < r → r ≤ n → IsCoprime c (r : ℤ) →
      |x - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 → ‖P x‖ ≤ C * ((n : ℝ) / r + R + r)) :
    ‖(∑ j ∈ Finset.range d, P (t + (j : ℝ) / d)) / (d : ℂ)‖ ≤
      2 * (W : ℝ) * C * ((n : ℝ) / q + R + q) := by
  let B := 2 * (W : ℝ) * C * ((n : ℝ) / q + R + q)
  have ha' : a.natAbs.Coprime q := by
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp ha
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hScale : (1 : ℝ) ≤ 2 * (W : ℝ) := by
    have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
    linarith
  have hEach (j : ℕ) : ‖P (t + (j : ℝ) / d)‖ ≤ B := by
    obtain ⟨c, r, hr, hc, hqr, hrq, hErr⟩ :=
      reduced_approximation_after_small_denominator_shift hq hd ha' hApprox (j : ℤ)
    have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hMul (m : ℕ) : 2 * d * m ≤ 2 * W * m :=
      Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hdW)
    have hrn : r ≤ n := (hrq.trans (hMul q)).trans hH
    have hc' : IsCoprime c (r : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)
    have hErr' : |t + (j : ℝ) / d - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 := by
      simpa only [Int.cast_natCast] using hErr
    have hInv : 1 / (r : ℝ) ≤ (2 * (W : ℝ)) / q := by
      rw [div_le_div_iff₀ hrR hqR, one_mul]
      exact_mod_cast hqr.trans (hMul r)
    have hnRatio : (n : ℝ) / r ≤ (2 * (W : ℝ)) * ((n : ℝ) / q) := calc
      _ = (n : ℝ) * (1 / (r : ℝ)) := by ring
      _ ≤ (n : ℝ) * ((2 * (W : ℝ)) / q) := mul_le_mul_of_nonneg_left hInv (Nat.cast_nonneg _)
      _ = _ := by ring
    have hRScale : R ≤ (2 * (W : ℝ)) * R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hScale hR
    have hrScale : (r : ℝ) ≤ (2 * (W : ℝ)) * q := by exact_mod_cast hrq.trans (hMul q)
    calc
      _ ≤ C * ((n : ℝ) / r + R + r) := hLocal _ c r hr hrn hc' hErr'
      _ ≤ C * ((2 * (W : ℝ)) * ((n : ℝ) / q) + (2 * (W : ℝ)) * R +
          (2 * (W : ℝ)) * q) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hnRatio hRScale) hrScale) hC
      _ = B := by dsimp only [B]; ring
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hdR).mpr
  calc
    _ ≤ ∑ j ∈ Finset.range d, ‖P (t + (j : ℝ) / d)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range d, B := Finset.sum_le_sum (fun j _ => hEach j)
    _ = B * (d : ℝ) := by simp [nsmul_eq_mul, mul_comm, B]

private theorem norm_extra_moebius_shift_averages_le (P : ℝ → ℂ) (t B : ℝ) {W : ℕ}
    (D : Finset ℕ) (hD : D ⊆ W.divisors) (hB : 0 ≤ B)
    (hLocal : ∀ d ∈ D, ‖(∑ j ∈ Finset.range d, P (t + (j : ℝ) / d)) / (d : ℂ)‖ ≤ B) :
    ‖∑ d ∈ D, (ArithmeticFunction.moebius d : ℂ) *
        ((∑ j ∈ Finset.range d, P (t + (j : ℝ) / d)) / (d : ℂ))‖ ≤
      (W.divisors.card : ℝ) * B := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ D, B := by
      apply Finset.sum_le_sum
      intro d hd
      have hMu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hMu).trans (hLocal d hd)
    _ = (D.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hD)) hB

/-- An extra modulus `W` can be independent of the denominator `q`. The local
bound is applied at new reduced approximants after the divisor shifts. -/
theorem norm_noncoprime_polynomial_le_of_small_extra_modulus (I : Finset ℕ) (F : ℕ → ℂ)
    (t R C : ℝ) {a : ℤ} {q W n : ℕ} (hq : 0 < q) (hW : 0 < W) (ha : IsCoprime a (q : ℤ))
    (hH : 2 * W * q ≤ n) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hLocal : ∀ (x : ℝ) (c : ℤ) (r : ℕ), 0 < r → r ≤ n → IsCoprime c (r : ℤ) →
      |x - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 →
      ‖residualPolynomial I F x‖ ≤ C * ((n : ℝ) / r + R + r)) :
    ‖residualPolynomial (I.filter fun k => ¬ k.Coprime W) F t‖ ≤
      2 * (W : ℝ) * (W.divisors.card : ℝ) * C * ((n : ℝ) / q + R + q) := by
  let B := 2 * (W : ℝ) * C * ((n : ℝ) / q + R + q)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  rw [noncoprime_polynomial_eq_shift_averages I F hW, norm_neg]
  calc
    _ ≤ (W.divisors.card : ℝ) * B := by
      apply norm_extra_moebius_shift_averages_le _ _ _ _ (Finset.erase_subset 1 _) hB
      intro d hd
      have hdDiv := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
      exact norm_extra_shift_average_le _ _ _ _ hq hW (Nat.pos_of_dvd_of_pos hdDiv hW)
        (Nat.le_of_dvd hW hdDiv) ha hH hR hC hApprox hLocal
    _ = _ := by dsimp only [B]; ring

/-- The same bound holds after keeping the coefficients coprime to `W`. -/
theorem norm_coprime_polynomial_le_of_small_extra_modulus (I : Finset ℕ) (F : ℕ → ℂ)
    (t R C : ℝ) {a : ℤ} {q W n : ℕ} (hq : 0 < q) (hW : 0 < W) (ha : IsCoprime a (q : ℤ))
    (hH : 2 * W * q ≤ n) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hLocal : ∀ (x : ℝ) (c : ℤ) (r : ℕ), 0 < r → r ≤ n → IsCoprime c (r : ℤ) →
      |x - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 →
      ‖residualPolynomial I F x‖ ≤ C * ((n : ℝ) / r + R + r)) :
    ‖residualPolynomial (I.filter fun k => k.Coprime W) F t‖ ≤
      2 * (W : ℝ) * (W.divisors.card : ℝ) * C * ((n : ℝ) / q + R + q) := by
  let B := 2 * (W : ℝ) * C * ((n : ℝ) / q + R + q)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  rw [coprime_polynomial_eq_shift_averages I F hW]
  calc
    _ ≤ (W.divisors.card : ℝ) * B := by
      apply norm_extra_moebius_shift_averages_le _ _ _ _ (Finset.Subset.rfl) hB
      intro d hd
      have hdDiv := Nat.dvd_of_mem_divisors hd
      exact norm_extra_shift_average_le _ _ _ _ hq hW (Nat.pos_of_dvd_of_pos hdDiv hW)
        (Nat.le_of_dvd hW hdDiv) ha hH hR hC hApprox hLocal
    _ = _ := by dsimp only [B]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_noncoprime_polynomial_le_of_small_extra_modulus
#print axioms Goldbach.PrivateResearch.norm_coprime_polynomial_le_of_small_extra_modulus
