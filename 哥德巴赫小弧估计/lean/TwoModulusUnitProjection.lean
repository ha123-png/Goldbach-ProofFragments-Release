import NearRootNonunitInputs
import SmallExtraModulusProjection
import Mathlib.Tactic.Ring

namespace Goldbach.PrivateResearch

/-- Type I bounds transfer to the coefficients coprime to `q * W`. The two
projections can use arbitrary positive moduli, including overlapping factors. -/
theorem norm_coprime_product_polynomial_le_of_small_extra_modulus
    (I : Finset ℕ) (F : ℕ → ℂ) (t R C : ℝ) {a q W n : ℕ}
    (hq : 0 < q) (hW : 0 < W) (ha : a.Coprime q) (hH : 2 * W * q ≤ n)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hLocal : ∀ (x : ℝ) (c : ℤ) (r : ℕ), 0 < r → r ≤ n → IsCoprime c (r : ℤ) →
      |x - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 →
      ‖residualPolynomial I F x‖ ≤ C * ((n : ℝ) / r + R + r)) :
    ‖residualPolynomial (I.filter fun k => k.Coprime (q * W)) F t‖ ≤
      2 * (W : ℝ) * (W.divisors.card : ℝ) * C *
        (((n : ℝ) / q + R + q) + (q.divisors.card : ℝ) *
          (((n : ℝ) / q) * (q.divisors.card : ℝ) + R + q)) := by
  let S := I.filter fun k => k.Coprime W
  let CW := 2 * (W : ℝ) * (W.divisors.card : ℝ) * C
  have hCW : 0 ≤ CW := by dsimp only [CW]; positivity
  have hWLocal (x : ℝ) (c : ℤ) (r : ℕ) (hr : 0 < r) (hrq : r ≤ q)
      (hc : IsCoprime c (r : ℤ)) (hx : |x - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
      ‖residualPolynomial S F x‖ ≤ CW * ((n : ℝ) / r + R + r) :=
    norm_coprime_polynomial_le_of_small_extra_modulus I F x R C hr hW hc
      ((Nat.mul_le_mul_left (2 * W) hrq).trans hH) hR hC hx hLocal
  have hfull : ‖residualPolynomial S F t‖ ≤ CW * ((n : ℝ) / q + R + q) :=
    hWLocal t (a : ℤ) q hq le_rfl ha.isCoprime (by simpa only [Int.cast_natCast] using hApprox)
  have hnon := norm_noncoprime_polynomial_le_of_farey S F t (n : ℝ) R CW
    hq ha (Nat.cast_nonneg n) hR hCW hApprox hWLocal
  have hfilter : S.filter (fun k => k.Coprime q) = I.filter (fun k => k.Coprime (q * W)) := by
    ext k
    simp only [S, Finset.mem_filter, Nat.coprime_mul_iff_right]
    tauto
  have hsplit : residualPolynomial (I.filter fun k => k.Coprime (q * W)) F t =
      residualPolynomial S F t - residualPolynomial (S.filter fun k => ¬ k.Coprime q) F t := by
    rw [← hfilter]
    apply eq_sub_of_add_eq
    simp only [residualPolynomial_eq_sum]
    exact Finset.sum_filter_add_sum_filter_not S _ _
  rw [hsplit]
  calc
    _ ≤ ‖residualPolynomial S F t‖ + ‖residualPolynomial (S.filter fun k => ¬ k.Coprime q) F t‖ :=
      norm_sub_le _ _
    _ ≤ _ := (add_le_add hfull hnon).trans_eq (by dsimp only [CW]; ring)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_coprime_product_polynomial_le_of_small_extra_modulus
