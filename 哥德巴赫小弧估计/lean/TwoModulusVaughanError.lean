import NearRootNonunitVaughanTypeI
import TwoModulusUnitProjection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Goldbach.PrivateResearch

open OAI.Problem337

private theorem weightedSum_coprime_eq_weight (I : Finset ℕ) (m : ℕ)
    (w : ℕ → ℂ) (f : ArithmeticFunction ℝ) :
    Vaughan.weightedSum (I.filter fun k => k.Coprime m) w f =
      Vaughan.weightedSum I (fun k => if k.Coprime m then w k else 0) f := by
  rw [Vaughan.weightedSum, Vaughan.weightedSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.Coprime m <;> simp [hk]

private theorem norm_vaughan_sum_sub_coprime_typeII_le_of_typeI (n U V m : ℕ) (t : ℝ)
    (hn : 1 ≤ n) (hm : 0 < m) (first second : ℝ) :
    let I := Finset.Ioc 0 n
    let w := fun k : ℕ => RealPhase.phase (t * k)
    let units := I.filter fun k => k.Coprime m
    ‖Vaughan.weightedSum units w (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) *
      ArithmeticFunction.log)‖ ≤ first →
    ‖Vaughan.weightedSum units w (Vaughan.typeICoefficient U V * ζ)‖ ≤ second →
    ‖Vaughan.weightedSum I w Λ - Vaughan.weightedSum units w
        (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ)‖ ≤
      (m.primeFactors.card : ℝ) * Real.log (n : ℝ) + (V : ℝ) * Real.log (V : ℝ) +
        first + second := by
  intro I w units hT₁ hT₂
  let nonunits := I.filter fun k => ¬ k.Coprime m
  let A := Vaughan.weightedSum I w Λ
  let N := Vaughan.weightedSum nonunits w Λ
  let S := Vaughan.weightedSum units w (Vaughan.shortPart V Λ)
  let T₁ := Vaughan.weightedSum units w (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) *
    ArithmeticFunction.log)
  let T₂ := Vaughan.weightedSum units w (Vaughan.typeICoefficient U V * ζ)
  let T := Vaughan.weightedSum units w (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ)
  have hN : ‖N‖ ≤ (m.primeFactors.card : ℝ) * Real.log (n : ℝ) := by
    dsimp only [N, nonunits]
    rw [vaughan_weightedSum_eq_residualPolynomial]
    refine norm_vonMangoldt_noncoprime_polynomial_le I hm hn ?_ t
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hk).2)
  have hS : ‖S‖ ≤ (V : ℝ) * Real.log (V : ℝ) := by
    dsimp only [S, units]
    rw [weightedSum_coprime_eq_weight]
    apply Vaughan.norm_short_vonMangoldt_sum_le
    intro k _
    split_ifs
    · exact (RealPhase.norm_phase (t * k)).le
    · simp
  have hSplit : Vaughan.weightedSum units w Λ + N = A :=
    Finset.sum_filter_add_sum_filter_not I (fun k => k.Coprime m) _
  have hVaughan : Vaughan.weightedSum units w Λ = S + T₁ - T₂ + T :=
    Vaughan.weighted_identity units w U V
  change ‖A - T‖ ≤ _
  have hDiff : A - T = N + S + T₁ - T₂ := by
    rw [← hSplit, hVaughan]
    abel
  rw [hDiff]
  calc
    _ ≤ ‖N + S + T₁‖ + ‖T₂‖ := norm_sub_le _ _
    _ ≤ ‖N + S‖ + ‖T₁‖ + ‖T₂‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖N‖ + ‖S‖ + ‖T₁‖ + ‖T₂‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add hN hS) hT₁) hT₂

/-- The full sharp Mangoldt sum differs from the actual Vaughan Type II sum
restricted to units modulo `q * W` by the nonunit Mangoldt mass, the initial
Vaughan segment, and the two unit Type I terms. -/
theorem norm_vaughan_sum_sub_coprime_product_typeII_le (n U V : ℕ) {a q W : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (hq : 0 < q) (hW : 0 < W) (ha : a.Coprime q) (hH : 2 * W * q ≤ n)
    (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let I := Finset.Ioc 0 n
    let w := fun k : ℕ => RealPhase.phase (t * k)
    let L := 1 + Real.log (2 * (n : ℝ))
    let B := fun R : ℝ => ((n : ℝ) / q + R + q) + (q.divisors.card : ℝ) *
      (((n : ℝ) / q) * (q.divisors.card : ℝ) + R + q)
    ‖Vaughan.weightedSum I w Λ - Vaughan.weightedSum (I.filter fun k => k.Coprime (q * W)) w
        (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ)‖ ≤
      ((q * W).primeFactors.card : ℝ) * Real.log (n : ℝ) + (V : ℝ) * Real.log (V : ℝ) +
        32 * (W : ℝ) * (W.divisors.card : ℝ) * L ^ 2 * B U +
        16 * (W : ℝ) * (W.divisors.card : ℝ) * L ^ 2 * B ((U : ℝ) * V) := by
  intro I w L B
  apply norm_vaughan_sum_sub_coprime_typeII_le_of_typeI n U V (q * W) t hn (Nat.mul_pos hq hW)
  ·
    rw [vaughan_weightedSum_eq_residualPolynomial]
    refine (norm_coprime_product_polynomial_le_of_small_extra_modulus I _ t (U : ℝ)
      (16 * L ^ 2) hq hW ha hH (Nat.cast_nonneg U) (by positivity) hApprox ?_).trans_eq ?_
    · intro x c r hr hrn hc hx
      rw [← vaughan_weightedSum_eq_residualPolynomial]
      exact VaughanHyperbolic.first_typeI_normalized_bound x c r hr hc hx n U hn hrn
    · dsimp only [B]
      ring
  ·
    rw [vaughan_weightedSum_eq_residualPolynomial]
    refine (norm_coprime_product_polynomial_le_of_small_extra_modulus I _ t ((U : ℝ) * V)
      (8 * L ^ 2) hq hW ha hH (by positivity) (by positivity) hApprox ?_).trans_eq ?_
    · intro x c r hr hrn hc hx
      rw [← vaughan_weightedSum_eq_residualPolynomial]
      exact VaughanHyperbolic.second_typeI_normalized_bound x c r hr hc hx n U V hn hrn
    · dsimp only [B]
      ring

/-- The auxiliary sieve alone leaves a coefficient sequence independent of
the denominator of the rational approximation. -/
theorem norm_vaughan_sum_sub_coprime_aux_typeII_le (n U V : ℕ) {a q W : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (hq : 0 < q) (hW : 0 < W) (ha : a.Coprime q) (hH : 2 * W * q ≤ n)
    (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let I := Finset.Ioc 0 n
    let w := fun k : ℕ => RealPhase.phase (t * k)
    let L := 1 + Real.log (2 * (n : ℝ))
    ‖Vaughan.weightedSum I w Λ - Vaughan.weightedSum (I.filter fun k => k.Coprime W) w
        (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ)‖ ≤
      (W.primeFactors.card : ℝ) * Real.log (n : ℝ) + (V : ℝ) * Real.log (V : ℝ) +
        32 * (W : ℝ) * (W.divisors.card : ℝ) * L ^ 2 * ((n : ℝ) / q + U + q) +
        16 * (W : ℝ) * (W.divisors.card : ℝ) * L ^ 2 * ((n : ℝ) / q + (U : ℝ) * V + q) := by
  intro I w L
  have hArc : |t - ((a : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    simpa only [Int.cast_natCast] using hApprox
  apply norm_vaughan_sum_sub_coprime_typeII_le_of_typeI n U V W t hn hW
  · rw [vaughan_weightedSum_eq_residualPolynomial]
    refine (norm_coprime_polynomial_le_of_small_extra_modulus I _ t (U : ℝ)
      (16 * L ^ 2) hq hW ha.isCoprime hH (Nat.cast_nonneg U) (by positivity) hArc ?_).trans_eq ?_
    · intro x c r hr hrn hc hx
      rw [← vaughan_weightedSum_eq_residualPolynomial]
      exact VaughanHyperbolic.first_typeI_normalized_bound x c r hr hc hx n U hn hrn
    · ring
  · rw [vaughan_weightedSum_eq_residualPolynomial]
    refine (norm_coprime_polynomial_le_of_small_extra_modulus I _ t ((U : ℝ) * V)
      (8 * L ^ 2) hq hW ha.isCoprime hH (by positivity) (by positivity) hArc ?_).trans_eq ?_
    · intro x c r hr hrn hc hx
      rw [← vaughan_weightedSum_eq_residualPolynomial]
      exact VaughanHyperbolic.second_typeI_normalized_bound x c r hr hc hx n U V hn hrn
    · ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_vaughan_sum_sub_coprime_product_typeII_le
#print axioms Goldbach.PrivateResearch.norm_vaughan_sum_sub_coprime_aux_typeII_le
