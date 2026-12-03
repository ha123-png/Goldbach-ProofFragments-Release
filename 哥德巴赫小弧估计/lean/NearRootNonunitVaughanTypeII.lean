module

public import NearRootNonunitVaughanTypeI
public import NearRootVaughanTypeI
public import DivisorGrowthOriginalSection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators Topology

namespace Goldbach.PrivateResearch

open OAI.Problem337

/-- The actual Vaughan polynomial restricted to the nonunit frequencies. -/
noncomputable def noncoprimeVaughanSum (n q : ℕ) (t : ℝ) (f : ArithmeticFunction ℝ) : ℂ :=
  Vaughan.weightedSum ((Finset.Ioc 0 n).filter fun k => ¬ k.Coprime q)
    (fun k => RealPhase.phase (t * k)) f

/-- Vaughan's exact identity on the filtered sharp interval. -/
theorem noncoprime_vaughan_typeII_eq (n q U V : ℕ) (t : ℝ) :
    noncoprimeVaughanSum n q t (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ) =
      noncoprimeVaughanSum n q t Λ - noncoprimeVaughanSum n q t (Vaughan.shortPart V Λ) -
        noncoprimeVaughanSum n q t (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) *
          ArithmeticFunction.log) + noncoprimeVaughanSum n q t (Vaughan.typeICoefficient U V * ζ) := by
  let A := noncoprimeVaughanSum n q t Λ
  let B := noncoprimeVaughanSum n q t (Vaughan.shortPart V Λ)
  let C := noncoprimeVaughanSum n q t (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) *
    ArithmeticFunction.log)
  let D := noncoprimeVaughanSum n q t (Vaughan.typeICoefficient U V * ζ)
  let E := noncoprimeVaughanSum n q t (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ)
  have h : A = B + C - D + E := Vaughan.weighted_identity _ _ U V
  change E = A - B - C + D
  rw [h]
  abel

/-- The filtered coefficient sum is the genuine long-long hyperbola restricted
by the product frequency. -/
theorem noncoprime_vaughan_typeII_eq_hyperbola (n q U V : ℕ) (t : ℝ) :
    noncoprimeVaughanSum n q t (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ) =
      ∑ dm ∈ (Vaughan.hyperbola n).filter
        (fun dm => U < dm.1 ∧ V < dm.2 ∧ ¬ (dm.1 * dm.2).Coprime q),
        (Vaughan.typeIICoefficient U dm.1 : ℂ) * (Λ dm.2 : ℂ) *
          RealPhase.phase (t * (dm.1 * dm.2 : ℕ)) := by
  let w (k : ℕ) := if ¬ k.Coprime q then RealPhase.phase (t * k) else 0
  have hw : noncoprimeVaughanSum n q t (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ) =
      Vaughan.weightedSum (Finset.Ioc 0 n) w (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ) := by
    rw [noncoprimeVaughanSum, Vaughan.weightedSum, Vaughan.weightedSum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Coprime q <;> simp [w, hk]
  rw [hw, Vaughan.typeII_eq_hyperbola]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro dm _
  by_cases hLong : U < dm.1 ∧ V < dm.2 <;>
    by_cases hc : (dm.1 * dm.2).Coprime q <;> simp [w, ← and_assoc, hLong, hc]

private theorem vaughan_weightedSum_shortPart_filter (I : Finset ℕ) (w : ℕ → ℂ)
    (f : ArithmeticFunction ℝ) (V : ℕ) :
    Vaughan.weightedSum I w (Vaughan.shortPart V f) =
      Vaughan.weightedSum (I.filter fun k => k ≤ V) w f := by
  rw [Vaughan.weightedSum, Vaughan.weightedSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ≤ V <;> simp [Vaughan.shortPart_apply, hk]

private theorem positive_interval_subset_range (n : ℕ) :
    Finset.Ioc 0 n ⊆ Finset.range (n + 1) := by
  intro k hk
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hk).2)

private theorem norm_noncoprime_vaughan_full_le {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (t : ℝ) :
    ‖noncoprimeVaughanSum n q t Λ‖ ≤ (q.primeFactors.card : ℝ) * Real.log (n : ℝ) := by
  rw [noncoprimeVaughanSum, vaughan_weightedSum_eq_residualPolynomial]
  exact norm_vonMangoldt_noncoprime_polynomial_le _ hq hn (positive_interval_subset_range n) t

private theorem norm_noncoprime_vaughan_initial_le {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (V : ℕ) (t : ℝ) :
    ‖noncoprimeVaughanSum n q t (Vaughan.shortPart V Λ)‖ ≤
      (q.primeFactors.card : ℝ) * Real.log (n : ℝ) := by
  rw [noncoprimeVaughanSum, vaughan_weightedSum_shortPart_filter, Finset.filter_comm,
    vaughan_weightedSum_eq_residualPolynomial]
  exact norm_vonMangoldt_noncoprime_polynomial_le _ hq hn
    ((Finset.filter_subset _ _).trans (positive_interval_subset_range n)) t

/-- The true nonunit Type II term is bounded by the two projected Type I
terms and the elementary mass of the full and initial nonunit spectra. -/
theorem norm_noncoprime_vaughan_typeII_le (n U V : ℕ) {a q : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (hq : 0 < q) (hqn : q ≤ n) (ha : a.Coprime q)
    (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖noncoprimeVaughanSum n q t (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ)‖ ≤
      2 * (q.primeFactors.card : ℝ) * Real.log (n : ℝ) +
        16 * (1 + Real.log (2 * (n : ℝ))) ^ 2 * (q.divisors.card : ℝ) *
          (((n : ℝ) / q) * (q.divisors.card : ℝ) + U + q) +
        8 * (1 + Real.log (2 * (n : ℝ))) ^ 2 * (q.divisors.card : ℝ) *
          (((n : ℝ) / q) * (q.divisors.card : ℝ) + ((U * V : ℕ) : ℝ) + q) := by
  let A := noncoprimeVaughanSum n q t Λ
  let B := noncoprimeVaughanSum n q t (Vaughan.shortPart V Λ)
  let C := noncoprimeVaughanSum n q t (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) *
    ArithmeticFunction.log)
  let D := noncoprimeVaughanSum n q t (Vaughan.typeICoefficient U V * ζ)
  rw [noncoprime_vaughan_typeII_eq]
  change ‖A - B - C + D‖ ≤ _
  have hA : ‖A‖ ≤ _ := norm_noncoprime_vaughan_full_le hn hq t
  have hB : ‖B‖ ≤ _ := norm_noncoprime_vaughan_initial_le hn hq V t
  have hC : ‖C‖ ≤ _ := norm_noncoprime_vaughan_first_typeI_le n U hn hq hqn ha hApprox
  have hD : ‖D‖ ≤ _ := norm_noncoprime_vaughan_second_typeI_le n U V hn hq hqn ha hApprox
  calc
    _ ≤ ‖A - B - C‖ + ‖D‖ := norm_add_le _ _
    _ ≤ ‖A - B‖ + ‖C‖ + ‖D‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ _ := by linarith only [hA, hB, hC, hD]

/-- The nonunit contribution of the actual asymmetric Vaughan Type II
polynomial is below the bottom residual amplitude throughout near-root arcs. -/
theorem eventually_nearRoot_asymmetric_noncoprime_typeII :
    ∀ᶠ n : ℕ in atTop, ∀ a q : ℕ, ∀ t : ℝ,
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) → a.Coprime q →
      |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) →
      let U : ℕ := ⌊(n : ℝ) ^ (1 / 40 : ℝ)⌋₊
      let V : ℕ := ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊
      ‖noncoprimeVaughanSum n q t (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ)‖ ≤
        (n : ℝ) ^ (281 / 500 : ℝ) := by
  obtain ⟨K, hK, hTau⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 1000) (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp hNat).eventually_ge_atTop K
  have hAbsorb := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 125)).comp hNat).eventually_ge_atTop 290
  have hLog := eventually_logScale_le_rpow (ε := 1 / 1000) (a := 1) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow, hAbsorb, hLog]
    with n hn hGrowN hAbsorbN hLogN
  intro a q t hqlo hqhi ha hApprox U V
  let S := (n : ℝ) ^ (1 / 1000 : ℝ)
  let L := 1 + Real.log (n : ℝ)
  let W := 1 + Real.log (2 * (n : ℝ))
  let P := (n : ℝ) ^ (11 / 20 : ℝ)
  let T : ℝ := q.divisors.card
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg hnR)
  have hLS : L ≤ S := by simpa only [one_mul] using hLogN
  have hS : 1 ≤ S := hL.trans hLS
  have hP : 1 ≤ P := Real.one_le_rpow hnR (by norm_num)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hqR : 0 < (q : ℝ) :=
    (div_pos (Real.sqrt_pos.mpr hn₀) (pow_pos hL₀ 8)).trans_le hqlo
  have hq : 0 < q := Nat.cast_pos.mp hqR
  have hqP : (q : ℝ) ≤ P := hqhi.trans (by
    dsimp only [P]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hqnR : (q : ℝ) ≤ n := hqP.trans (calc
    P ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
    _ = (n : ℝ) := Real.rpow_one _)
  have hqn : q ≤ n := Nat.cast_le.mp hqnR
  have hApprox' : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 :=
    hApprox.trans (one_div_le_one_div_of_le (pow_pos hqR 2) (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hqhi hqR.le))
  have hTS : T ≤ S ^ 2 := by
    change K ≤ S at hGrowN
    calc
      _ ≤ K * (q : ℝ) ^ (1 / 1000 : ℝ) := hTau q hq.ne'
      _ ≤ S * S := mul_le_mul hGrowN
        (Real.rpow_le_rpow hqR.le hqnR (by norm_num)) (by positivity) (by positivity)
      _ = _ := (pow_two S).symm
  have hNU : ((n : ℝ) / q) * T ≤ P := by
    have hNq : (n : ℝ) / q ≤ Real.sqrt (n : ℝ) * L ^ 8 := by
      apply (div_le_iff₀ hqR).mpr
      calc
        (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [← pow_two, Real.sq_sqrt hn₀.le]
        _ ≤ Real.sqrt (n : ℝ) * ((q : ℝ) * L ^ 8) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hL₀ 8)).mp hqlo) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (Real.sqrt (n : ℝ) * L ^ 8) * S ^ 2 :=
        mul_le_mul hNq hTS (Nat.cast_nonneg _) (by positivity)
      _ ≤ (Real.sqrt (n : ℝ) * S ^ 8) * S ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le hLS 8) (by positivity))
          (by positivity)
      _ = Real.sqrt (n : ℝ) * S ^ 10 := by ring
      _ = (n : ℝ) ^ (51 / 100 : ℝ) := by
        dsimp only [S]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
        norm_num
      _ ≤ P := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hW : 0 ≤ W := by
    dsimp only [W]
    linarith [Real.log_nonneg (by linarith only [hnR] : (1 : ℝ) ≤ 2 * n)]
  have hWS : W ≤ 2 * S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hLS (by norm_num))
    dsimp only [W, L]
    rw [Real.log_mul (by norm_num) hn₀.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_nonneg hnR]
  have hWeight : W ^ 2 * T ≤ 4 * S ^ 4 := by
    calc
      _ ≤ (2 * S) ^ 2 * S ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hW hWS 2) hTS (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hU : (U : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
  have hV : (V : ℝ) ≤ (n : ℝ) ^ (21 / 40 : ℝ) := Nat.floor_le (by positivity)
  have hUP : (U : ℝ) ≤ P := hU.trans (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hUVP : ((U * V : ℕ) : ℝ) ≤ P := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (21 / 40 : ℝ) := by
        exact mul_le_mul hU hV (Nat.cast_nonneg _) (by positivity)
      _ = P := by dsimp only [P]; rw [← Real.rpow_add hn₀]; norm_num
  have hB1 : (n : ℝ) / q * T + U + q ≤ 3 * P := by linarith only [hNU, hUP, hqP]
  have hB2 : (n : ℝ) / q * T + ((U * V : ℕ) : ℝ) + q ≤ 3 * P := by
    linarith only [hNU, hUVP, hqP]
  have hB1₀ : 0 ≤ (n : ℝ) / q * T + U + q := by positivity
  have hB2₀ : 0 ≤ (n : ℝ) / q * T + ((U * V : ℕ) : ℝ) + q := by positivity
  have hFirst : 16 * W ^ 2 * T * ((n : ℝ) / q * T + U + q) ≤ 192 * (S ^ 4 * P) := by
    calc
      _ = 16 * ((W ^ 2 * T) * ((n : ℝ) / q * T + U + q)) := by ring
      _ ≤ 16 * ((4 * S ^ 4) * (3 * P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hWeight hB1 hB1₀ (by positivity)) (by norm_num)
      _ = _ := by ring
  have hSecond : 8 * W ^ 2 * T * ((n : ℝ) / q * T + ((U * V : ℕ) : ℝ) + q) ≤
      96 * (S ^ 4 * P) := by
    calc
      _ = 8 * ((W ^ 2 * T) * ((n : ℝ) / q * T + ((U * V : ℕ) : ℝ) + q)) := by ring
      _ ≤ 8 * ((4 * S ^ 4) * (3 * P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hWeight hB2 hB2₀ (by positivity)) (by norm_num)
      _ = _ := by ring
  have hω : (q.primeFactors.card : ℝ) ≤ T := Nat.cast_le.mpr (Finset.card_le_card (fun p hp =>
    Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hq.ne'⟩))
  have hLogS : Real.log (n : ℝ) ≤ S := by linarith only [hLS, show L = 1 + Real.log n from rfl]
  have hMass : 2 * (q.primeFactors.card : ℝ) * Real.log (n : ℝ) ≤ 2 * S ^ 3 := by
    have h := mul_le_mul (hω.trans hTS) hLogS (Real.log_nonneg hnR) (by positivity)
    nlinarith only [h]
  have hS3 : S ^ 3 ≤ S ^ 4 * P := by
    calc
      _ ≤ S ^ 4 := pow_le_pow_right₀ hS (by norm_num)
      _ = S ^ 4 * 1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  have hRaw := norm_noncoprime_vaughan_typeII_le n U V hn hq hqn ha hApprox'
  change ‖noncoprimeVaughanSum n q t (Vaughan.typeIICoefficient U * Vaughan.longPart V Λ)‖ ≤
    2 * (q.primeFactors.card : ℝ) * Real.log (n : ℝ) +
      16 * W ^ 2 * T * ((n : ℝ) / q * T + U + q) +
      8 * W ^ 2 * T * ((n : ℝ) / q * T + ((U * V : ℕ) : ℝ) + q) at hRaw
  calc
    _ ≤ 290 * (S ^ 4 * P) := by linarith only [hRaw, hFirst, hSecond, hMass, hS3]
    _ = 290 * (n : ℝ) ^ (277 / 500 : ℝ) := by
      dsimp only [S, P]
      rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
      norm_num
    _ ≤ (n : ℝ) ^ (1 / 125 : ℝ) * (n : ℝ) ^ (277 / 500 : ℝ) :=
      mul_le_mul_of_nonneg_right hAbsorbN (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.noncoprime_vaughan_typeII_eq
#print axioms Goldbach.PrivateResearch.noncoprime_vaughan_typeII_eq_hyperbola
#print axioms Goldbach.PrivateResearch.norm_noncoprime_vaughan_typeII_le
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_asymmetric_noncoprime_typeII
