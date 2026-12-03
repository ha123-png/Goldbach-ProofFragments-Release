module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace Goldbach.PrivateResearch

/-- Average the local estimates at the shifted fractions. The input gcd sum
and the shift average match the divisor projection for a polynomial. -/
theorem norm_farey_shift_average_le
    (F : ℝ → ℂ) (t n R C : ℝ) {a q g : ℕ} (hq : 0 < q) (hg : 0 < g)
    (hn : 0 ≤ n) (hC : 0 ≤ C)
    (hGcd : (∑ j ∈ Finset.range g, (a + j * (q / g)).gcd q) ≤ g * g.divisors.card)
    (hLocal : ∀ j ∈ Finset.range g,
      let r := q / (a + j * (q / g)).gcd q
      ‖F (t + (j : ℝ) / (g : ℝ))‖ ≤ C * (n / (r : ℝ) + R + (r : ℝ))) :
    ‖(∑ j ∈ Finset.range g, F (t + (j : ℝ) / (g : ℝ))) / (g : ℂ)‖ ≤
      C * ((n / (q : ℝ)) * (g.divisors.card : ℝ) + R + (q : ℝ)) := by
  let D (j : ℕ) := (a + j * (q / g)).gcd q
  have hgr : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnq : 0 ≤ n / (q : ℝ) := div_nonneg hn hqr.le
  have hEach (j : ℕ) (hj : j ∈ Finset.range g) :
      ‖F (t + (j : ℝ) / (g : ℝ))‖ ≤ C * ((n / (q : ℝ)) * (D j : ℝ) + R + (q : ℝ)) := by
    let r := q / D j
    have hDvd : D j ∣ q := Nat.gcd_dvd_right _ _
    have hDpos : 0 < D j := Nat.gcd_pos_of_pos_right _ hq
    have hrpos : 0 < r := Nat.div_pos (Nat.le_of_dvd hq hDvd) hDpos
    have hProdNat : r * D j = q := Nat.div_mul_cancel hDvd
    have hProd : (r : ℝ) * (D j : ℝ) = (q : ℝ) := by exact_mod_cast hProdNat
    have hRatio : n / (r : ℝ) = (n / (q : ℝ)) * (D j : ℝ) := by
      apply (div_eq_iff (Nat.cast_ne_zero.mpr hrpos.ne')).mpr
      rw [mul_assoc, mul_comm (D j : ℝ) (r : ℝ), hProd, div_mul_cancel₀ _ hqr.ne']
    have hrq : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.div_le_self _ _)
    refine (hLocal j hj).trans (mul_le_mul_of_nonneg_left ?_ hC)
    change n / (r : ℝ) + R + (r : ℝ) ≤ (n / (q : ℝ)) * (D j : ℝ) + R + (q : ℝ)
    rw [hRatio]
    exact add_le_add le_rfl hrq
  have hGcdR : (∑ j ∈ Finset.range g, (D j : ℝ)) ≤ (g : ℝ) * (g.divisors.card : ℝ) := by
    dsimp only [D]
    exact_mod_cast hGcd
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hgr).mpr
  calc
    _ ≤ ∑ j ∈ Finset.range g, ‖F (t + (j : ℝ) / (g : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range g, C * ((n / (q : ℝ)) * (D j : ℝ) + R + (q : ℝ)) :=
      Finset.sum_le_sum hEach
    _ = C * ((n / (q : ℝ)) * (∑ j ∈ Finset.range g, (D j : ℝ)) +
        (g : ℝ) * R + (g : ℝ) * (q : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ C * ((n / (q : ℝ)) * ((g : ℝ) * (g.divisors.card : ℝ)) +
        (g : ℝ) * R + (g : ℝ) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hGcdR hnq) le_rfl) le_rfl) hC
    _ = _ := by ring

/-- Summing the shift projections with Möbius coefficients costs at most
one factor from the number of divisors of the original denominator. -/
theorem norm_moebius_shift_averages_le
    (F : ℝ → ℂ) (t n R C : ℝ) {q : ℕ} (hq : 0 < q)
    (hn : 0 ≤ n) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hProjection : ∀ g ∈ q.divisors.erase 1,
      ‖(∑ j ∈ Finset.range g, F (t + (j : ℝ) / (g : ℝ))) / (g : ℂ)‖ ≤
        C * ((n / (q : ℝ)) * (g.divisors.card : ℝ) + R + (q : ℝ))) :
    ‖-∑ g ∈ q.divisors.erase 1, (ArithmeticFunction.moebius g : ℂ) *
        ((∑ j ∈ Finset.range g, F (t + (j : ℝ) / (g : ℝ))) / (g : ℂ))‖ ≤
      C * (q.divisors.card : ℝ) *
        ((n / (q : ℝ)) * (q.divisors.card : ℝ) + R + (q : ℝ)) := by
  let B := C * ((n / (q : ℝ)) * (q.divisors.card : ℝ) + R + (q : ℝ))
  have hnq : 0 ≤ n / (q : ℝ) := div_nonneg hn (Nat.cast_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hC
    (add_nonneg (add_nonneg (mul_nonneg hnq (Nat.cast_nonneg _)) hR) (Nat.cast_nonneg _))
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _g ∈ q.divisors.erase 1, B := by
      apply Finset.sum_le_sum
      intro g hg
      have hMu : ‖(ArithmeticFunction.moebius g : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := g))
      have hgDiv : g ∣ q := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hg)).1
      have hTau : (g.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := Nat.cast_le.mpr
        (Finset.card_le_card (Nat.divisors_subset_of_dvd hq.ne' hgDiv))
      rw [norm_mul]
      refine ((mul_le_of_le_one_left (norm_nonneg _) hMu).trans (hProjection g hg)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTau hnq) le_rfl) le_rfl) hC
    _ = ((q.divisors.erase 1).card : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.divisors.card : ℝ) * B :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_erase_le)) hB
    _ = _ := by dsimp only [B]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_farey_shift_average_le
#print axioms Goldbach.PrivateResearch.norm_moebius_shift_averages_le
