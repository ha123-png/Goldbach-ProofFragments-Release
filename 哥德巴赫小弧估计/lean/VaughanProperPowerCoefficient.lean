module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith

public section

open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators

namespace Goldbach.PrivateResearch

/-- The divisor-sum form of Vaughan's long Möbius convolution coefficient. -/
noncomputable def vaughanLongMu (U d : ℕ) : ℝ :=
  ∑ r ∈ d.divisors, if U < r then (μ r : ℝ) else 0

theorem vaughanLongMu_eq_convolution (U d : ℕ) :
    let longMu : ArithmeticFunction ℝ :=
      ⟨fun r => if U < r then (μ r : ℝ) else 0, by simp⟩
    vaughanLongMu U d = (longMu * ζ) d := by
  intro longMu
  exact (ArithmeticFunction.coe_mul_zeta_apply (f := longMu) (x := d)).symm

/-- The coefficient of the contribution removed by restricting the long
Mangoldt factor to primes. -/
noncomputable def vaughanProperPowerCoeff (U V k : ℕ) : ℝ :=
  ∑ dm ∈ k.divisorsAntidiagonal.filter
    (fun dm => U < dm.1 ∧ V < dm.2 ∧ ¬ Nat.Prime dm.2),
    vaughanLongMu U dm.1 * ArithmeticFunction.vonMangoldt dm.2

theorem vaughanProperPowerCoeff_eq (U V k : ℕ) :
    vaughanProperPowerCoeff U V k =
      ∑ dm ∈ k.divisorsAntidiagonal.filter
        (fun dm => U < dm.1 ∧ V < dm.2 ∧ ¬ Nat.Prime dm.2),
        vaughanLongMu U dm.1 * ArithmeticFunction.vonMangoldt dm.2 := by rfl

private theorem vaughanLongMu_eq_neg_short {U d : ℕ} (hd : 1 < d) :
    vaughanLongMu U d = -(∑ r ∈ d.divisors.filter (fun r => r ≤ U), (μ r : ℝ)) := by
  have hZero : (∑ r ∈ d.divisors, (μ r : ℝ)) = 0 := by
    have h := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)) d
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    simpa only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply_ne hd.ne'] using h
  have hSplit : vaughanLongMu U d + (∑ r ∈ d.divisors.filter (fun r => r ≤ U), (μ r : ℝ)) =
      ∑ r ∈ d.divisors, (μ r : ℝ) := by
    rw [vaughanLongMu, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : U < r
    · simp [h, not_le_of_gt h]
    · simp [h, le_of_not_gt h]
  linarith only [hSplit, hZero]

private theorem abs_vaughanLongMu_le {U d : ℕ} (hd : 1 < d) :
    |vaughanLongMu U d| ≤ (U : ℝ) := by
  let s := d.divisors.filter (fun r => r ≤ U)
  have hSub : s ⊆ Finset.Icc 1 U := by
    intro r hr
    obtain ⟨hrDiv, hrU⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hrDiv, hrU⟩
  have hCard : s.card ≤ U := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hSub
  rw [vaughanLongMu_eq_neg_short hd, abs_neg]
  calc
    _ ≤ ∑ r ∈ s, |(μ r : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
    _ = (s.card : ℝ) := by simp
    _ ≤ U := Nat.cast_le.mpr hCard

/-- Capping the short Möbius divisor sum by `U` leaves one von Mangoldt divisor sum. -/
theorem abs_vaughanProperPowerCoeff_le (U V k : ℕ) (hU : 1 ≤ U) :
    |vaughanProperPowerCoeff U V k| ≤ (U : ℝ) * Real.log (k : ℝ) := by
  let s := k.divisorsAntidiagonal.filter
    (fun dm => U < dm.1 ∧ V < dm.2 ∧ ¬ Nat.Prime dm.2)
  calc
    _ ≤ ∑ dm ∈ s, |vaughanLongMu U dm.1 * ArithmeticFunction.vonMangoldt dm.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ dm ∈ s, (U : ℝ) * ArithmeticFunction.vonMangoldt dm.2 := by
      apply Finset.sum_le_sum
      intro dm hdm
      have hd : 1 < dm.1 := hU.trans_lt (Finset.mem_filter.mp hdm).2.1
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_right (abs_vaughanLongMu_le hd)
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ dm ∈ k.divisorsAntidiagonal, (U : ℝ) * ArithmeticFunction.vonMangoldt dm.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg (Nat.cast_nonneg U) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      rw [← Finset.mul_sum, Nat.sum_divisorsAntidiagonal' (fun _ m => ArithmeticFunction.vonMangoldt m),
        ArithmeticFunction.vonMangoldt_sum]

/-- A nonzero removed coefficient has a large square divisor. -/
theorem square_dvd_of_vaughanProperPowerCoeff_ne_zero {U V k : ℕ}
    (h : vaughanProperPowerCoeff U V k ≠ 0) : ∃ b : ℕ, V < b ^ 3 ∧ b ^ 2 ∣ k := by
  unfold vaughanProperPowerCoeff at h
  obtain ⟨dm, hdm, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hDiv, _, hmV, hmNotPrime⟩ := Finset.mem_filter.mp hdm
  have hΛ : ArithmeticFunction.vonMangoldt dm.2 ≠ 0 := fun hz => hterm (by simp [hz])
  obtain ⟨p, j, hp, hj, hPower⟩ := (isPrimePow_nat_iff dm.2).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  have hj2 : 2 ≤ j := by
    by_contra! hsmall
    have hj1 : j = 1 := by omega
    exact hmNotPrime (by simpa only [← hPower, hj1, pow_one] using hp)
  let b := p ^ (j / 2)
  have hCube : dm.2 ≤ b ^ 3 := by
    dsimp only [b]
    rw [← hPower, ← pow_mul]
    exact pow_le_pow_right' hp.one_lt.le (by omega)
  have hSquare : b ^ 2 ∣ dm.2 := by
    dsimp only [b]
    rw [← hPower, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hSecondDvd : dm.2 ∣ k :=
    ⟨dm.1, (Nat.mem_divisorsAntidiagonal.mp hDiv).1.symm.trans (mul_comm _ _)⟩
  exact ⟨b, hmV.trans_le hCube, hSquare.trans hSecondDvd⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.vaughanLongMu_eq_convolution
#print axioms Goldbach.PrivateResearch.abs_vaughanProperPowerCoeff_le
#print axioms Goldbach.PrivateResearch.square_dvd_of_vaughanProperPowerCoeff_ne_zero
