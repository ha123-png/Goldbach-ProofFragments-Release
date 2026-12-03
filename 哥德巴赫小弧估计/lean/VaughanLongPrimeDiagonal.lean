module

public import VaughanUnitLongPrimeCoeff
import NearRootVaughanTypeI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Goldbach.PrivateResearch

/-- The real weight of a product at the asymmetric long-prime cutoff. -/
noncomputable def asymmetricUnitLongPrimeCoeff (n W k : ℕ) : ℝ :=
  ∑ dm ∈ unitLongPrimePairs ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ k W, -Real.log (dm.2 : ℝ)

theorem abs_asymmetricUnitLongPrimeCoeff_le {n W k : ℕ} (hk : k ≤ n) :
    |asymmetricUnitLongPrimeCoeff n W k| ≤ Real.log (n : ℝ) := by
  let P := unitLongPrimePairs ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ k W
  have hP : P.card ≤ 1 := card_asymmetric_unitLongPrimePairs_le_one n k W hk
  change |∑ dm ∈ P, -Real.log (dm.2 : ℝ)| ≤ Real.log (n : ℝ)
  calc
    _ ≤ ∑ dm ∈ P, |-Real.log (dm.2 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _dm ∈ P, Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro dm hdm
      obtain ⟨hPair, _, _, hp, _⟩ := Finset.mem_filter.mp hdm
      obtain ⟨hProd, hk₀⟩ := Nat.mem_divisorsAntidiagonal.mp hPair
      have hDvd : dm.2 ∣ k := ⟨dm.1, hProd.symm.trans (mul_comm _ _)⟩
      have hpN := (Nat.le_of_dvd (Nat.pos_of_ne_zero hk₀) hDvd).trans hk
      rw [abs_neg, abs_of_nonneg (Real.log_natCast_nonneg dm.2)]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hpN)
    _ = (P.card : ℝ) * Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.log (n : ℝ) := by
      have hCard : (P.card : ℝ) ≤ 1 := by exact_mod_cast hP
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hCard (Real.log_natCast_nonneg n)

/-- The diagonal of the Fourier Gram form, uniformly in the auxiliary modulus. -/
theorem sum_norm_asymmetricUnitLongPrimeCoeff_sq_le (n W : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖ ^ 2) ≤
      ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _k ∈ Finset.range (n + 1), Real.log (n : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_asymmetricUnitLongPrimeCoeff_le
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- On any set of polynomially small measure, the Gram diagonal contributes
an arbitrarily small multiple of `n / (1 + log n)^2`. -/
theorem eventually_asymmetricUnitLongPrime_diagonal_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (M : ℝ), 0 ≤ M → M ≤ (n : ℝ)^(-δ) →
      M * (∑ k ∈ Finset.range (n + 1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖ ^ 2) ≤
        ε * n / (1 + Real.log (n : ℝ)) ^ 2 := by
  let a : ℝ := min 1 (ε / 2)
  have ha : 0 < a := lt_min zero_lt_one (half_pos hε)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haε : a ≤ ε / 2 := min_le_right _ _
  have ha4 : a ^ 4 ≤ ε / 2 := by
    calc
      a ^ 4 = a ^ 3 * a := by rw [pow_succ]
      _ ≤ (1 : ℝ) ^ 3 * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha1 3) ha.le
      _ ≤ _ := by simpa using haε
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := δ / 4) (a := a) (by positivity) ha] with n hn hL W M hM hMn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  let L := 1 + Real.log (n : ℝ)
  have hL₀ : 0 < L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  have hLogSq : Real.log (n : ℝ) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (Real.log_natCast_nonneg n) (le_add_of_nonneg_left zero_le_one) 2
  have hPower : ((n : ℝ) ^ (δ / 4)) ^ (4 : ℕ) = (n : ℝ) ^ δ := by
    rw [← Real.rpow_mul_natCast hn₀.le, show δ / 4 * ((4 : ℕ) : ℝ) = δ by norm_num]
  have hL4 : L ^ 4 ≤ (ε / 2) * (n : ℝ) ^ δ := by
    calc
      _ ≤ (a * (n : ℝ) ^ (δ / 4)) ^ (4 : ℕ) := pow_le_pow_left₀ hL₀.le hL 4
      _ = a ^ 4 * (n : ℝ) ^ δ := by rw [mul_pow, hPower]
      _ ≤ _ := mul_le_mul_of_nonneg_right ha4 (Real.rpow_nonneg hn₀.le _)
  have hDiag :
      (∑ k ∈ Finset.range (n + 1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖ ^ 2) ≤
        2 * n * L ^ 2 := by
    calc
      _ ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := sum_norm_asymmetricUnitLongPrimeCoeff_sq_le n W
      _ ≤ _ := mul_le_mul (by linarith) hLogSq (sq_nonneg _) (by positivity)
  have hInv : (n : ℝ) ^ (-δ) * (n : ℝ) ^ δ = 1 := by
    rw [← Real.rpow_add hn₀, neg_add_cancel, Real.rpow_zero]
  change _ ≤ ε * n / L ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hL₀)).mpr
  calc
    _ ≤ (M * (2 * n * L ^ 2)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiag hM) (sq_nonneg _)
    _ = (M * (2 * n)) * L ^ 4 := by ring
    _ ≤ ((n : ℝ) ^ (-δ) * (2 * n)) * ((ε / 2) * (n : ℝ) ^ δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hMn (by positivity)) hL4 (by positivity) (by positivity)
    _ = ((n : ℝ) ^ (-δ) * (n : ℝ) ^ δ) * (ε * n) := by ring
    _ = ε * n := by rw [hInv, one_mul]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_norm_asymmetricUnitLongPrimeCoeff_sq_le
#print axioms Goldbach.PrivateResearch.eventually_asymmetricUnitLongPrime_diagonal_le
