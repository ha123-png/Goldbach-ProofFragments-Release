import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset

namespace Goldbach.PrivateResearch.RationalModel

private theorem sum_contiguous_blocks (v : ℕ → ℝ) (m : ℕ) :
    ∀ k : ℕ, (∑ i ∈ range (k * m), v i) =
      ∑ j ∈ range k, ∑ i ∈ range m, v (j * m + i)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.succ_mul, sum_range_add, sum_contiguous_blocks v m k, sum_range_succ]

private theorem exp_mean_le_mean_exp (x : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    Real.exp ((∑ j ∈ range k, x j) / (k : ℝ)) ≤
      (∑ j ∈ range k, Real.exp (x j)) / (k : ℝ) := by
  let avg := (∑ j ∈ range k, x j) / (k : ℝ)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hzero : (∑ j ∈ range k, (x j - avg)) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    dsimp [avg]
    field_simp <;> simp
  have hsum : (k : ℝ) ≤ ∑ j ∈ range k, Real.exp (x j - avg) := by
    calc
      (k : ℝ) = ∑ j ∈ range k, (x j - avg + 1) := by
        rw [sum_add_distrib, hzero]
        simp
      _ ≤ _ := sum_le_sum fun j _ => by
        simpa [add_comm] using Real.add_one_le_exp (x j - avg)
  simp_rw [Real.exp_sub] at hsum
  simp_rw [div_eq_mul_inv] at hsum
  rw [← sum_mul, ← div_eq_mul_inv] at hsum
  have hsum' := (le_div_iff₀ (Real.exp_pos avg)).1 hsum
  apply (le_div_iff₀ hk').2
  simpa only [mul_comm] using hsum'

/-- A high mean has a positive majorant given by contiguous complete block weights.
The discarded incomplete block costs at most one half in the exponent if m² ≤ length. -/
theorem one_le_exp_block_mean
    (v : ℕ → ℝ) {length m : ℕ} (hm : 0 < m) (hm2 : m * m ≤ length)
    {theta delta : ℝ} (htheta : 0 ≤ theta) (hdelta : 0 ≤ delta)
    (hcap : ∀ i : ℕ, v i ≤ 1)
    (hlarge : (length : ℝ) / 2 - delta ≤ ∑ i ∈ range length, v i) :
    1 ≤ Real.exp (theta * (delta + 1 / 2)) *
      ((∑ j ∈ range (length / m),
        Real.exp (theta * ((∑ i ∈ range m, v (j * m + i)) - (m : ℝ) / 2))) /
        (length / m : ℕ)) := by
  let k := length / m
  let r := length % m
  let B (j : ℕ) := ∑ i ∈ range m, v (j * m + i)
  let x (j : ℕ) := theta * (B j - (m : ℝ) / 2)
  have hmk : m ≤ k := (Nat.le_div_iff_mul_le hm).2 hm2
  have hk : 0 < k := hm.trans_le hmk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hrk : (r : ℝ) ≤ k := by
    exact_mod_cast (Nat.le_of_lt (Nat.mod_lt length hm)).trans hmk
  have hlen : k * m + r = length := by
    simpa [k, r, Nat.mul_comm] using Nat.div_add_mod length m
  have hlen' : (k : ℝ) * m + r = (length : ℝ) := by exact_mod_cast hlen
  have hdecomp : (∑ i ∈ range length, v i) =
      (∑ j ∈ range k, B j) + ∑ i ∈ range r, v (k * m + i) := by
    calc
      (∑ i ∈ range length, v i) =
          ∑ i ∈ range (k * m + r), v i := by rw [hlen]
      _ = _ := by
        rw [sum_range_add, sum_contiguous_blocks]
  have hrem : (∑ i ∈ range r, v (k * m + i)) ≤ (r : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range r, (1 : ℝ) := sum_le_sum fun i _ => hcap (k * m + i)
      _ = _ := by simp
  have hB : (k : ℝ) * m / 2 - (delta + (r : ℝ) / 2) ≤ ∑ j ∈ range k, B j := by
    linarith [hlarge, hdecomp, hlen', hrem]
  have hcost : delta + (r : ℝ) / 2 ≤ (k : ℝ) * (delta + 1 / 2) := by
    have hd : delta ≤ (k : ℝ) * delta := le_mul_of_one_le_left hdelta hk1
    nlinarith only [hd, hrk]
  have hmean : -(delta + 1 / 2) ≤ (∑ j ∈ range k, B j) / (k : ℝ) - (m : ℝ) / 2 := by
    have hs : (m : ℝ) / 2 - (delta + 1 / 2) ≤ (∑ j ∈ range k, B j) / (k : ℝ) := by
      apply (le_div_iff₀ hk').2
      nlinarith only [hB, hcost]
    linarith only [hs]
  have hmean_x : (∑ j ∈ range k, x j) / (k : ℝ) =
      theta * ((∑ j ∈ range k, B j) / (k : ℝ) - (m : ℝ) / 2) := by
    simp only [x, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have habove : -(theta * (delta + 1 / 2)) ≤ (∑ j ∈ range k, x j) / (k : ℝ) := by
    rw [hmean_x]
    linarith only [mul_le_mul_of_nonneg_left hmean htheta]
  have hbound := (Real.exp_le_exp.mpr habove).trans (exp_mean_le_mean_exp x hk)
  calc
    1 = Real.exp (theta * (delta + 1 / 2)) *
        Real.exp (-(theta * (delta + 1 / 2))) := by
      rw [← Real.exp_add]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)

theorem square_bound_of_le_sqrt {length m : ℕ} (hm : m ≤ Nat.sqrt length) :
    m * m ≤ length :=
  (Nat.mul_le_mul hm hm).trans (Nat.sqrt_le length)

end Goldbach.PrivateResearch.RationalModel

#print axioms Goldbach.PrivateResearch.RationalModel.one_le_exp_block_mean
