import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MertensDirectCells

open Finset Real

noncomputable section

def strictPrimeSum (n : ℕ) : ℝ := ∑ p ∈ (range n).filter Nat.Prime, 1 / (p : ℝ)

def primeCorrection (p : Nat.Primes) : ℝ :=
  Real.log (1 - 1 / (p.val : ℝ)) + 1 / (p.val : ℝ)

def mertensConstant : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, primeCorrection p

private theorem prime_reciprocal_bounds (p : Nat.Primes) :
    0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 / 2 := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hp⟩

/-- The correction is absolutely summable by comparison with `2 / p²`. -/
theorem summable_primeCorrection : Summable primeCorrection := by
  have hnat : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2
  have hprime := hnat.comp_injective (i := fun p : Nat.Primes => p.val) Subtype.val_injective
  refine Summable.of_norm_bounded hprime (fun p => ?_)
  obtain ⟨hx0, hxhalf⟩ := prime_reciprocal_bounds p
  have hx : |1 / (p.val : ℝ)| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one, abs_of_nonneg hx0] at h
  rw [Real.norm_eq_abs, primeCorrection, add_comm]
  calc
    _ ≤ (1 / (p.val : ℝ)) ^ 2 / (1 - 1 / (p.val : ℝ)) := h
    _ ≤ (1 / (p.val : ℝ)) ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    _ = 2 * (1 / (p.val : ℝ) ^ 2) := by rw [div_pow]; ring

/-- The terms with exponents `2, …, K + 1` bound the logarithmic correction from above. -/
theorem primeCorrection_le_neg_Taylor (p : Nat.Primes) (K : ℕ) :
    primeCorrection p ≤ -(∑ i ∈ range K, 1 / (((i + 2 : ℕ) : ℝ) * (p.val : ℝ) ^ (i + 2))) := by
  let x : ℝ := 1 / (p.val : ℝ)
  obtain ⟨hx0, hxhalf⟩ : 0 ≤ x ∧ x ≤ 1 / 2 := prime_reciprocal_bounds p
  have hx : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hpartial := h.summable.sum_le_tsum (range (K + 1))
    (fun i _ => div_nonneg (pow_nonneg hx0 _) (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1))
  rw [h.tsum_eq, Finset.sum_range_succ'] at hpartial
  have htail : (∑ i ∈ range K, x ^ (i + 1 + 1) / ((i + 1 : ℕ) + 1 : ℝ)) =
      ∑ i ∈ range K, 1 / (((i + 2 : ℕ) : ℝ) * (p.val : ℝ) ^ (i + 2)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℝ) + 1 + 1 = ((i + 2 : ℕ) : ℝ) := by push_cast; ring
    simp only [Nat.cast_add, Nat.cast_one, ← hi, x, div_pow, one_pow, div_div]
    rw [mul_comm]
  change (∑ i ∈ range K, x ^ (i + 1 + 1) / ((i + 1 : ℕ) + 1 : ℝ)) +
    x ^ (0 + 1 : ℕ) / ((0 : ℝ) + 1) ≤ -Real.log (1 - x) at hpartial
  rw [htail] at hpartial
  simp only [zero_add, pow_one, div_one] at hpartial
  change Real.log (1 - x) + x ≤ _
  linarith

theorem eulerMascheroniConstant_le_harmonic_sub_log (k : ℕ) (hk : 0 < k) :
    Real.eulerMascheroniConstant ≤ (harmonic k : ℝ) - Real.log k := by
  have h := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k).le
  simpa [Real.eulerMascheroniSeq', hk.ne'] using h

private theorem taylor_sum_eq_Icc (p : Nat.Primes) (K : ℕ) :
    (∑ j ∈ Icc 2 K, 1 / ((j : ℝ) * (p.val : ℝ) ^ j)) =
      ∑ i ∈ range (K - 1), 1 / (((i + 2 : ℕ) : ℝ) * (p.val : ℝ) ^ (i + 2)) := by
  have hinterval : Ico 2 (K + 1) = Icc 2 K := by
    ext n
    simp only [mem_Ico, mem_Icc, Nat.lt_succ_iff]
  rw [← hinterval, Finset.sum_Ico_eq_sum_range, show K + 1 - 2 = K - 1 by omega]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm 2 i]

/-- A finite upper bound for the frozen constant with an independent Taylor cutoff for each prime.
Both finite sums are rational. Only `log k` still needs a real interval bound. -/
theorem mertensConstant_le_finite (k : ℕ) (hk : 0 < k) (primes : Finset Nat.Primes)
    (K : Nat.Primes → ℕ) :
    mertensConstant ≤ (harmonic k : ℝ) - Real.log k -
      ∑ p ∈ primes, ∑ j ∈ Icc 2 (K p), 1 / ((j : ℝ) * (p.val : ℝ) ^ j) := by
  simp_rw [taylor_sum_eq_Icc]
  have hnonneg (p : Nat.Primes) : 0 ≤ -primeCorrection p := by
    simpa only [Finset.range_zero, Finset.sum_empty, neg_zero, neg_nonneg] using
      primeCorrection_le_neg_Taylor p 0
  have hinfinite := summable_primeCorrection.neg.sum_le_tsum primes (fun p _ => hnonneg p)
  have hfinite : (∑ p ∈ primes, ∑ i ∈ range (K p - 1),
      1 / (((i + 2 : ℕ) : ℝ) * (p.val : ℝ) ^ (i + 2))) ≤ ∑ p ∈ primes, -primeCorrection p :=
    Finset.sum_le_sum (fun p _ => by linarith only [primeCorrection_le_neg_Taylor p (K p - 1)])
  have htail := hfinite.trans hinfinite
  rw [tsum_neg] at htail
  unfold mertensConstant
  linarith only [htail, eulerMascheroniConstant_le_harmonic_sub_log k hk]

/-- The finite analytic bound transfers to a signed integer upper bound at a common scale. -/
theorem mertensConstant_le_scaled {Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k)
    (primes : Finset Nat.Primes) (K : Nat.Primes → ℕ) {H L C G : ℤ}
    (hH : (harmonic k : ℝ) ≤ H / (Q : ℝ)) (hL : (L : ℝ) / Q ≤ Real.log k)
    (hC : (C : ℝ) / Q ≤ ∑ p ∈ primes, ∑ j ∈ Icc 2 (K p), 1 / ((j : ℝ) * (p.val : ℝ) ^ j))
    (hcheck : H - L - C ≤ G) : mertensConstant ≤ (G : ℝ) / Q := by
  have hcheckR : (H : ℝ) - L - C ≤ G := by exact_mod_cast hcheck
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hscaled := div_le_div_of_nonneg_right hcheckR hQ'.le
  simp only [sub_div] at hscaled
  linarith only [mertensConstant_le_finite k hk primes K, hH, hL, hC, hscaled]

theorem strictPrimeSum_mono : Monotone strictPrimeSum := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpa, hprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hpa).trans_le hab), hprime⟩
  · intro p _ _
    positivity

/-- A half-open bin contributes at least its prime count times the reciprocal of its last point. -/
theorem bin_count_le_increment {a b c : ℕ} (hb : 2 ≤ b)
    (hc : c ≤ ((Ico a b).filter Nat.Prime).card) :
    (c : ℝ) / ((b - 1 : ℕ) : ℝ) ≤
      ∑ p ∈ (Ico a b).filter Nat.Prime, 1 / (p : ℝ) := by
  have hden : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
  calc
    _ ≤ (((Ico a b).filter Nat.Prime).card : ℝ) / ((b - 1 : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hden.le
    _ = ∑ _p ∈ (Ico a b).filter Nat.Prime, 1 / ((b - 1 : ℕ) : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hin, hprime⟩ := Finset.mem_filter.mp hp
      have hlt := (Finset.mem_Ico.mp hin).2
      exact one_div_le_one_div_of_le (by exact_mod_cast hprime.pos)
        (by exact_mod_cast (show p ≤ b - 1 by omega))

/-- An upper envelope at the right endpoint and a strict prime-sum lower envelope at the left
endpoint suffice throughout the cell, including both integral endpoints. -/
theorem lower_of_cell {a n b : ℕ} (hn : 2 ≤ n) (han : a ≤ n) (hnb : n ≤ b)
    {L U G E : ℝ}
    (hL : L ≤ strictPrimeSum a) (hU : Real.log (Real.log b) ≤ U)
    (hG : mertensConstant ≤ G) (hE : E ≤ 2964e-9 / Real.log b)
    (hcheck : U + G - E ≤ L) :
    Real.log (Real.log n) + mertensConstant - 2964e-9 / Real.log n ≤ strictPrimeSum n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnbR : (n : ℝ) ≤ b := by exact_mod_cast hnb
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog : Real.log (n : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (zero_lt_one.trans hn1) hnbR
  have hloglog := Real.log_le_log hlogn hlog
  have herror : (2964e-9 : ℝ) / Real.log b ≤ 2964e-9 / Real.log n :=
    div_le_div_of_nonneg_left (by norm_num) hlogn hlog
  have hmon := strictPrimeSum_mono han
  linarith only [hloglog, herror, hmon, hL, hU, hG, hE, hcheck]

/-- Integer comparisons use one common positive scale. `errorLower` rounds the term being
subtracted down. The other two analytic bounds round up. -/
structure Cell where
  left : ℕ
  right : ℕ
  primeSumLower : ℤ
  logLogUpper : ℤ
  errorLower : ℤ

def Cell.Valid (Q : ℕ) (constantUpper : ℤ) (cell : Cell) : Prop :=
  (cell.primeSumLower : ℝ) / Q ≤ strictPrimeSum cell.left ∧
  Real.log (Real.log cell.right) ≤ cell.logLogUpper / (Q : ℝ) ∧
  (cell.errorLower : ℝ) / Q ≤ 2964e-9 / Real.log cell.right ∧
  cell.logLogUpper + constantUpper - cell.errorLower ≤ cell.primeSumLower

theorem Cell.lower {Q : ℕ} (hQ : 0 < Q) {constantUpper : ℤ}
    (hG : mertensConstant ≤ (constantUpper : ℝ) / Q) {cell : Cell}
    (hcell : cell.Valid Q constantUpper) {n : ℕ}
    (hn : 2 ≤ n) (hleft : cell.left ≤ n) (hright : n ≤ cell.right) :
    Real.log (Real.log n) + mertensConstant - 2964e-9 / Real.log n ≤ strictPrimeSum n := by
  obtain ⟨hL, hU, hE, hcheck⟩ := hcell
  apply lower_of_cell hn hleft hright hL hU hG hE
  have hcheckR : (cell.logLogUpper : ℝ) + (constantUpper : ℝ) - (cell.errorLower : ℝ) ≤
      (cell.primeSumLower : ℝ) := by exact_mod_cast hcheck
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right hcheckR (by exact_mod_cast hQ.le)

/-- A family of checked cells covering the frozen half-open interval gives the exact frozen
conclusion. Each cell may begin at the excluded lower endpoint. -/
theorem frozen_lower_of_cells {Q : ℕ} (hQ : 0 < Q) {constantUpper : ℤ}
    (hG : mertensConstant ≤ (constantUpper : ℝ) / Q) (cells : Finset Cell)
    (hvalid : ∀ cell ∈ cells, cell.Valid Q constantUpper)
    (hcover : ∀ n : ℕ, 10 ^ 10 < n → n ≤ 10 ^ 12 →
      ∃ cell ∈ cells, cell.left ≤ n ∧ n ≤ cell.right) :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes),
      (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), (10 : ℕ) ^ (10 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) →
      Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤
        ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro n hlo hhi
  obtain ⟨cell, hmem, hleft, hright⟩ := hcover n hlo hhi
  exact Cell.lower hQ hG (hvalid cell hmem) ((by norm_num : 2 ≤ (10 : ℕ) ^ 10).trans hlo.le)
    hleft hright

end

end MertensDirectCells

#print axioms MertensDirectCells.mertensConstant_le_finite
#print axioms MertensDirectCells.frozen_lower_of_cells
