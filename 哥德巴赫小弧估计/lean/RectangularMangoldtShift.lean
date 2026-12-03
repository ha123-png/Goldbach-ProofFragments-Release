import OddPrimeFejerShifts
import PrimeToMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace Goldbach.PrivateResearch

/-- The usual positive-shift Mangoldt correlation, cutting off the base index. -/
noncomputable def rectangularMangoldtShift (n h : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h)

private noncomputable def oddPrimeLogCoeff (k : ℕ) : ℝ :=
  if k.Prime ∧ k ≠ 2 then Real.log (k : ℝ) else 0

local notation "Λ" => ArithmeticFunction.vonMangoldt

private theorem oddPrimeLogCoeff_nonneg (k : ℕ) : 0 ≤ oddPrimeLogCoeff k := by
  unfold oddPrimeLogCoeff
  split
  · exact Real.log_natCast_nonneg k
  · exact le_rfl

private theorem oddPrimeLogCoeff_le (k : ℕ) : oddPrimeLogCoeff k ≤ Λ k := by
  by_cases hk : k.Prime ∧ k ≠ 2
  · simp only [oddPrimeLogCoeff, ite_eq_left hk, ArithmeticFunction.vonMangoldt_apply_prime hk.1, le_rfl]
  · simp only [oddPrimeLogCoeff, ite_eq_right hk]
    exact ArithmeticFunction.vonMangoldt_nonneg

private theorem sum_mangoldt_sub_oddPrimeLogCoeff_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), (Λ k - oddPrimeLogCoeff k)) ≤
      3 * Real.sqrt n * Real.log (2 * (n : ℝ)) := by
  have hBase : (∑ k ∈ range (n + 1), (Λ k - fullPrimeLog k)) ≤ 2 * Real.sqrt n * Real.log n := by
    have h := norm_fullMangoldtSeries_sub_primeLogSeries_le n 0
    simp only [fullMangoldtSeries, fullPrimeLogSeries, mul_zero, primeSeriesPhase,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib] at h
    exact (le_abs_self _).trans h
  have hTwo (k : ℕ) : fullPrimeLog k - oddPrimeLogCoeff k = if k = 2 then Real.log 2 else 0 := by
    by_cases hk : k = 2
    · subst k
      simp [fullPrimeLog, oddPrimeLogCoeff, Nat.prime_two]
    · by_cases hp : k.Prime <;> simp [fullPrimeLog, oddPrimeLogCoeff, hp, hk]
  have hSqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hX : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hLog : Real.log n ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (zero_lt_one.trans_le hX) (by linarith)
  have hLogTwo : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hLn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  calc
    _ = (∑ k ∈ range (n + 1), (Λ k - fullPrimeLog k)) +
        ∑ k ∈ range (n + 1), (fullPrimeLog k - oddPrimeLogCoeff k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ 2 * Real.sqrt n * Real.log n + Real.log 2 := by
      apply add_le_add hBase
      simp only [hTwo, Finset.sum_ite_eq']
      split
      · exact le_rfl
      · exact Real.log_nonneg (by norm_num)
    _ ≤ 2 * Real.sqrt n * Real.log (2 * (n : ℝ)) + Real.sqrt n * Real.log (2 * (n : ℝ)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hLog (by positivity)) (hLogTwo.trans ?_)
      exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hSqrt hLn)
    _ = _ := by ring

private theorem oddPrimeLogShift_nat_eq_clipped (n h : ℕ) :
    oddPrimeLogShift n (h : ℤ) = ∑ k ∈ (range (n + 1)).filter (fun k => k + h ≤ n),
      oddPrimeLogCoeff k * oddPrimeLogCoeff (k + h) := by
  rw [oddPrimeLogShift_nat]
  simp only [oddPrimeIndices, Finset.filter_filter, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k + h ≤ n <;> by_cases hp : k.Prime ∧ k ≠ 2 <;>
    by_cases hq : (k + h).Prime ∧ k + h ≠ 2 <;> simp [oddPrimeLogCoeff, hk, hp, hq]

/-- Removing the proper prime powers and the prime 2 costs two coefficient
masses. The end effect costs at most `h` terms. -/
theorem abs_oddPrimeLogShift_sub_rectangularMangoldtShift_le {n h : ℕ} (hn : 1 ≤ n) (hh : h ≤ n) :
    |oddPrimeLogShift n (h : ℤ) - rectangularMangoldtShift n h| ≤
      (6 * Real.sqrt n + (h : ℝ)) * (Real.log (2 * (n : ℝ))) ^ 2 := by
  let S := range (n + 1)
  let F := S.filter (fun k => k + h ≤ n)
  let G := S.filter (fun k => ¬ k + h ≤ n)
  let p := oddPrimeLogCoeff
  let d (k : ℕ) := Λ k - p k
  let L := Real.log (2 * (n : ℝ))
  have hd (k : ℕ) : 0 ≤ d k := sub_nonneg.mpr (oddPrimeLogCoeff_le k)
  have hX : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hL : 0 ≤ L := Real.log_nonneg (show 1 ≤ 2 * (n : ℝ) by linarith)
  have hUpper (i : ℕ) (hi : i ≤ 2 * n) : Λ i ≤ L := by
    refine (ArithmeticFunction.vonMangoldt_le_log (n := i)).trans ?_
    by_cases hi₀ : i = 0
    · simpa [hi₀] using hL
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi₀)) (by exact_mod_cast hi)
  have hRect : rectangularMangoldtShift n h = ∑ k ∈ S, Λ k * Λ (k + h) := by
    unfold rectangularMangoldtShift
    apply Finset.sum_subset
    · intro k hk; have hkn := (Finset.mem_Icc.mp hk).2; exact Finset.mem_range.mpr (by omega)
    · intro k hk hkn
      have hkn' := Finset.mem_range.mp hk
      have hk₀ : k = 0 := by simp only [Finset.mem_Icc] at hkn; omega
      simp [hk₀]
  have hSplit : rectangularMangoldtShift n h - oddPrimeLogShift n (h : ℤ) =
      (∑ k ∈ F, (Λ k * Λ (k + h) - p k * p (k + h))) + ∑ k ∈ G, Λ k * Λ (k + h) := by
    rw [hRect, oddPrimeLogShift_nat_eq_clipped]
    change (∑ k ∈ S, Λ k * Λ (k + h)) - (∑ k ∈ F, p k * p (k + h)) = _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => k + h ≤ n) (fun k => Λ k * Λ (k + h))]
    change (∑ k ∈ F, Λ k * Λ (k + h)) + (∑ k ∈ G, Λ k * Λ (k + h)) - _ = _
    rw [Finset.sum_sub_distrib]
    ring
  have hNonneg : 0 ≤ rectangularMangoldtShift n h - oddPrimeLogShift n (h : ℤ) := by
    rw [hSplit]
    apply add_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_)
    · intro k _
      exact sub_nonneg.mpr (mul_le_mul (oddPrimeLogCoeff_le k) (oddPrimeLogCoeff_le (k + h))
        (oddPrimeLogCoeff_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
    · intro k _
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hMask (k : ℕ) (hk : k ∈ F) : Λ k * Λ (k + h) - p k * p (k + h) ≤ L * (d k + d (k + h)) := by
    have hk₁ := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hFirst : p k ≤ L := (oddPrimeLogCoeff_le k).trans (hUpper k (by omega))
    have hSecond : Λ (k + h) ≤ L := hUpper (k + h) (by omega)
    calc
      _ = Λ (k + h) * d k + p k * d (k + h) := by dsimp only [d]; ring
      _ ≤ L * d k + L * d (k + h) := add_le_add
        (mul_le_mul_of_nonneg_right hSecond (hd k)) (mul_le_mul_of_nonneg_right hFirst (hd (k + h)))
      _ = _ := by ring
  have hS₁ : (∑ k ∈ F, d k) ≤ ∑ k ∈ S, d k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hd k)
  have hS₂ : (∑ k ∈ F, d (k + h)) ≤ ∑ k ∈ S, d k := by
    have hImage : F.image (fun k => k + h) ⊆ S := by
      intro k hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hl).2)
    rw [← Finset.sum_image (f := d) (g := fun k => k + h) (by
      intro a _ b _ hab
      exact Nat.add_right_cancel hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hImage (fun k _ _ => hd k)
  have hCore : (∑ k ∈ F, (Λ k * Λ (k + h) - p k * p (k + h))) ≤ 6 * Real.sqrt n * L ^ 2 := calc
    _ ≤ ∑ k ∈ F, L * (d k + d (k + h)) := Finset.sum_le_sum hMask
    _ = L * ((∑ k ∈ F, d k) + ∑ k ∈ F, d (k + h)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ L * ((3 * Real.sqrt n * L) + (3 * Real.sqrt n * L)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hS₁.trans (sum_mangoldt_sub_oddPrimeLogCoeff_le hn))
        (hS₂.trans (sum_mangoldt_sub_oddPrimeLogCoeff_le hn))) hL
    _ = _ := by ring
  have hCount : G.card ≤ h := by
    have hSub : G ⊆ Ioc (n - h) n := by
      intro k hk
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.mp hk
      have hk₃ := Finset.mem_range.mp hk₁
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    exact (Finset.card_le_card hSub).trans (by rw [Nat.card_Ioc]; omega)
  have hEdge : (∑ k ∈ G, Λ k * Λ (k + h)) ≤ (h : ℝ) * L ^ 2 := calc
    _ ≤ ∑ _k ∈ G, L ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hk₁ := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      rw [pow_two]
      exact mul_le_mul (hUpper k (by omega)) (hUpper (k + h) (by omega)) ArithmeticFunction.vonMangoldt_nonneg hL
    _ = (G.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount) (sq_nonneg L)
  rw [abs_sub_comm, abs_of_nonneg hNonneg, hSplit]
  exact (add_le_add hCore hEdge).trans_eq (by change _ = (6 * Real.sqrt n + (h : ℝ)) * L ^ 2; ring)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.abs_oddPrimeLogShift_sub_rectangularMangoldtShift_le
