import RectangularMangoldtShift
import NearRootVaughanTypeI
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset

namespace Goldbach.PrivateResearch

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- The ordinary positive-shift correlation with base index in `(a,b]`. -/
noncomputable def rectangularMangoldtIntervalShift (a b h : ℕ) : ℝ :=
  ∑ k ∈ Ioc a b, Λ k * Λ (k + h)

theorem rectangularMangoldtShift_eq_prefix_add_interval {n X h : ℕ} (hX : X ≤ n) :
    rectangularMangoldtShift n h = rectangularMangoldtShift X h + rectangularMangoldtIntervalShift X n h := by
  have hI (m : ℕ) : Icc 1 m = Ioc 0 m := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  have hDisjoint : Disjoint (Ioc 0 X) (Ioc X n) := by
    apply Finset.disjoint_left.mpr
    intro k hk hl
    exact (not_lt_of_ge (Finset.mem_Ioc.mp hk).2) (Finset.mem_Ioc.mp hl).1
  unfold rectangularMangoldtShift rectangularMangoldtIntervalShift
  simp only [hI]
  rw [← Finset.sum_union hDisjoint, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hX]

theorem rectangularMangoldtShift_nonneg (n h : ℕ) : 0 ≤ rectangularMangoldtShift n h := by
  unfold rectangularMangoldtShift
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    ArithmeticFunction.vonMangoldt_nonneg

/-- Omitting a prefix of length `X` loses at most `X` products of size
`log(2n)^2` for every shift `h ≤ n`. -/
theorem rectangularMangoldtShift_prefix_le {n X h : ℕ} (hX : X ≤ n) (hh : h ≤ n) :
    rectangularMangoldtShift X h ≤ (X : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := by
  let L := Real.log (2 * (n : ℝ))
  have hL : 0 ≤ L := by
    cases n with
    | zero => simp [L]
    | succ n =>
        have hnR : (1 : ℝ) ≤ (n.succ : ℕ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
        exact Real.log_nonneg (by linarith)
  have hBound {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ 2 * n) : Λ k ≤ L :=
    (ArithmeticFunction.vonMangoldt_le_log (n := k)).trans
      (Real.log_le_log (Nat.cast_pos.mpr hk₀) (by exact_mod_cast hk))
  unfold rectangularMangoldtShift
  calc
    _ ≤ ∑ _k ∈ Icc 1 X, L ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk₀, hkX⟩ := Finset.mem_Icc.mp hk
      rw [pow_two]
      exact mul_le_mul (hBound hk₀ (by omega)) (hBound (by omega) (by omega))
        ArithmeticFunction.vonMangoldt_nonneg hL
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [L]

theorem abs_rectangularMangoldtShift_sub_interval_le {n X h : ℕ} (hX : X ≤ n) (hh : h ≤ n) :
    |rectangularMangoldtShift n h - rectangularMangoldtIntervalShift X n h| ≤
      (X : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := by
  rw [rectangularMangoldtShift_eq_prefix_add_interval hX, add_sub_cancel_right,
    abs_of_nonneg (rectangularMangoldtShift_nonneg X h)]
  exact rectangularMangoldtShift_prefix_le hX hh

theorem eventually_rectangularMangoldtShift_prefix_le_rpow_of_lt {θ γ : ℝ} (hθγ : θ < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ X h : ℕ, X ≤ n → h ≤ n → (X : ℝ) ≤ (n : ℝ) ^ θ →
      rectangularMangoldtShift X h ≤ (n : ℝ) ^ γ := by
  let κ := (γ - θ) / 2
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_logScale_le_rpow
    (ε := κ) (a := 1) hκ (by norm_num)] with n hn hGrow
  intro X h hX hh hXpow
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hLogTwo : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)).trans_eq (by norm_num)
  have hLog : Real.log (2 * (n : ℝ)) ≤ (n : ℝ) ^ κ := by
    rw [Real.log_mul (by norm_num) hn₀.ne']
    have h := (add_le_add hLogTwo (le_refl (Real.log (n : ℝ)))).trans hGrow
    simpa only [one_mul] using h
  have hLog₀ : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  calc
    _ ≤ (X : ℝ) * Real.log (2 * (n : ℝ)) ^ 2 := rectangularMangoldtShift_prefix_le hX hh
    _ ≤ (n : ℝ) ^ θ * ((n : ℝ) ^ κ) ^ 2 :=
      mul_le_mul hXpow (pow_le_pow_left₀ hLog₀ hLog 2) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
      congr 1
      norm_num [κ]

theorem eventually_rectangularMangoldtShift_prefix_le_rpow :
    ∀ᶠ n : ℕ in atTop, ∀ X h : ℕ, X ≤ n → h ≤ n → (X : ℝ) ≤ (n : ℝ) ^ (11 / 20 : ℝ) →
      rectangularMangoldtShift X h ≤ (n : ℝ) ^ (29 / 50 : ℝ) :=
  eventually_rectangularMangoldtShift_prefix_le_rpow_of_lt (by norm_num)

/-- The real dyadic endpoint and its inclusive natural cutoff. -/
noncomputable def rectangularDyadicPoint (n j : ℕ) : ℝ := (n : ℝ) / (2 : ℝ) ^ j

noncomputable def rectangularDyadicCutoff (n j : ℕ) : ℕ := ⌊rectangularDyadicPoint n j⌋₊

theorem rectangularDyadicPoint_eq_two_mul_succ (n j : ℕ) :
    rectangularDyadicPoint n j = 2 * rectangularDyadicPoint n (j + 1) := by
  unfold rectangularDyadicPoint
  rw [pow_succ]
  field_simp

theorem rectangularDyadicPoint_antitone (n : ℕ) : Antitone (rectangularDyadicPoint n) := by
  intro i j hij
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)

theorem rectangularDyadicCutoff_antitone (n : ℕ) : Antitone (rectangularDyadicCutoff n) := by
  intro i j hij
  exact Nat.floor_mono (rectangularDyadicPoint_antitone n hij)

theorem rectangularDyadicCutoff_zero (n : ℕ) : rectangularDyadicCutoff n 0 = n := by
  simp [rectangularDyadicCutoff, rectangularDyadicPoint]

/-- The (j)-th slice uses exactly the real interval `(X,2X]` at
`X = n / 2^(j+1)`, including cases where the endpoints are nonintegral. -/
noncomputable def rectangularDyadicSliceShift (n h j : ℕ) : ℝ :=
  rectangularMangoldtIntervalShift (rectangularDyadicCutoff n (j + 1)) (rectangularDyadicCutoff n j) h

theorem mem_rectangularDyadicSlice_iff {n j k : ℕ} :
    k ∈ Ioc (rectangularDyadicCutoff n (j + 1)) (rectangularDyadicCutoff n j) ↔
      rectangularDyadicPoint n (j + 1) < (k : ℝ) ∧ (k : ℝ) ≤ 2 * rectangularDyadicPoint n (j + 1) := by
  have h₀ (i : ℕ) : 0 ≤ rectangularDyadicPoint n i := by unfold rectangularDyadicPoint; positivity
  rw [Finset.mem_Ioc, rectangularDyadicCutoff, rectangularDyadicCutoff, Nat.floor_lt (h₀ _),
    Nat.le_floor_iff (h₀ _), rectangularDyadicPoint_eq_two_mul_succ n j]

theorem rectangularMangoldtShift_eq_dyadic_prefix_add_slices (n h J : ℕ) :
    rectangularMangoldtShift n h = rectangularMangoldtShift (rectangularDyadicCutoff n J) h +
      ∑ j ∈ range J, rectangularDyadicSliceShift n h j := by
  induction J with
  | zero => simp [rectangularDyadicCutoff_zero]
  | succ J hJ =>
      rw [hJ, Finset.sum_range_succ, rectangularMangoldtShift_eq_prefix_add_interval
        (rectangularDyadicCutoff_antitone n (Nat.le_succ J))]
      unfold rectangularDyadicSliceShift
      ring

/-- A real upper bound on the discarded endpoint controls the pointwise
cost of dropping the complete dyadic prefix. -/
theorem abs_rectangularMangoldtShift_sub_dyadicSlices_le {n h J : ℕ} {U : ℝ}
    (hh : h ≤ n) (hU : rectangularDyadicPoint n J ≤ U) :
    |rectangularMangoldtShift n h - ∑ j ∈ range J, rectangularDyadicSliceShift n h j| ≤
      U * (Real.log (2 * (n : ℝ))) ^ 2 := by
  have hCutN : rectangularDyadicCutoff n J ≤ n := by
    simpa only [rectangularDyadicCutoff_zero] using rectangularDyadicCutoff_antitone n (Nat.zero_le J)
  have hCut : (rectangularDyadicCutoff n J : ℝ) ≤ U := by
    have hNonneg : 0 ≤ rectangularDyadicPoint n J := by unfold rectangularDyadicPoint; positivity
    exact (Nat.floor_le hNonneg).trans hU
  rw [rectangularMangoldtShift_eq_dyadic_prefix_add_slices n h J, add_sub_cancel_right,
    abs_of_nonneg (rectangularMangoldtShift_nonneg _ _)]
  exact (rectangularMangoldtShift_prefix_le hCutN hh).trans (mul_le_mul_of_nonneg_right hCut (sq_nonneg _))

theorem sum_rectangularDyadicSlice_starts (n J : ℕ) :
    (∑ j ∈ range J, rectangularDyadicPoint n (j + 1)) = (n : ℝ) - rectangularDyadicPoint n J := by
  induction J with
  | zero => simp [rectangularDyadicPoint]
  | succ J hJ =>
      rw [Finset.sum_range_succ, hJ, rectangularDyadicPoint_eq_two_mul_succ n J]
      ring

theorem rectangularMangoldtShift_sub_mul_eq_dyadic_slice_errors (n h J : ℕ) (s : ℝ) :
    rectangularMangoldtShift n h - (n : ℝ) * s =
      (rectangularMangoldtShift (rectangularDyadicCutoff n J) h - rectangularDyadicPoint n J * s) +
        ∑ j ∈ range J, (rectangularDyadicSliceShift n h j - rectangularDyadicPoint n (j + 1) * s) := by
  rw [rectangularMangoldtShift_eq_dyadic_prefix_add_slices n h J, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_rectangularDyadicSlice_starts]
  ring

/-- Choose the last discarded real endpoint within a factor of two of the
prefix scale. Every retained slice then has base at least that endpoint. -/
theorem exists_rectangularDyadicPoint_near_rpow_of_lt_one {θ : ℝ} (hθ : θ < 1) {n : ℕ} (hn : 2 ≤ n) :
    ∃ J : ℕ, 0 < J ∧ (n : ℝ) ^ θ / 2 < rectangularDyadicPoint n J ∧
      rectangularDyadicPoint n J ≤ (n : ℝ) ^ θ := by
  classical
  let U := (n : ℝ) ^ θ
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hU : 0 < U := Real.rpow_pos_of_pos hn₀ _
  have hEx : ∃ J : ℕ, rectangularDyadicPoint n J ≤ U := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((n : ℝ) / U) (by norm_num : (1 : ℝ) < 2)
    refine ⟨J, ?_⟩
    unfold rectangularDyadicPoint
    apply (div_le_iff₀ (by positivity)).mpr
    exact ((div_le_iff₀ hU).mp hJ.le).trans_eq (mul_comm _ _)
  let J := Nat.find hEx
  have hJ : rectangularDyadicPoint n J ≤ U := Nat.find_spec hEx
  have hNotZero : J ≠ 0 := by
    intro hZero
    have hN : (n : ℝ) ≤ U := by simpa only [hZero, rectangularDyadicPoint, pow_zero, div_one] using hJ
    have hLt : U < (n : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hn₁ hθ
    exact (not_lt_of_ge hN) hLt
  have hPrev : U < rectangularDyadicPoint n (J - 1) :=
    lt_of_not_ge (Nat.find_min hEx (show J - 1 < J by omega))
  have hTwice : rectangularDyadicPoint n (J - 1) = 2 * rectangularDyadicPoint n J := by
    rw [rectangularDyadicPoint_eq_two_mul_succ, show J - 1 + 1 = J by omega]
  rw [hTwice] at hPrev
  exact ⟨J, Nat.pos_of_ne_zero hNotZero, by linarith, hJ⟩

theorem exists_rectangularDyadicPoint_near_rpow {n : ℕ} (hn : 2 ≤ n) :
    ∃ J : ℕ, 0 < J ∧ (n : ℝ) ^ (11 / 20 : ℝ) / 2 < rectangularDyadicPoint n J ∧
      rectangularDyadicPoint n J ≤ (n : ℝ) ^ (11 / 20 : ℝ) :=
  exists_rectangularDyadicPoint_near_rpow_of_lt_one (by norm_num) hn

/-- A single depth works simultaneously for every permitted shift, and all
retained slices have a real base above half the prefix threshold. -/
theorem eventually_exists_rectangularMangoldtShift_dyadic_decomposition_of_exponents {θ γ : ℝ}
    (hθ : θ < 1) (hθγ : θ < γ) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, 0 < J ∧ rectangularDyadicPoint n J ≤ (n : ℝ) ^ θ ∧
      (∀ j ∈ range J, (n : ℝ) ^ θ / 2 < rectangularDyadicPoint n (j + 1)) ∧
      ∀ h ≤ n, |rectangularMangoldtShift n h - ∑ j ∈ range J, rectangularDyadicSliceShift n h j| ≤
        (n : ℝ) ^ γ := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_rectangularMangoldtShift_prefix_le_rpow_of_lt hθγ]
    with n hn hPrefix
  obtain ⟨J, hJ₀, hJlo, hJhi⟩ := exists_rectangularDyadicPoint_near_rpow_of_lt_one hθ hn
  refine ⟨J, hJ₀, hJhi, ?_, ?_⟩
  · intro j hj
    exact hJlo.trans_le (rectangularDyadicPoint_antitone n (Finset.mem_range.mp hj))
  · intro h hh
    have hCutN : rectangularDyadicCutoff n J ≤ n := by
      simpa only [rectangularDyadicCutoff_zero] using rectangularDyadicCutoff_antitone n (Nat.zero_le J)
    have hCut : (rectangularDyadicCutoff n J : ℝ) ≤ (n : ℝ) ^ θ := by
      have hNonneg : 0 ≤ rectangularDyadicPoint n J := by unfold rectangularDyadicPoint; positivity
      exact (Nat.floor_le hNonneg).trans hJhi
    rw [rectangularMangoldtShift_eq_dyadic_prefix_add_slices n h J, add_sub_cancel_right,
      abs_of_nonneg (rectangularMangoldtShift_nonneg _ _)]
    exact hPrefix _ _ hCutN hh hCut

theorem eventually_exists_rectangularMangoldtShift_dyadic_decomposition :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, 0 < J ∧ rectangularDyadicPoint n J ≤ (n : ℝ) ^ (11 / 20 : ℝ) ∧
      (∀ j ∈ range J, (n : ℝ) ^ (11 / 20 : ℝ) / 2 < rectangularDyadicPoint n (j + 1)) ∧
      ∀ h ≤ n, |rectangularMangoldtShift n h - ∑ j ∈ range J, rectangularDyadicSliceShift n h j| ≤
        (n : ℝ) ^ (29 / 50 : ℝ) :=
  eventually_exists_rectangularMangoldtShift_dyadic_decomposition_of_exponents (by norm_num) (by norm_num)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.abs_rectangularMangoldtShift_sub_interval_le
#print axioms Goldbach.PrivateResearch.eventually_rectangularMangoldtShift_prefix_le_rpow
#print axioms Goldbach.PrivateResearch.mem_rectangularDyadicSlice_iff
#print axioms Goldbach.PrivateResearch.rectangularMangoldtShift_eq_dyadic_prefix_add_slices
#print axioms Goldbach.PrivateResearch.sum_rectangularDyadicSlice_starts
#print axioms Goldbach.PrivateResearch.exists_rectangularDyadicPoint_near_rpow
#print axioms Goldbach.PrivateResearch.rectangularMangoldtShift_sub_mul_eq_dyadic_slice_errors
#print axioms Goldbach.PrivateResearch.eventually_exists_rectangularMangoldtShift_dyadic_decomposition
#print axioms Goldbach.PrivateResearch.abs_rectangularMangoldtShift_sub_dyadicSlices_le
#print axioms Goldbach.PrivateResearch.eventually_exists_rectangularMangoldtShift_dyadic_decomposition_of_exponents
