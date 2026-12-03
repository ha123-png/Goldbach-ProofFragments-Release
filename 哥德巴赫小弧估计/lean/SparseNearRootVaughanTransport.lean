import SparseNearRootBandScale
import FrozenCubePrefixBudget

open Filter Finset

namespace Goldbach.PrivateResearch

/-- Exact sharp-cutoff form of
`OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound` from the
verified UnconditionalMinorFiveSixths module. The input here is expressed
using the local full Mangoldt sum and natural reduced centers. -/
def SparseNearRootMangoldtVaughanInput : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (t : ℝ) (a q : ℕ),
    0 < q → a.Coprime q → |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 → q ≤ n →
      ‖fullMangoldtSeries n t‖ ≤ 16200 * (Real.log (n : ℝ)) ^ 4 *
        ((n : ℝ) / Real.sqrt q + (n : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt ((n : ℝ) * q))

private theorem norm_cubePrefixSpectrum_le_sqrt (n : ℕ) (t : ℝ) :
    ‖frozenCubePrefixSpectrum n t‖ ≤ Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  let P := frozenCubePrefixSupport n
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 ≤ L := by dsimp only [L]; linarith only [Real.log_natCast_nonneg n]
  have hSubset : P ⊆ Icc 1 n.sqrt := by
    intro p hp
    obtain ⟨hpRange, hpPrime, hpCube⟩ := mem_filter.mp hp
    have hSq : p ^ 2 ≤ n :=
      (Nat.pow_le_pow_right hpPrime.one_le (by decide : (2 : ℕ) ≤ 3)).trans hpCube
    exact mem_Icc.mpr ⟨hpPrime.one_le, Nat.le_sqrt'.mpr hSq⟩
  have hCard : P.card ≤ n.sqrt := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hSubset
  have hSqrt : ((n.sqrt : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  rw [frozenCubePrefixSpectrum, residualPolynomial_eq_sum]
  calc
    _ ≤ ∑ p ∈ P, ‖(Real.log (p : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((p : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P, L := by
      apply sum_le_sum
      intro p hp
      have hpPrime := (mem_filter.mp hp).2.1
      have hpLe := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
      have hLog := Real.log_le_log (Nat.cast_pos.mpr hpPrime.pos) (Nat.cast_le.mpr hpLe)
      dsimp only [L]
      linarith only [hLog]
    _ = (P.card : ℝ) * L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hCard).trans hSqrt) hL

/-- The sharp Vaughan estimate applies to the complete genuine frozen
prime spectrum on the standard near-root arcs. Both the proper prime
powers and the removed cube prefix cost only `O(√n L)` pointwise. -/
theorem eventually_sparseNearRoot_frozen_pointwise (hV : SparseNearRootMangoldtVaughanInput) :
    ∀ᶠ n : ℕ in atTop, ∀ (q a : ℕ) (t : ℝ),
      (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt (n : ℝ) →
      a.Coprime q → |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) →
      ‖frozenPrimeSpectrum n t‖ ≤
        48603 * (n : ℝ) ^ (4 / 5 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), hV] with n hn hVaughan
  intro q a t hqLow hqHigh hcop hdist
  let L := 1 + Real.log (n : ℝ)
  let N := (n : ℝ) ^ (4 / 5 : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hq0 : (0 : ℝ) < q := (Real.rpow_pos_of_pos hn0 _).trans_le hqLow
  have hSqrtN : Real.sqrt (n : ℝ) ≤ n := by
    calc
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = _ := Real.rpow_one _
  have hQn : q ≤ n := Nat.cast_le.mp (hqHigh.trans hSqrtN)
  have hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine hdist.trans (div_le_div_of_nonneg_left zero_le_one (pow_pos hq0 _) ?_)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hqHigh hq0.le
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hL4 : L ≤ L ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL1 (show (1 : ℕ) ≤ 4 by decide)
  have hLogL : Real.log (n : ℝ) ≤ L := by dsimp only [L]; linarith
  have hNL : Real.sqrt (n : ℝ) * L ≤ N * L ^ 4 := by
    apply mul_le_mul _ hL4 (zero_le_one.trans hL1) (Real.rpow_nonneg hn0.le _)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hMangoldt : ‖fullMangoldtSeries n t‖ ≤ 48600 * N * L ^ 4 := by
    have hA := hVaughan t a q (Nat.cast_pos.mp hq0) hcop hApprox hQn
    have hEnv := sparseNearRoot_vaughan_envelope_le hn1 hqLow hqHigh
    have hLogScale : 16200 * (Real.log (n : ℝ)) ^ 4 ≤ 16200 * L ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog0 hLogL _) (by norm_num)
    calc
      _ ≤ _ := hA
      _ ≤ 16200 * L ^ 4 * (3 * N) :=
        mul_le_mul hLogScale hEnv (by positivity) (by positivity)
      _ = _ := by ring
  have hError := norm_fullMangoldtSeries_sub_primeLogSeries_le n t
  have hPrime : ‖fullPrimeLogSeries n t‖ ≤ ‖fullMangoldtSeries n t‖ +
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    rw [← sub_sub_cancel (fullMangoldtSeries n t) (fullPrimeLogSeries n t)]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hError)
  rw [frozenPrimeSpectrum_eq_full_sub_cubePrefix]
  calc
    _ ≤ ‖fullPrimeLogSeries n t‖ + ‖frozenCubePrefixSpectrum n t‖ := norm_sub_le _ _
    _ ≤ (48600 * N * L ^ 4 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) +
        Real.sqrt (n : ℝ) * L :=
      add_le_add (hPrime.trans (add_le_add hMangoldt le_rfl)) (norm_cubePrefixSpectrum_le_sqrt n t)
    _ ≤ 48603 * N * L ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hLogL (show 0 ≤ 2 * Real.sqrt (n : ℝ) by positivity)
      linarith only [h, hNL]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_sparseNearRoot_frozen_pointwise
