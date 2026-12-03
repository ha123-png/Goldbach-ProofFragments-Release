import PositiveLimitingPrimePairError
import CenteredFejerCoefficients
import RectangularMangoldtShift
import RectangularPairCorrection

open Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The positive, even part of a prefix inside the medium Fejér band. -/
noncomputable def positiveMediumEvenPrimePrefix (n m : ℕ) : Finset ℕ :=
  (Ioc (packetBandRadius n / 2) m).filter Even

private theorem sum_range_mask_eq_positiveMediumEvenPrimePrefix (n m : ℕ) (f : ℕ → ℂ) :
    (∑ h ∈ range (m + 1), if packetBandRadius n / 2 < h ∧ Even h then f h else 0) =
      ∑ h ∈ positiveMediumEvenPrimePrefix n m, f h := by
  rw [← sum_filter]
  apply sum_congr ?_ (fun _ _ => rfl)
  ext h
  simp only [positiveMediumEvenPrimePrefix, mem_filter, mem_range, Nat.lt_succ_iff, mem_Ioc]
  tauto

private noncomputable def positiveLagTaper (n h : ℕ) : ℝ :=
  1 - plateauLagWeight (packetBandRadius n / 2) (h : ℤ)

/-- The actual Fejér pairing with a real sequence on the positive even shifts. -/
noncomputable def positiveWeightedPrimePairError (n : ℕ) (J : Finset ℕ) (d : ℕ → ℝ) : ℝ :=
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  (∑ h ∈ positiveMediumEvenPrimeNatShifts n,
    intervalWeightFourierMoment w (h : ℤ) * ((positiveLagTaper n h * d h : ℝ) : ℂ)).re

/-- The shifted Fejér moments are controlled by the tapered positive even
prefixes at their actual grid centers. -/
theorem abs_positiveWeightedPrimePairError_le_of_tapered_grid_prefix (n : ℕ) (J : Finset ℕ)
    (d : ℕ → ℝ) (K : ℕ → ℝ) :
    let M := packetFejerMesh n
    let B := 64 * (M - 1)
    (∀ j ∈ J, ∀ m ≤ B,
      ‖∑ h ∈ positiveMediumEvenPrimePrefix n m, integerFourierPhase (h : ℤ) ((j : ℝ) / M) *
        (((1 - plateauLagWeight (packetBandRadius n / 2) (h : ℤ)) * d h : ℝ) : ℂ)‖ ≤ K j) →
    |positiveWeightedPrimePairError n J d| ≤ (3 / (M : ℝ)) * ∑ j ∈ J, K j := by
  intro M B hPrefix
  let w := shiftedFejerPowerSum M J 64
  let D (h : ℤ) : ℂ := if packetBandRadius n / 2 < h.toNat ∧ Even h.toNat then
    ((positiveLagTaper n h.toNat * d h.toNat : ℝ) : ℂ) else 0
  have hPre : ∀ j ∈ J, ∀ m ≤ B,
      ‖∑ h ∈ range (m + 1), integerFourierPhase ((0 : ℤ) + (h : ℤ)) ((j : ℝ) / M) *
        D ((0 : ℤ) + (h : ℤ))‖ ≤ K j := by
    intro j hj m hm
    simp only [zero_add, D, Int.toNat_natCast, mul_ite, mul_zero,
      sum_range_mask_eq_positiveMediumEvenPrimePrefix]
    exact hPrefix j hj m hm
  have hPair := norm_shiftedFejerPower_moment_pair_le_of_grid_prefix
    (packetFejerMesh_pos n) 63 B 0 J D K hPre
  simp only [zero_add, D, Int.toNat_natCast, mul_ite, mul_zero,
    sum_range_mask_eq_positiveMediumEvenPrimePrefix] at hPair
  exact (Complex.abs_re_le_norm _).trans hPair

/-- The real deviation from the Hardy–Littlewood main term for the rectangular count. -/
noncomputable def rectangularPrimePairRealDeviation (n h : ℕ) : ℝ :=
  rectangularMangoldtShift n h - (n : ℝ) * (infiniteMangoldtCorrelation (h : ℤ)).re

private theorem infiniteMangoldtCorrelation_ofReal_re {h : ℤ} (hh : h ≠ 0) :
    ((infiniteMangoldtCorrelation h).re : ℂ) = infiniteMangoldtCorrelation h := by
  have hIm := congrArg Complex.im (conj_infiniteMangoldtCorrelation hh)
  simp only [Complex.conj_im] at hIm
  have hz : (infiniteMangoldtCorrelation h).im = 0 := by linarith only [hIm]
  apply Complex.ext <;> simp [hz]

theorem rectangularPrimePairDeviation_natCast_eq_real (n h : ℕ) (hh : 0 < h) :
    rectangularPrimePairDeviation n (h : ℤ) = (rectangularPrimePairRealDeviation n h : ℂ) := by
  simp only [rectangularPrimePairDeviation, rectangularPrimePairRealDeviation, Int.natAbs_natCast,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [infiniteMangoldtCorrelation_ofReal_re (by exact_mod_cast hh.ne')]

private theorem mediumEvenPrimeShifts_mem_neg (n : ℕ) (h : ℤ) :
    -h ∈ mediumEvenPrimeShifts n ↔ h ∈ mediumEvenPrimeShifts n := by
  simp only [mediumEvenPrimeShifts, evenFejerShifts, mem_filter, mem_Icc, abs_neg, even_neg]
  constructor <;> rintro ⟨⟨⟨hLo, hHi⟩, hEven⟩, hCut⟩ <;>
    exact ⟨⟨⟨by omega, by omega⟩, hEven⟩, hCut⟩

private theorem mediumEvenPrimeShifts_ne_zero {n : ℕ} {h : ℤ} (hh : h ∈ mediumEvenPrimeShifts n) :
    h ≠ 0 := by
  intro he
  have hLower := (mem_filter.mp hh).2
  rw [he, abs_zero] at hLower
  exact (not_lt_of_ge (Int.natCast_nonneg _)) hLower

private theorem sum_mediumEvenPrimeShifts_eq_positiveNat (n : ℕ) (f : ℤ → ℝ)
    (hf : ∀ h ∈ mediumEvenPrimeShifts n, f (-h) = f h) :
    (∑ h ∈ mediumEvenPrimeShifts n, f h) =
      2 * ∑ h ∈ positiveMediumEvenPrimeNatShifts n, f (h : ℤ) := by
  let S := mediumEvenPrimeShifts n
  let P := positiveMediumEvenPrimeShifts n
  have hNeg : (∑ h ∈ S.filter (fun h => ¬0 < h), f h) = ∑ h ∈ P, f h := by
    apply sum_bij (fun (h : ℤ) _ => -h)
    · intro h hh
      obtain ⟨hS, hNP⟩ := mem_filter.mp hh
      have hNZ := mediumEvenPrimeShifts_ne_zero hS
      exact mem_filter.mpr ⟨(mediumEvenPrimeShifts_mem_neg n h).mpr hS, by omega⟩
    · intro h _ k _ he
      omega
    · intro h hh
      obtain ⟨hS, hPos⟩ := mem_filter.mp hh
      exact ⟨-h, mem_filter.mpr ⟨(mediumEvenPrimeShifts_mem_neg n h).mpr hS, by omega⟩, neg_neg h⟩
    · intro h hh
      exact (hf h (mem_filter.mp hh).1).symm
  have hNat : (∑ h ∈ positiveMediumEvenPrimeNatShifts n, f (h : ℤ)) = ∑ h ∈ P, f h := by
    apply sum_bij (fun (h : ℕ) _ => (h : ℤ))
    · intro h hh
      exact (mem_positiveMediumEvenPrimeNatShifts_iff n h).mp hh
    · intro h _ k _ he
      exact_mod_cast he
    · intro h hh
      have he : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (mem_filter.mp hh).2.le
      refine ⟨h.toNat, (mem_positiveMediumEvenPrimeNatShifts_iff n _).mpr ?_, he⟩
      rwa [he]
    · intros
      rfl
  change (∑ h ∈ S, f h) = _
  rw [← sum_filter_add_sum_filter_not S (fun h => 0 < h) f, hNeg, hNat, two_mul]
  rfl

/-- The rectangular error uses the same two-sided Fejér weight, so restricting
to positive even shifts introduces exactly a factor of two. -/
theorem rectangularWeightedPrimePairError_eq_two_mul_positive (n : ℕ) (J : Finset ℕ) :
    rectangularWeightedPrimePairError n J =
      2 * positiveWeightedPrimePairError n J (rectangularPrimePairRealDeviation n) := by
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  let ρ (h : ℤ) := 1 - plateauLagWeight (packetBandRadius n / 2) h
  let f (h : ℤ) := ρ h * (intervalWeightFourierMoment w h * rectangularPrimePairDeviation n h).re
  have hEven (h : ℤ) (hh : h ∈ mediumEvenPrimeShifts n) : f (-h) = f h := by
    have hNZ := mediumEvenPrimeShifts_ne_zero hh
    have hρ : ρ (-h) = ρ h := by
      simp only [ρ, plateauLagWeight, triangularLagWeight, Int.cast_neg, abs_neg]
    have hD : rectangularPrimePairDeviation n (-h) = rectangularPrimePairDeviation n h := by
      simp only [rectangularPrimePairDeviation, Int.natAbs_neg, infiniteMangoldtCorrelation_neg hNZ]
    have hC : conj (rectangularPrimePairDeviation n h) = rectangularPrimePairDeviation n h := by
      simp only [rectangularPrimePairDeviation, map_sub, map_mul, map_natCast, Complex.conj_ofReal,
        conj_infiniteMangoldtCorrelation hNZ]
    dsimp only [f]
    rw [hρ, hD, intervalWeightFourierMoment_neg_eq_conj]
    calc
      _ = ρ h * (conj (intervalWeightFourierMoment w h) * conj (rectangularPrimePairDeviation n h)).re :=
        by rw [hC]
      _ = _ := by rw [← map_mul, Complex.conj_re]
  change (∑ h ∈ mediumEvenPrimeShifts n, f h) = _
  rw [sum_mediumEvenPrimeShifts_eq_positiveNat n f hEven]
  congr 1
  unfold positiveWeightedPrimePairError
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro h hh
  have hPos : 0 < h := by
    have hi := (mem_Ioc.mp (mem_filter.mp hh).1).1
    omega
  change ρ (h : ℤ) * (intervalWeightFourierMoment w (h : ℤ) * rectangularPrimePairDeviation n (h : ℤ)).re =
    (intervalWeightFourierMoment w (h : ℤ) *
      ((ρ (h : ℤ) * rectangularPrimePairRealDeviation n h : ℝ) : ℂ)).re
  rw [rectangularPrimePairDeviation_natCast_eq_real n h hPos]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

theorem abs_rectangularWeightedPrimePairError_le_of_tapered_grid_prefix (n : ℕ) (J : Finset ℕ)
    (K : ℕ → ℝ) :
    let M := packetFejerMesh n
    let B := 64 * (M - 1)
    (∀ j ∈ J, ∀ m ≤ B,
      ‖∑ h ∈ positiveMediumEvenPrimePrefix n m, integerFourierPhase (h : ℤ) ((j : ℝ) / M) *
        (((1 - plateauLagWeight (packetBandRadius n / 2) (h : ℤ)) *
          rectangularPrimePairRealDeviation n h : ℝ) : ℂ)‖ ≤ K j) →
    |rectangularWeightedPrimePairError n J| ≤ (6 / (M : ℝ)) * ∑ j ∈ J, K j := by
  intro M B hPrefix
  rw [rectangularWeightedPrimePairError_eq_two_mul_positive, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ((3 / (M : ℝ)) * ∑ j ∈ J, K j) :=
      mul_le_mul_of_nonneg_left
        (abs_positiveWeightedPrimePairError_le_of_tapered_grid_prefix n J (rectangularPrimePairRealDeviation n) K hPrefix)
        (by norm_num)
    _ = _ := by ring

private noncomputable def monotonePositiveLagTaper (n h : ℕ) : ℝ :=
  max 0 (1 - 2 * triangularLagWeight (2 * (packetBandRadius n / 2)) (h : ℤ))

private theorem monotonePositiveLagTaper_spec (n : ℕ) :
    Monotone (monotonePositiveLagTaper n) ∧
    (∀ h, 0 ≤ monotonePositiveLagTaper n h ∧ monotonePositiveLagTaper n h ≤ 1) ∧
    (∀ h, packetBandRadius n / 2 < h → monotonePositiveLagTaper n h = positiveLagTaper n h) := by
  let r := packetBandRadius n / 2
  have hTriangle (a : ℕ) : triangularLagWeight (2 * r) (a : ℤ) =
      max 0 (((2 * r : ℕ) : ℝ) - (a : ℝ)) / ((2 * r : ℕ) : ℝ) := by
    simp only [triangularLagWeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have ht : triangularLagWeight (2 * r) (b : ℤ) ≤ triangularLagWeight (2 * r) (a : ℤ) := by
      rw [hTriangle, hTriangle]
      exact div_le_div_of_nonneg_right
        (max_le_max_left _ (sub_le_sub_left (Nat.cast_le.mpr hab) _)) (Nat.cast_nonneg _)
    exact max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_left ht (by norm_num)) _)
  · intro a
    have ht : 0 ≤ triangularLagWeight (2 * r) (a : ℤ) := by rw [hTriangle]; positivity
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith only [ht])⟩
  · intro h hLo
    have ht : triangularLagWeight r (h : ℤ) = 0 := by
      have hLoR : (r : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hLo.le
      simp only [triangularLagWeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]
      rw [max_eq_left (sub_nonpos.mpr hLoR), zero_div]
    have hρ : 0 ≤ 1 - plateauLagWeight r (h : ℤ) := by
      by_cases hr : 0 < r
      · exact sub_nonneg.mpr (plateauWeight_between_zero_one hr _).2
      · have hz : r = 0 := by omega
        simp [hz, plateauLagWeight, triangularLagWeight]
    change max 0 (1 - 2 * triangularLagWeight (2 * r) (h : ℤ)) = 1 - plateauLagWeight r (h : ℤ)
    simp only [plateauLagWeight, ht, sub_zero] at hρ ⊢
    exact max_eq_right hρ

private theorem norm_monotone_mul_pair_le_of_prefix (f : ℕ → ℂ) (g : ℕ → ℝ)
    (hg : Monotone g) (h01 : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (N : ℕ) {K : ℝ}
    (hPrefix : ∀ m ≤ N, ‖∑ k ∈ range (m + 1), f k‖ ≤ K) :
    ‖∑ k ∈ range (N + 1), f k * (g k : ℂ)‖ ≤ 2 * K := by
  let A (m : ℕ) := ∑ k ∈ range (m + 1), f k
  let D (k : ℕ) := g (k + 1) - g k
  have hK : 0 ≤ K := (norm_nonneg _).trans (hPrefix N le_rfl)
  have hD (k : ℕ) : 0 ≤ D k := sub_nonneg.mpr (hg (Nat.le_succ k))
  have hTV : (∑ k ∈ range N, D k) ≤ 1 := by
    dsimp only [D]
    rw [sum_range_sub]
    exact (sub_le_self _ (h01 0).1).trans (h01 N).2
  have hAbel : (∑ k ∈ range (N + 1), f k * (g k : ℂ)) =
      A N * (g N : ℂ) - ∑ k ∈ range N, A k * (D k : ℂ) := by
    simpa only [A, D, Complex.ofReal_sub, smul_eq_mul, Nat.add_sub_cancel] using
      sum_range_by_parts' f (fun k => (g k : ℂ)) (N + 1)
  rw [hAbel]
  calc
    _ ≤ ‖A N * (g N : ℂ)‖ + ‖∑ k ∈ range N, A k * (D k : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖A N * (g N : ℂ)‖ + ∑ k ∈ range N, ‖A k * (D k : ℂ)‖ := add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ K + ∑ k ∈ range N, K * D k := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h01 N).1, ← mul_one K]
        exact mul_le_mul (hPrefix N le_rfl) (h01 N).2 (h01 N).1 hK
      · apply sum_le_sum
        intro k hk
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD k)]
        exact mul_le_mul_of_nonneg_right (hPrefix k (mem_range.mp hk).le) (hD k)
    _ ≤ K + K * 1 := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTV hK)
    _ = _ := by ring

/-- Untapered twisted prefixes suffice, with the taper paid by a second Abel summation. -/
theorem abs_positiveWeightedPrimePairError_le_of_grid_prefix (n : ℕ) (J : Finset ℕ) (d : ℕ → ℝ)
    (K : ℕ → ℝ) :
    let M := packetFejerMesh n
    let B := 64 * (M - 1)
    (∀ j ∈ J, ∀ m ≤ B,
      ‖∑ h ∈ positiveMediumEvenPrimePrefix n m, integerFourierPhase (h : ℤ) ((j : ℝ) / M) * (d h : ℂ)‖ ≤ K j) →
    |positiveWeightedPrimePairError n J d| ≤ (6 / (M : ℝ)) * ∑ j ∈ J, K j := by
  intro M B hPrefix
  obtain ⟨hMono, h01, hTaper⟩ := monotonePositiveLagTaper_spec n
  have hTapered : ∀ j ∈ J, ∀ m ≤ B,
      ‖∑ h ∈ positiveMediumEvenPrimePrefix n m, integerFourierPhase (h : ℤ) ((j : ℝ) / M) *
        ((positiveLagTaper n h * d h : ℝ) : ℂ)‖ ≤ 2 * K j := by
    intro j hj m hm
    let F (h : ℕ) : ℂ := if packetBandRadius n / 2 < h ∧ Even h then
      integerFourierPhase (h : ℤ) ((j : ℝ) / M) * (d h : ℂ) else 0
    have hRaw (k : ℕ) (hk : k ≤ m) : ‖∑ h ∈ range (k + 1), F h‖ ≤ K j := by
      rw [show (∑ h ∈ range (k + 1), F h) = _ from sum_range_mask_eq_positiveMediumEvenPrimePrefix n k _]
      exact hPrefix j hj k (hk.trans hm)
    have hAbel := norm_monotone_mul_pair_le_of_prefix F (monotonePositiveLagTaper n) hMono h01 m hRaw
    simp only [F, ite_mul, zero_mul, sum_range_mask_eq_positiveMediumEvenPrimePrefix] at hAbel
    refine (le_of_eq ?_).trans hAbel
    congr 1
    apply sum_congr rfl
    intro h hh
    have hPos := (mem_Ioc.mp (mem_filter.mp hh).1).1
    rw [hTaper h hPos, Complex.ofReal_mul]
    ring
  calc
    _ ≤ (3 / (M : ℝ)) * ∑ j ∈ J, 2 * K j :=
      abs_positiveWeightedPrimePairError_le_of_tapered_grid_prefix n J d (fun j => 2 * K j) hTapered
    _ = _ := by rw [← mul_sum]; ring

/-- The actual rectangular prime-pair error is bounded by untapered
positive even prefixes twisted at the selected grid centers. -/
theorem abs_rectangularWeightedPrimePairError_le_of_grid_prefix (n : ℕ) (J : Finset ℕ) (K : ℕ → ℝ) :
    let M := packetFejerMesh n
    let B := 64 * (M - 1)
    (∀ j ∈ J, ∀ m ≤ B,
      ‖∑ h ∈ positiveMediumEvenPrimePrefix n m, integerFourierPhase (h : ℤ) ((j : ℝ) / M) *
        (rectangularPrimePairRealDeviation n h : ℂ)‖ ≤ K j) →
    |rectangularWeightedPrimePairError n J| ≤ (12 / (M : ℝ)) * ∑ j ∈ J, K j := by
  intro M B hPrefix
  rw [rectangularWeightedPrimePairError_eq_two_mul_positive, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ((6 / (M : ℝ)) * ∑ j ∈ J, K j) :=
      mul_le_mul_of_nonneg_left
        (abs_positiveWeightedPrimePairError_le_of_grid_prefix n J (rectangularPrimePairRealDeviation n) K hPrefix)
        (by norm_num)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.abs_positiveWeightedPrimePairError_le_of_tapered_grid_prefix
#print axioms Goldbach.PrivateResearch.rectangularWeightedPrimePairError_eq_two_mul_positive
#print axioms Goldbach.PrivateResearch.abs_rectangularWeightedPrimePairError_le_of_tapered_grid_prefix
#print axioms Goldbach.PrivateResearch.abs_positiveWeightedPrimePairError_le_of_grid_prefix
#print axioms Goldbach.PrivateResearch.abs_rectangularWeightedPrimePairError_le_of_grid_prefix
