import FejerRationalModelCancellation
import FejerCellLower
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Module

open Finset MeasureTheory OAI.Problem337

namespace Goldbach.PrivateResearch

private theorem integerPhase_time_add (h : ℤ) (t u : ℝ) :
    integerFourierPhase h (t + u) = integerFourierPhase h t * integerFourierPhase h u := by
  simp only [integerFourierPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integerPhase_mode_add (h k : ℤ) (t : ℝ) :
    integerFourierPhase h t * integerFourierPhase k t = integerFourierPhase (h + k) t := by
  simp only [integerFourierPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integerPhase_periodic (h : ℤ) : Function.Periodic (integerFourierPhase h) 1 := by
  intro t
  rw [integerPhase_time_add]
  have hOne : integerFourierPhase h 1 = 1 := by
    rw [integerFourierPhase, mul_one]
    have he : (((2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) =
        (h : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
  rw [hOne, mul_one]

/-- A positive test phase picks up a positive phase of the center. -/
theorem intervalWeightFourierMoment_translate_of_periodic (f : ℝ → ℝ)
    (hPer : Function.Periodic f 1) (u : ℝ) (h : ℤ) :
    intervalWeightFourierMoment (fun t => f (t - u)) h =
      intervalWeightFourierMoment f h * integerFourierPhase h u := by
  let F (t : ℝ) : ℂ := (f t : ℂ) * integerFourierPhase h t
  have hF : Function.Periodic F 1 := by
    intro t
    dsimp only [F]
    rw [hPer t, integerPhase_periodic h t]
  have hEq :
      (∫ t in (0 : ℝ)..1, (f (t - u) : ℂ) * integerFourierPhase h t) =
        ∫ t in -u..-u + 1, (f t : ℂ) * integerFourierPhase h (t + u) := by
    have hh := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
      (f := fun t => (f t : ℂ) * integerFourierPhase h (t + u)) (-u)
    simpa only [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero,
      add_comm (1 : ℝ)] using hh
  unfold intervalWeightFourierMoment
  rw [hEq]
  simp_rw [integerPhase_time_add, ← mul_assoc]
  rw [intervalIntegral.integral_mul_const]
  change (∫ t in -u..-u + 1, F t) * _ = (∫ t in (0 : ℝ)..1, F t) * _
  rw [hF.intervalIntegral_add_eq (-u) 0, zero_add]

private theorem continuous_centeredFejerPower (M r : ℕ) :
    Continuous (fun t : ℝ => normalizedFejer M t ^ r) := by
  unfold normalizedFejer RealPhase.phase
  fun_prop

private theorem periodic_centeredFejerPower (M r : ℕ) :
    Function.Periodic (fun t : ℝ => normalizedFejer M t ^ r) 1 := by
  intro t
  have hh : normalizedFejer M (t + 1) = normalizedFejer M t := by
    simpa only [Int.cast_one] using normalizedFejer_add_int M t 1
  exact congrArg (fun a : ℝ => a ^ r) hh

/-- Every moment of the shifted power weight is the centered moment times
the finite positive-sign phase sum over the exact Fejér centers. -/
theorem intervalWeightFourierMoment_shiftedFejerPower_factor (M r : ℕ) (J : Finset ℕ) (h : ℤ) :
    intervalWeightFourierMoment (shiftedFejerPowerSum M J r) h =
      intervalWeightFourierMoment (fun t => normalizedFejer M t ^ r) h *
        ∑ j ∈ J, integerFourierPhase h ((j : ℝ) / (M : ℝ)) := by
  unfold intervalWeightFourierMoment
  simp only [shiftedFejerPowerSum, Complex.ofReal_sum, sum_mul, mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    exact intervalWeightFourierMoment_translate_of_periodic _
      (periodic_centeredFejerPower M r) ((j : ℝ) / (M : ℝ)) h
  · intro j _
    apply Continuous.intervalIntegrable
    have hc : Continuous (fun t : ℝ => normalizedFejer M (t - (j : ℝ) / M) ^ r) :=
      (continuous_centeredFejerPower M r).comp (continuous_id.sub continuous_const)
    have hp : Continuous (integerFourierPhase h) := by unfold integerFourierPhase; fun_prop
    exact (Complex.continuous_ofReal.comp hc).mul hp

/-- The count of pairs at one difference is the unnormalized triangle. -/
theorem fejerPairCount_eq_toNat (M : ℕ) (h : ℤ) :
    fejerPairCount M h = ((M : ℤ) - |h|).toNat := by
  let S := Icc (max 0 (-h)) (min ((M : ℤ) - 1) ((M : ℤ) - 1 - h))
  let f (b : ℤ) : ℕ × ℕ := ((b + h).toNat, b.toNat)
  have hS (b : ℤ) (hb : b ∈ S) :
      0 ≤ b ∧ 0 ≤ b + h ∧ b < (M : ℤ) ∧ b + h < (M : ℤ) := by
    simp only [S, mem_Icc, max_le_iff, le_min_iff] at hb
    omega
  have hEq : (range M ×ˢ range M).filter (fun z : ℕ × ℕ => (z.1 : ℤ) - (z.2 : ℤ) = h) =
      S.image f := by
    ext p
    obtain ⟨k, l⟩ := p
    constructor
    · intro hp
      obtain ⟨hp, hDiff⟩ := mem_filter.mp hp
      obtain ⟨hk, hl⟩ := mem_product.mp hp
      have hkZ : (k : ℤ) < (M : ℤ) := by exact_mod_cast mem_range.mp hk
      have hlZ : (l : ℤ) < (M : ℤ) := by exact_mod_cast mem_range.mp hl
      change (k : ℤ) - (l : ℤ) = h at hDiff
      refine mem_image.mpr ⟨(l : ℤ), ?_, ?_⟩
      · simp only [S, mem_Icc, max_le_iff, le_min_iff]
        omega
      · have he : (l : ℤ) + h = (k : ℤ) := by omega
        simp only [f, he, Int.toNat_natCast]
    · intro hp
      obtain ⟨b, hb, he⟩ := mem_image.mp hp
      obtain ⟨hb₀, hbH₀, hbM, hbHM⟩ := hS b hb
      have hk : (b + h).toNat = k := congrArg Prod.fst he
      have hl : b.toNat = l := congrArg Prod.snd he
      have hkZ : (k : ℤ) = b + h := by rw [← hk, Int.toNat_of_nonneg hbH₀]
      have hlZ : (l : ℤ) = b := by rw [← hl, Int.toNat_of_nonneg hb₀]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_range.mpr (by omega)⟩, by simp only [hkZ, hlZ, add_sub_cancel_left]⟩
  have hInj : Set.InjOn f (↑S : Set ℤ) := by
    intro b hb c hc hbc
    have hEqN := congrArg (fun p : ℕ × ℕ => (p.2 : ℤ)) hbc
    simpa only [f, Int.toNat_of_nonneg (hS b hb).1, Int.toNat_of_nonneg (hS c hc).1] using hEqN
  rw [fejerPairCount, hEq, card_image_of_injOn hInj]
  dsimp only [S]
  rw [Int.card_Icc]
  congr 1
  by_cases hh : 0 ≤ h
  · have h₁ : -h ≤ 0 := by omega
    have h₂ : (M : ℤ) - 1 - h ≤ (M : ℤ) - 1 := by omega
    rw [max_eq_left h₁, min_eq_right h₂, abs_of_nonneg hh]
    ring
  · have h₁ : 0 ≤ -h := by omega
    have h₂ : (M : ℤ) - 1 ≤ (M : ℤ) - 1 - h := by omega
    rw [max_eq_right h₁, min_eq_left h₂, abs_of_nonpos (by omega : h ≤ 0)]
    ring

noncomputable def centeredFejerBaseCoeff (M : ℕ) (h : ℤ) : ℝ :=
  (fejerPairCount M h : ℝ) / (M : ℝ) ^ 2

theorem centeredFejerBaseCoeff_eq_triangle (M : ℕ) (h : ℤ) :
    centeredFejerBaseCoeff M h = max 0 ((M : ℝ) - |(h : ℝ)|) / (M : ℝ) ^ 2 := by
  unfold centeredFejerBaseCoeff
  rw [fejerPairCount_eq_toNat, ← Int.cast_natCast, Int.toNat_eq_max]
  push_cast
  rw [max_comm]

private theorem centeredFejerBaseCoeff_nonneg (M : ℕ) (h : ℤ) :
    0 ≤ centeredFejerBaseCoeff M h := by unfold centeredFejerBaseCoeff; positivity

private theorem centeredFejerBaseCoeff_sum {M : ℕ} (hM : 0 < M) :
    (∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k) = 1 := by
  have hz := normalizedFejer_coe_eq_fourier_sum M 0
  have hOne : normalizedFejer M 0 = 1 := by
    simpa only [Int.cast_zero] using normalizedFejer_intCast hM 0
  have hPhase (k : ℤ) : integerFourierPhase k 0 = 1 := by simp [integerFourierPhase]
  simp only [hOne, Complex.ofReal_one, hPhase, mul_one] at hz
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, centeredFejerBaseCoeff, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_one] using hz.symm

/-- Centered coefficients at positive test sign, expressed as successive
convolutions against the even base triangle. -/
noncomputable def centeredFejerPowerCoeff (M : ℕ) : ℕ → ℤ → ℝ
  | 0, h => if h = 0 then 1 else 0
  | r + 1, h => ∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k * centeredFejerPowerCoeff M r (h + k)

theorem centeredFejerPowerCoeff_eq_moment (M r : ℕ) (h : ℤ) :
    (centeredFejerPowerCoeff M r h : ℂ) =
      intervalWeightFourierMoment (fun t => normalizedFejer M t ^ r) h := by
  induction r generalizing h with
  | zero =>
    simp only [centeredFejerPowerCoeff, one_mul, intervalWeightFourierMoment, pow_zero,
      Complex.ofReal_one, intervalIntegral_integerFourierPhase, apply_ite Complex.ofReal, Complex.ofReal_zero]
  | succ r ih =>
    let A (t : ℝ) : ℂ := (normalizedFejer M t ^ r : ℝ)
    let b (k : ℤ) : ℂ := centeredFejerBaseCoeff M k
    have hPoint (t : ℝ) :
        (normalizedFejer M t ^ (r + 1) : ℝ) * integerFourierPhase h t =
        ∑ k ∈ fejerModes M, b k * (A t * integerFourierPhase (h + k) t) := by
      calc
        _ = A t * integerFourierPhase h t * (normalizedFejer M t : ℂ) := by
          rw [pow_succ, Complex.ofReal_mul]
          dsimp only [A]
          ring
        _ = A t * integerFourierPhase h t *
            ∑ k ∈ fejerModes M, b k * integerFourierPhase k t := by
          apply congrArg (fun z : ℂ => A t * integerFourierPhase h t * z)
          simpa only [b, centeredFejerBaseCoeff, Complex.ofReal_div, Complex.ofReal_natCast,
            Complex.ofReal_pow] using normalizedFejer_coe_eq_fourier_sum M t
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro k _
          rw [← integerPhase_mode_add]
          ring
    have hCont (k : ℤ) : Continuous (fun t => b k * (A t * integerFourierPhase (h + k) t)) := by
      have hA := Complex.continuous_ofReal.comp (continuous_centeredFejerPower M r)
      have hPhase : Continuous (integerFourierPhase (h + k)) := by unfold integerFourierPhase; fun_prop
      exact continuous_const.mul (hA.mul hPhase)
    unfold intervalWeightFourierMoment
    simp_rw [hPoint]
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hCont k).intervalIntegrable ..)]
    simp_rw [intervalIntegral.integral_const_mul]
    simp only [centeredFejerPowerCoeff, Complex.ofReal_sum, Complex.ofReal_mul, ih]
    rfl

theorem centeredFejerPowerCoeff_nonneg (M r : ℕ) (h : ℤ) :
    0 ≤ centeredFejerPowerCoeff M r h := by
  induction r generalizing h with
  | zero => unfold centeredFejerPowerCoeff; split <;> norm_num
  | succ r ih =>
    unfold centeredFejerPowerCoeff
    exact sum_nonneg (fun k _ => mul_nonneg (centeredFejerBaseCoeff_nonneg M k) (ih _))

theorem centeredFejerPowerCoeff_zero_outside (M r : ℕ) (h : ℤ) (hLarge : (r : ℤ) * ((M : ℤ) - 1) < |h|) :
    centeredFejerPowerCoeff M r h = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, centeredFejerPowerCoeff_eq_moment, intervalWeightFourierMoment]
  have hBand := (normalizedFejer_translate_hasFourierBand M 0).pow r
  simp only [sub_zero] at hBand
  simp only [Complex.ofReal_pow]
  exact hBand.integral_mul_phase_eq_zero hLarge

theorem centeredFejerPowerCoeff_sum {M : ℕ} (hM : 0 < M) (r : ℕ) :
    let B := (r : ℤ) * ((M : ℤ) - 1)
    (∑ h ∈ Icc (-B) B, centeredFejerPowerCoeff M r h) = 1 := by
  let B := (r : ℤ) * ((M : ℤ) - 1)
  have hBand : HasIntegerFourierBand (fun t => ((normalizedFejer M t ^ r : ℝ) : ℂ)) B := by
    have he : (fun t => ((normalizedFejer M t ^ r : ℝ) : ℂ)) =
        ((fun t : ℝ => (normalizedFejer M (t - 0) : ℂ)) ^ r) := by
      funext t
      rw [Pi.pow_apply, sub_zero, Complex.ofReal_pow]
    rw [he]
    exact (normalizedFejer_translate_hasFourierBand M 0).pow r
  have ht := intervalWeightFourierMoment_inversion hBand 0
  have hPhase (k : ℤ) : integerFourierPhase k 0 = 1 := by simp [integerFourierPhase]
  have hOne : normalizedFejer M 0 = 1 := by
    simpa only [Int.cast_zero] using normalizedFejer_intCast hM 0
  simp only [hPhase, mul_one, ← centeredFejerPowerCoeff_eq_moment, hOne, one_pow, Complex.ofReal_one] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  exact ht

theorem intervalWeightFourierMoment_shiftedFejerPower_eq_coeff (M r : ℕ) (J : Finset ℕ) (h : ℤ) :
    intervalWeightFourierMoment (shiftedFejerPowerSum M J r) h =
      (centeredFejerPowerCoeff M r h : ℂ) *
        ∑ j ∈ J, integerFourierPhase h ((j : ℝ) / (M : ℝ)) := by
  rw [intervalWeightFourierMoment_shiftedFejerPower_factor, centeredFejerPowerCoeff_eq_moment]

theorem centeredFejerPowerCoeff_one (M : ℕ) (h : ℤ) :
    centeredFejerPowerCoeff M 1 h = centeredFejerBaseCoeff M h := by
  have he (k : ℤ) : h = -k ↔ -h = k := by omega
  simp only [centeredFejerPowerCoeff, mul_ite, mul_one, mul_zero, add_eq_zero_iff_eq_neg, he,
    sum_ite_eq]
  have hSym : centeredFejerBaseCoeff M (-h) = centeredFejerBaseCoeff M h := by
    simp only [centeredFejerBaseCoeff_eq_triangle, Int.cast_neg, abs_neg]
  by_cases hm : -h ∈ fejerModes M
  · rw [ite_eq_left hm, hSym]
  · rw [ite_eq_right hm, ← hSym, centeredFejerBaseCoeff_eq_triangle]
    have hLarge : (M : ℤ) ≤ |-h| := by
      by_contra! hSmall
      exact hm (mem_Icc.mpr (by have := abs_lt.mp hSmall; omega))
    have hLargeR : (M : ℝ) ≤ |((-h : ℤ) : ℝ)| := by exact_mod_cast hLarge
    rw [max_eq_left (sub_nonpos.mpr hLargeR), zero_div]

theorem centeredFejerPowerCoeff_le_inv {M : ℕ} (hM : 0 < M) (r : ℕ) (h : ℤ) :
    centeredFejerPowerCoeff M (r + 1) h ≤ 1 / (M : ℝ) := by
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  induction r generalizing h with
  | zero =>
    rw [Nat.zero_add, centeredFejerPowerCoeff_one, centeredFejerBaseCoeff_eq_triangle]
    have h : max 0 ((M : ℝ) - |(h : ℝ)|) ≤ (M : ℝ) :=
      max_le hMR.le (sub_le_self _ (abs_nonneg _))
    refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
    field_simp
  | succ r ih =>
    change (∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k *
      centeredFejerPowerCoeff M (r + 1) (h + k)) ≤ _
    calc
      _ ≤ ∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k * (1 / (M : ℝ)) :=
        sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih _) (centeredFejerBaseCoeff_nonneg M k))
      _ = _ := by rw [← sum_mul, centeredFejerBaseCoeff_sum hM, one_mul]

private theorem abs_centeredFejerBaseCoeff_step_le (M : ℕ) (h : ℤ) :
    |centeredFejerBaseCoeff M (h + 1) - centeredFejerBaseCoeff M h| ≤ 1 / (M : ℝ)^2 := by
  have hStep : abs (abs ((h : ℝ) + 1) - abs (h : ℝ)) ≤ 1 := by
    have hh := abs_abs_sub_abs_le_abs_sub ((h : ℝ) + 1) (h : ℝ)
    rw [add_sub_cancel_left, abs_one] at hh
    exact hh
  rw [centeredFejerBaseCoeff_eq_triangle, centeredFejerBaseCoeff_eq_triangle, ← sub_div, abs_div,
    abs_of_nonneg (sq_nonneg (M : ℝ)), Int.cast_add, Int.cast_one]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  convert hStep using 1
  rw [abs_sub_comm]
  congr 1
  ring

private theorem centeredFejerBaseCoeff_step_zero_outside {M : ℕ} {h : ℤ}
    (hOut : h ∉ Icc (-(M : ℤ)) ((M : ℤ) - 1)) :
    |centeredFejerBaseCoeff M (h + 1) - centeredFejerBaseCoeff M h| = 0 := by
  have hBounds : (M : ℤ) ≤ |h + 1| ∧ (M : ℤ) ≤ |h| := by
    simp only [mem_Icc, not_and_or, not_le] at hOut
    rcases hOut with hOut | hOut
    · rw [abs_of_nonpos (by omega : h + 1 ≤ 0), abs_of_nonpos (by omega : h ≤ 0)]
      omega
    · rw [abs_of_nonneg (by omega : 0 ≤ h + 1), abs_of_nonneg (by omega : 0 ≤ h)]
      omega
  have h₁ : (M : ℝ) ≤ |((h + 1 : ℤ) : ℝ)| := by exact_mod_cast hBounds.1
  have h₀ : (M : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast hBounds.2
  rw [centeredFejerBaseCoeff_eq_triangle, centeredFejerBaseCoeff_eq_triangle,
    max_eq_left (sub_nonpos.mpr h₁), max_eq_left (sub_nonpos.mpr h₀), sub_self, abs_zero]

private theorem card_fejerBase_diff_interval (M : ℕ) :
    (Icc (-(M : ℤ)) ((M : ℤ) - 1)).card = 2 * M := by
  rw [Int.card_Icc]
  have h : ((M : ℤ) - 1 + 1 - -(M : ℤ)) = ((2 * M : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

private theorem centeredFejerBaseCoeff_totalVariation_le {M : ℕ} (hM : 0 < M) (A : Finset ℤ) :
    (∑ h ∈ A, |centeredFejerBaseCoeff M (h + 1) - centeredFejerBaseCoeff M h|) ≤
      2 / (M : ℝ) := by
  let S := Icc (-(M : ℤ)) ((M : ℤ) - 1)
  let D (h : ℤ) := |centeredFejerBaseCoeff M (h + 1) - centeredFejerBaseCoeff M h|
  have hCard : S.card = 2 * M := card_fejerBase_diff_interval M
  calc
    _ = ∑ h ∈ A ∩ S, D h := by
      symm
      apply sum_subset inter_subset_left
      intro h hh hOut
      exact centeredFejerBaseCoeff_step_zero_outside (fun hS => hOut (mem_inter.mpr ⟨hh, hS⟩))
    _ ≤ ∑ h ∈ S, D h := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ _h ∈ S, 1 / (M : ℝ)^2 := sum_le_sum (fun h _ => abs_centeredFejerBaseCoeff_step_le M h)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hCard, Nat.cast_mul, Nat.cast_ofNat]
      have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      field_simp

/-- Convolution with the nonnegative unit-mass base triangle does not
increase the total variation of the centered coefficient sequence. -/
theorem centeredFejerPowerCoeff_totalVariation_le {M : ℕ} (hM : 0 < M) (r : ℕ) (A : Finset ℤ) :
    (∑ h ∈ A, |centeredFejerPowerCoeff M (r + 1) (h + 1) - centeredFejerPowerCoeff M (r + 1) h|) ≤
      2 / (M : ℝ) := by
  induction r generalizing A with
  | zero =>
    simpa only [Nat.zero_add, centeredFejerPowerCoeff_one] using centeredFejerBaseCoeff_totalVariation_le hM A
  | succ r ih =>
    let D (h : ℤ) := |centeredFejerPowerCoeff M (r + 1) (h + 1) - centeredFejerPowerCoeff M (r + 1) h|
    have hStep (h : ℤ) :
        |centeredFejerPowerCoeff M (r + 1 + 1) (h + 1) - centeredFejerPowerCoeff M (r + 1 + 1) h| ≤
          ∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k * D (h + k) := by
      change |(∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k *
        centeredFejerPowerCoeff M (r + 1) (h + 1 + k)) -
        (∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k * centeredFejerPowerCoeff M (r + 1) (h + k))| ≤ _
      simp only [← sum_sub_distrib, ← mul_sub, add_right_comm h 1]
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      apply sum_congr rfl
      intro k _
      rw [abs_mul, abs_of_nonneg (centeredFejerBaseCoeff_nonneg M k)]
    have hSum (k : ℤ) : (∑ h ∈ A, D (h + k)) ≤ 2 / (M : ℝ) := by
      have hEq : (∑ h ∈ A.image (fun h => h + k), D h) = ∑ h ∈ A, D (h + k) :=
        sum_image (fun a _ b _ hab => add_right_cancel hab)
      rw [← hEq]
      exact ih _
    calc
      _ ≤ ∑ h ∈ A, ∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k * D (h + k) :=
        sum_le_sum (fun h _ => hStep h)
      _ = ∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k * ∑ h ∈ A, D (h + k) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ ≤ ∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k * (2 / (M : ℝ)) :=
        sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hSum k) (centeredFejerBaseCoeff_nonneg M k))
      _ = _ := by rw [← sum_mul, centeredFejerBaseCoeff_sum hM, one_mul]

/-- A consecutive lag interval can be tested against an arbitrary sequence
using the supremum norm and variation of the centered coefficients. -/
theorem norm_centeredFejerCoeff_pair_le_of_prefix {M : ℕ} (hM : 0 < M)
    (r N : ℕ) (a : ℤ) (f : ℕ → ℂ) {K : ℝ}
    (hPrefix : ∀ m ≤ N, ‖∑ k ∈ range (m + 1), f k‖ ≤ K) :
    ‖∑ k ∈ range (N + 1), f k * (centeredFejerPowerCoeff M (r + 1) (a + (k : ℤ)) : ℂ)‖ ≤
      (3 / (M : ℝ)) * K := by
  let g (k : ℕ) : ℝ := centeredFejerPowerCoeff M (r + 1) (a + (k : ℤ))
  let A (m : ℕ) : ℂ := ∑ k ∈ range (m + 1), f k
  let V (k : ℕ) : ℂ := A k * ((g (k + 1) : ℂ) - (g k : ℂ))
  have hK : 0 ≤ K := (norm_nonneg (A N)).trans (hPrefix N le_rfl)
  have hAbel : (∑ k ∈ range (N + 1), f k * (g k : ℂ)) =
      A N * (g N : ℂ) - ∑ k ∈ range N, V k := by
    simpa only [smul_eq_mul, Nat.add_sub_cancel, A, V] using
      sum_range_by_parts' f (fun k => (g k : ℂ)) (N + 1)
  have hTV : (∑ k ∈ range N, |g (k + 1) - g k|) ≤ 2 / (M : ℝ) := by
    let shift (k : ℕ) : ℤ := a + (k : ℤ)
    have hInject : Set.InjOn shift (↑(range N) : Set ℕ) := by
      intro i hi j hj h
      dsimp only [shift] at h
      exact_mod_cast add_left_cancel h
    have h := centeredFejerPowerCoeff_totalVariation_le hM r ((range N).image shift)
    rw [sum_image hInject] at h
    have he (k : ℕ) : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by push_cast; ring
    simpa only [g, shift, he] using h
  change ‖∑ k ∈ range (N + 1), f k * (g k : ℂ)‖ ≤ _
  rw [hAbel]
  calc
    _ ≤ ‖A N * (g N : ℂ)‖ + ‖∑ k ∈ range N, V k‖ := norm_sub_le _ _
    _ ≤ ‖A N * (g N : ℂ)‖ + ∑ k ∈ range N, ‖V k‖ := add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ K * (1 / (M : ℝ)) + ∑ k ∈ range N, K * |g (k + 1) - g k| := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (centeredFejerPowerCoeff_nonneg M (r + 1) _)]
        exact mul_le_mul (hPrefix N le_rfl) (centeredFejerPowerCoeff_le_inv hM r _)
          (centeredFejerPowerCoeff_nonneg M (r + 1) _) hK
      · apply sum_le_sum
        intro k hk
        dsimp only [V]
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hPrefix k (mem_range.mp hk).le) (abs_nonneg _)
    _ ≤ K * (1 / (M : ℝ)) + K * (2 / (M : ℝ)) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTV hK)
    _ = _ := by ring

/-- The shifted Fejér moment pairs with a lag sequence through a twisted
prefix bound at each actual grid center. Cutoff and parity factors may
be included directly in the sequence `d`. -/
theorem norm_shiftedFejerPower_moment_pair_le_of_grid_prefix {M : ℕ} (hM : 0 < M)
    (r N : ℕ) (a : ℤ) (J : Finset ℕ) (d : ℤ → ℂ) (K : ℕ → ℝ)
    (hPrefix : ∀ j ∈ J, ∀ m ≤ N,
      ‖∑ k ∈ range (m + 1), integerFourierPhase (a + (k : ℤ)) ((j : ℝ) / (M : ℝ)) *
        d (a + (k : ℤ))‖ ≤ K j) :
    ‖∑ k ∈ range (N + 1),
        intervalWeightFourierMoment (shiftedFejerPowerSum M J (r + 1)) (a + (k : ℤ)) *
          d (a + (k : ℤ))‖ ≤ (3 / (M : ℝ)) * ∑ j ∈ J, K j := by
  let f (j k : ℕ) : ℂ :=
    integerFourierPhase (a + (k : ℤ)) ((j : ℝ) / (M : ℝ)) * d (a + (k : ℤ))
  let g (k : ℕ) : ℂ := (centeredFejerPowerCoeff M (r + 1) (a + (k : ℤ)) : ℂ)
  have hEq (k : ℕ) :
      intervalWeightFourierMoment (shiftedFejerPowerSum M J (r + 1)) (a + (k : ℤ)) *
        d (a + (k : ℤ)) = ∑ j ∈ J, f j k * g k := by
    rw [intervalWeightFourierMoment_shiftedFejerPower_eq_coeff, mul_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    dsimp only [f, g]
    ring
  simp_rw [hEq]
  rw [sum_comm, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro j hj
  exact norm_centeredFejerCoeff_pair_le_of_prefix hM r N a (f j) (hPrefix j hj)

private theorem abs_centeredFejerBaseCoeff_step_eq_of_mem {M : ℕ} {h : ℤ}
    (hh : h ∈ Icc (-(M : ℤ)) ((M : ℤ) - 1)) :
    |centeredFejerBaseCoeff M (h + 1) - centeredFejerBaseCoeff M h| = 1 / (M : ℝ)^2 := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hh
  have hAbs₀ : |(h : ℝ)| ≤ (M : ℝ) := by
    exact_mod_cast (abs_le.mpr (by omega : -(M : ℤ) ≤ h ∧ h ≤ (M : ℤ)))
  have hAbs₁ : |((h + 1 : ℤ) : ℝ)| ≤ (M : ℝ) := by
    exact_mod_cast (abs_le.mpr (by omega : -(M : ℤ) ≤ h + 1 ∧ h + 1 ≤ (M : ℤ)))
  rw [centeredFejerBaseCoeff_eq_triangle, centeredFejerBaseCoeff_eq_triangle,
    max_eq_right (sub_nonneg.mpr hAbs₁), max_eq_right (sub_nonneg.mpr hAbs₀),
    ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (M : ℝ)), Int.cast_add, Int.cast_one]
  by_cases hPos : 0 ≤ h
  · have hR : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hPos
    rw [abs_of_nonneg (show 0 ≤ (h : ℝ) + 1 by linarith), abs_of_nonneg hR]
    rw [show (M : ℝ) - ((h : ℝ) + 1) - ((M : ℝ) - (h : ℝ)) = -1 by ring, abs_neg, abs_one]
  · have hR : (h : ℝ) ≤ 0 := by exact_mod_cast (show h ≤ 0 by omega)
    have hR₁ : (h : ℝ) + 1 ≤ 0 := by exact_mod_cast (show h + 1 ≤ 0 by omega)
    rw [abs_of_nonpos hR₁, abs_of_nonpos hR]
    rw [show (M : ℝ) - (-((h : ℝ) + 1)) - ((M : ℝ) - (-(h : ℝ))) = 1 by ring, abs_one]

/-- The difference sequence of the base triangle has exactly `2 / M`
total variation. Its terms vanish outside this integration interval. -/
theorem centeredFejerBaseCoeff_totalVariation_eq {M : ℕ} (hM : 0 < M) :
    (∑ h ∈ Icc (-(M : ℤ)) ((M : ℤ) - 1),
      |centeredFejerBaseCoeff M (h + 1) - centeredFejerBaseCoeff M h|) = 2 / (M : ℝ) := by
  calc
    _ = ∑ _h ∈ Icc (-(M : ℤ)) ((M : ℤ) - 1), 1 / (M : ℝ)^2 :=
      sum_congr rfl (fun _ hh => abs_centeredFejerBaseCoeff_step_eq_of_mem hh)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_fejerBase_diff_interval, Nat.cast_mul, Nat.cast_ofNat]
      have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      field_simp

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.intervalWeightFourierMoment_translate_of_periodic
#print axioms Goldbach.PrivateResearch.intervalWeightFourierMoment_shiftedFejerPower_factor
#print axioms Goldbach.PrivateResearch.fejerPairCount_eq_toNat
#print axioms Goldbach.PrivateResearch.centeredFejerPowerCoeff_sum
#print axioms Goldbach.PrivateResearch.intervalWeightFourierMoment_shiftedFejerPower_eq_coeff
#print axioms Goldbach.PrivateResearch.centeredFejerPowerCoeff_le_inv
#print axioms Goldbach.PrivateResearch.centeredFejerPowerCoeff_totalVariation_le
#print axioms Goldbach.PrivateResearch.norm_shiftedFejerPower_moment_pair_le_of_grid_prefix
#print axioms Goldbach.PrivateResearch.centeredFejerBaseCoeff_totalVariation_eq
