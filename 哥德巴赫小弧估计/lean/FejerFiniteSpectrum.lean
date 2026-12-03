module

public import MinorArcNotchMask
public import MaskedFourierEnergy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Finset MeasureTheory OAI.Problem337
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- Sum of normalized Fejér translates at the chosen grid centers. -/
noncomputable def shiftedFejerSum (M : ℕ) (J : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ J, normalizedFejer M (t - (j : ℝ) / (M : ℝ))

def fejerModes (M : ℕ) : Finset ℤ :=
  Icc (1 - (M : ℤ)) ((M : ℤ) - 1)

def fejerPairCount (M : ℕ) (h : ℤ) : ℕ :=
  ((range M ×ˢ range M).filter (fun z => (z.1 : ℤ) - (z.2 : ℤ) = h)).card

noncomputable def shiftedFejerCoeff (M : ℕ) (J : Finset ℕ) (h : ℤ) : ℂ :=
  (fejerPairCount M h : ℂ) / (M : ℂ)^2 *
    ∑ j ∈ J, integerFourierPhase (-h) ((j : ℝ) / (M : ℝ))

private theorem fejer_phase_mul_conj (k l : ℤ) (t : ℝ) :
    integerFourierPhase k t * conj (integerFourierPhase l t) =
      integerFourierPhase (k-l) t := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fejer_phase_add (k l : ℤ) (t : ℝ) :
    integerFourierPhase k t * integerFourierPhase l t = integerFourierPhase (k+l) t := by
  rw [integerFourierPhase, integerFourierPhase, integerFourierPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fejer_phase_sub_time (k : ℤ) (t u : ℝ) :
    integerFourierPhase k (t-u) =
      integerFourierPhase (-k) u * integerFourierPhase k t := by
  rw [integerFourierPhase, integerFourierPhase, integerFourierPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The original phase normalization gives a double sum of differences. -/
theorem normalizedFejer_coe_eq_pairSum (M : ℕ) (t : ℝ) :
    (normalizedFejer M t : ℂ) =
      (∑ k ∈ range M, ∑ l ∈ range M, integerFourierPhase ((k : ℤ)-(l : ℤ)) t) /
        (M : ℂ)^2 := by
  simp only [normalizedFejer, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast,
    div_pow]
  congr 1
  have hPhase (k : ℕ) : RealPhase.phase ((k : ℝ)*t) = integerFourierPhase (k : ℤ) t := by
    rw [RealPhase.phase, integerFourierPhase, Int.cast_natCast, mul_comm Complex.I]
  simp only [hPhase]
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_congr rfl (fun l _ => fejer_phase_mul_conj k l t)

theorem normalizedFejer_coe_eq_fourier_sum (M : ℕ) (t : ℝ) :
    (normalizedFejer M t : ℂ) =
      ∑ h ∈ fejerModes M, ((fejerPairCount M h : ℂ) / (M : ℂ)^2) * integerFourierPhase h t := by
  let d (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) - (z.2 : ℤ)
  have hMap : ∀ z ∈ range M ×ˢ range M, d z ∈ fejerModes M := by
    rintro ⟨k,l⟩ hz
    obtain ⟨hk,hl⟩ := Finset.mem_product.mp hz
    have hk' := Finset.mem_range.mp hk
    have hl' := Finset.mem_range.mp hl
    simp only [d, fejerModes, Finset.mem_Icc]
    omega
  have hGroup :
      (∑ z ∈ range M ×ˢ range M, integerFourierPhase (d z) t) =
        ∑ h ∈ fejerModes M, (fejerPairCount M h : ℂ) * integerFourierPhase h t := by
    calc
      _ = ∑ h ∈ fejerModes M,
          ∑ z ∈ (range M ×ˢ range M).filter (fun z => d z = h), integerFourierPhase h t :=
        (Finset.sum_fiberwise_of_maps_to' hMap (fun h => integerFourierPhase h t)).symm
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, fejerPairCount, d]
  rw [normalizedFejer_coe_eq_pairSum]
  change (∑ k ∈ range M, ∑ l ∈ range M, integerFourierPhase (d (k,l)) t) / _ = _
  have hProd :
      (∑ z ∈ range M ×ˢ range M, integerFourierPhase (d z) t) =
        ∑ k ∈ range M, ∑ l ∈ range M, integerFourierPhase (d (k,l)) t := by
    rw [Finset.sum_product]
  rw [← hProd, hGroup, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  rw [div_mul_eq_mul_div]

/-- Exact Fourier expansion on the signed interval of radius `M-1`. -/
theorem shiftedFejerSum_coe_eq_fourier_sum (M : ℕ) (J : Finset ℕ) (t : ℝ) :
    (shiftedFejerSum M J t : ℂ) =
      ∑ h ∈ fejerModes M, shiftedFejerCoeff M J h * integerFourierPhase h t := by
  simp only [shiftedFejerSum, Complex.ofReal_sum, normalizedFejer_coe_eq_fourier_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp only [fejer_phase_sub_time, ← mul_assoc, shiftedFejerCoeff]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem intervalIntegral_integerFourierPhase (h : ℤ) :
    (∫ t in (0 : ℝ)..1, integerFourierPhase h t) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · simp [hh, integerFourierPhase]
  let c : ℂ := (h : ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    have hCast : (h : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hh
    exact mul_ne_zero hCast (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hPhase : (fun t => integerFourierPhase h t) = fun t : ℝ => Complex.exp (c * t) := by
    funext t
    unfold integerFourierPhase c
    congr 1
    push_cast
    ring
  rw [hPhase, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, c,
    Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, ite_eq_right hh]

/-- With a positive sign in the testing phase, the integral extracts mode
`-h`. -/
theorem integral_finite_fourier_sum_mul_phase (S : Finset ℤ) (c : ℤ → ℂ) (h : ℤ) :
    (∫ t in (0 : ℝ)..1, (∑ k ∈ S, c k * integerFourierPhase k t) * integerFourierPhase h t) =
      if -h ∈ S then c (-h) else 0 := by
  simp_rw [Finset.sum_mul, mul_assoc, fejer_phase_add]
  have hCont (k : ℤ) : Continuous
      (fun t => c k * integerFourierPhase (k+h) t) := by
    unfold integerFourierPhase
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hCont k).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_integerFourierPhase, mul_ite,
    mul_one, mul_zero, add_eq_zero_iff_eq_neg]
  simp

theorem integral_shiftedFejerSum_mul_phase (M : ℕ) (J : Finset ℕ) (h : ℤ) :
    (∫ t in (0 : ℝ)..1, (shiftedFejerSum M J t : ℂ) * integerFourierPhase h t) =
      if -h ∈ fejerModes M then shiftedFejerCoeff M J (-h) else 0 := by
  simp_rw [shiftedFejerSum_coe_eq_fourier_sum]
  exact integral_finite_fourier_sum_mul_phase _ _ _

theorem integral_shiftedFejerSum_mul_phase_eq_zero (M : ℕ) (J : Finset ℕ) (h : ℤ)
    (hLarge : (M : ℤ) ≤ |h|) :
    (∫ t in (0 : ℝ)..1, (shiftedFejerSum M J t : ℂ) * integerFourierPhase h t) = 0 := by
  rw [integral_shiftedFejerSum_mul_phase, ite_eq_right]
  intro hm
  simp only [fejerModes, Finset.mem_Icc] at hm
  have hSmall : |h| ≤ (M : ℤ) - 1 := abs_le.mpr (by omega)
  omega

theorem fejerPairCount_zero (M : ℕ) : fejerPairCount M 0 = M := by
  have hDiag :
      ((range M ×ˢ range M).filter (fun z : ℕ × ℕ => (z.1 : ℤ) - (z.2 : ℤ) = 0)) =
        (range M).image (fun j => (j,j)) := by
    ext z
    rcases z with ⟨k,l⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hk,_⟩, hkl⟩
      exact ⟨k,hk,rfl,by omega⟩
    · rintro ⟨j,hj,rfl,rfl⟩
      exact ⟨⟨hj,hj⟩,sub_self _⟩
  rw [fejerPairCount, hDiag, Finset.card_image_of_injective, Finset.card_range]
  exact fun _ _ h => congrArg Prod.fst h

theorem integral_shiftedFejerSum {M : ℕ} (hM : 0 < M) (J : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, shiftedFejerSum M J t) = (J.card : ℝ) / (M : ℝ) := by
  have hMode : (0 : ℤ) ∈ fejerModes M := by
    simp only [fejerModes, Finset.mem_Icc]
    omega
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h := integral_shiftedFejerSum_mul_phase M J 0
  rw [neg_zero, ite_eq_left hMode, shiftedFejerCoeff, neg_zero, fejerPairCount_zero] at h
  have hPhase (t : ℝ) : integerFourierPhase 0 t = 1 := by simp [integerFourierPhase]
  simp only [hPhase, mul_one, Finset.sum_const, nsmul_one, intervalIntegral.integral_ofReal] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, h]
  field_simp [hm]

/-- A finite Fourier polynomial supported in the integer interval
`[-B,B]`. -/
def HasIntegerFourierBand (F : ℝ → ℂ) (B : ℤ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ t, F t = ∑ k ∈ Icc (-B) B, c k * integerFourierPhase k t

theorem HasIntegerFourierBand.add {F G : ℝ → ℂ} {B : ℤ}
    (hF : HasIntegerFourierBand F B) (hG : HasIntegerFourierBand G B) :
    HasIntegerFourierBand (F+G) B := by
  obtain ⟨c,hc⟩ := hF
  obtain ⟨d,hd⟩ := hG
  refine ⟨fun k => c k + d k, fun t => ?_⟩
  change F t + G t = _
  rw [hc t, hd t, ← Finset.sum_add_distrib]
  simp only [add_mul]

theorem HasIntegerFourierBand.sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℂ) {B : ℤ}
    (hF : ∀ j ∈ S, HasIntegerFourierBand (F j) B) :
    HasIntegerFourierBand (∑ j ∈ S, F j) B := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun t => ?_⟩
    simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (hF j (mem_insert_self _ _)).add
      (ih (fun k hk => hF k (mem_insert_of_mem hk)))

theorem HasIntegerFourierBand.mul {F G : ℝ → ℂ} {A B : ℤ}
    (hF : HasIntegerFourierBand F A) (hG : HasIntegerFourierBand G B) :
    HasIntegerFourierBand (F*G) (A+B) := by
  obtain ⟨c,hc⟩ := hF
  obtain ⟨d,hd⟩ := hG
  let S := Icc (-A) A ×ˢ Icc (-B) B
  let mode (p : ℤ × ℤ) := p.1+p.2
  let coeff (p : ℤ × ℤ) := c p.1*d p.2
  refine ⟨fun k => ∑ p ∈ S.filter (fun p => mode p = k), coeff p, fun t => ?_⟩
  have hMap : ∀ p ∈ S, mode p ∈ Icc (-(A+B)) (A+B) := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hp₁
    obtain ⟨h₃,h₄⟩ := Finset.mem_Icc.mp hp₂
    simp only [mode, Finset.mem_Icc]
    omega
  change F t * G t = _
  rw [hc t, hd t]
  calc
    _ = ∑ p ∈ S, coeff p * integerFourierPhase (mode p) t := by
      unfold S
      rw [Finset.sum_mul_sum, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_mul_mul_comm, fejer_phase_add]
    _ = ∑ k ∈ Icc (-(A+B)) (A+B),
        ∑ p ∈ S.filter (fun p => mode p = k), coeff p * integerFourierPhase (mode p) t :=
      (Finset.sum_fiberwise_of_maps_to hMap _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]

theorem HasIntegerFourierBand.pow {F : ℝ → ℂ} {B : ℤ}
    (hF : HasIntegerFourierBand F B) (r : ℕ) :
    HasIntegerFourierBand (F^r) ((r : ℤ)*B) := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, fun t => ?_⟩
    simp [integerFourierPhase]
  | succ r ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ] using ih.mul hF

theorem HasIntegerFourierBand.integral_mul_phase_eq_zero {F : ℝ → ℂ} {B h : ℤ}
    (hF : HasIntegerFourierBand F B) (hh : B < |h|) :
    (∫ t in (0 : ℝ)..1, F t * integerFourierPhase h t) = 0 := by
  obtain ⟨c,hc⟩ := hF
  simp_rw [hc, integral_finite_fourier_sum_mul_phase]
  rw [ite_eq_right]
  intro hm
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hm
  have hSmall : |h| ≤ B := abs_le.mpr (by omega)
  exact (not_le_of_gt hh) hSmall

theorem normalizedFejer_translate_hasFourierBand (M : ℕ) (u : ℝ) :
    HasIntegerFourierBand (fun t => (normalizedFejer M (t-u) : ℂ)) ((M : ℤ)-1) := by
  refine ⟨fun k => (fejerPairCount M k : ℂ)/(M : ℂ)^2 * integerFourierPhase (-k) u, fun t => ?_⟩
  change (normalizedFejer M (t-u) : ℂ) = _
  rw [normalizedFejer_coe_eq_fourier_sum, fejerModes, neg_sub]
  simp only [fejer_phase_sub_time, mul_assoc]

/-- Sum of powers of the individual translates at selected grid centers. -/
noncomputable def shiftedFejerPowerSum (M : ℕ) (J : Finset ℕ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ J, normalizedFejer M (t-(j : ℝ)/(M : ℝ))^r

theorem shiftedFejerPowerSum_hasFourierBand (M : ℕ) (J : Finset ℕ) (r : ℕ) :
    HasIntegerFourierBand (fun t => (shiftedFejerPowerSum M J r t : ℂ))
      ((r : ℤ)*((M : ℤ)-1)) := by
  let F (j : ℕ) (t : ℝ) := (normalizedFejer M (t-(j : ℝ)/(M : ℝ)) : ℂ)^r
  have h : (fun t => (shiftedFejerPowerSum M J r t : ℂ)) = ∑ j ∈ J, F j := by
    funext t
    simp [shiftedFejerPowerSum, F]
  rw [h]
  exact HasIntegerFourierBand.sum J F (fun j _ =>
    (normalizedFejer_translate_hasFourierBand M ((j : ℝ)/(M : ℝ))).pow r)

theorem integral_shiftedFejerPowerSum_mul_phase_eq_zero (M : ℕ) (J : Finset ℕ) (r : ℕ) (h : ℤ)
    (hLarge : (r : ℤ)*((M : ℤ)-1) < |h|) :
    (∫ t in (0 : ℝ)..1, (shiftedFejerPowerSum M J r t : ℂ) * integerFourierPhase h t) = 0 :=
  (shiftedFejerPowerSum_hasFourierBand M J r).integral_mul_phase_eq_zero hLarge

theorem integral_shiftedFejerPow64_mul_phase_eq_zero (M : ℕ) (J : Finset ℕ) (h : ℤ)
    (hLarge : 64*((M : ℤ)-1) < |h|) :
    (∫ t in (0 : ℝ)..1, (shiftedFejerPowerSum M J 64 t : ℂ) * integerFourierPhase h t) = 0 :=
  integral_shiftedFejerPowerSum_mul_phase_eq_zero M J 64 h hLarge

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shiftedFejerSum_coe_eq_fourier_sum
#print axioms Goldbach.PrivateResearch.integral_shiftedFejerSum_mul_phase_eq_zero
#print axioms Goldbach.PrivateResearch.integral_shiftedFejerSum
#print axioms Goldbach.PrivateResearch.integral_shiftedFejerPow64_mul_phase_eq_zero
