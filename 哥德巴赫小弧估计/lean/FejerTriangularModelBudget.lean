import FejerRationalModelCancellation
import NearRootVaughanTypeI
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem norm_integer_phase (h : ℤ) (t : ℝ) : ‖integerFourierPhase h t‖ = 1 := by
  unfold integerFourierPhase
  exact Complex.norm_exp_ofReal_mul_I _

private theorem fejerPow64_nonneg (M : ℕ) (J : Finset ℕ) (t : ℝ) :
    0 ≤ shiftedFejerPowerSum M J 64 t :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg (normalizedFejer_nonneg M _) 64)

theorem norm_intervalWeightFourierMoment_le_mean {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (h : ℤ) :
    ‖intervalWeightFourierMoment w h‖ ≤ ∫ t in (0 : ℝ)..1, w t := by
  unfold intervalWeightFourierMoment
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t _
  change ‖(w t : ℂ)*integerFourierPhase h t‖ = w t
  rw [norm_mul, norm_integer_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw t)]

/-- The finite phase model weighted by the physical overlap factor
`n-|h|` on the Fourier support of the power-64 weight. -/
noncomputable def triangularFejerModelPair {ι : Type*} (n M : ℕ) (J : Finset ℕ)
    (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) : ℂ :=
  let B : ℤ := 64*((M : ℤ)-1)
  ∑ h ∈ Icc (-B) B, ((n : ℂ) - (↑|h| : ℂ)) *
    (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h)

theorem norm_triangularFejerModelPair_le_sum {ι : Type*} (n M : ℕ) (J : Finset ℕ)
    (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) :
    let B : ℤ := 64*((M : ℤ)-1)
    let μ := ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t
    let A := ∑ i ∈ I, ‖α i‖
    ‖triangularFejerModelPair n M J I x α‖ ≤
      (n : ℝ)*(∑ i ∈ I, ‖α i‖ * shiftedFejerPowerSum M J 64 (x i)) +
        ((Icc (-B) B).card : ℝ)*((B : ℝ)*μ*A) := by
  intro B μ A
  let S := Icc (-B) B
  let w := shiftedFejerPowerSum M J 64
  let U (h : ℤ) := intervalWeightFourierMoment w h * finiteRationalPhaseModel I x α h
  have hSplit : triangularFejerModelPair n M J I x α =
      (n : ℂ)*(∑ h ∈ S, U h) - ∑ h ∈ S, (↑|h| : ℂ)*U h := by
    change (∑ h ∈ S, ((n : ℂ)-(↑|h| : ℂ))*U h) = _
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hMean : 0 ≤ μ :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => fejerPow64_nonneg M J t)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hNormModel (h : ℤ) : ‖finiteRationalPhaseModel I x α h‖ ≤ A := by
    unfold finiteRationalPhaseModel
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_integer_phase, mul_one]
  rw [hSplit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    change ‖∑ h ∈ Icc (-(64*((M : ℤ)-1))) (64*((M : ℤ)-1)),
      intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h‖ ≤ _
    rw [fejerPow64_pair_model_eq]
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerPow64_nonneg M J (x i))]
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _h ∈ S, (B : ℝ)*μ*A := by
        apply Finset.sum_le_sum
        intro h hh
        have hAbs : ‖(↑|h| : ℂ)‖ ≤ (B : ℝ) := by
          rw [Complex.norm_intCast, ← Int.cast_abs, abs_of_nonneg (abs_nonneg h)]
          exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hh))
        rw [norm_mul, norm_mul, ← mul_assoc]
        exact mul_le_mul (mul_le_mul hAbs
          (norm_intervalWeightFourierMoment_le_mean (fejerPow64_nonneg M J) h)
          (norm_nonneg _) ((norm_nonneg _).trans hAbs)) (hNormModel h) (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans hAbs) hMean)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem norm_triangularFejerModelPair_le {ι : Type*} (n M : ℕ) (J : Finset ℕ)
    (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) {η : ℝ}
    (hSmall : ∀ i ∈ I, shiftedFejerPowerSum M J 64 (x i) ≤ η) :
    let B : ℤ := 64*((M : ℤ)-1)
    let μ := ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t
    let A := ∑ i ∈ I, ‖α i‖
    ‖triangularFejerModelPair n M J I x α‖ ≤
      (n : ℝ)*(η*A) + ((Icc (-B) B).card : ℝ)*((B : ℝ)*μ*A) := by
  intro B μ A
  apply (norm_triangularFejerModelPair_le_sum n M J I x α).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm η]
  exact mul_le_mul_of_nonneg_left (hSmall i hi) (norm_nonneg _)

/-- Reduced centers with positive denominator at most `Q`. -/
def smallDenominatorModelCenters (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 Q ×ˢ range Q).filter (fun p => p.2 < p.1 ∧ p.2.Coprime p.1)

noncomputable def smallDenominatorModelPoint (p : ℕ × ℕ) : ℝ := (p.2 : ℝ)/(p.1 : ℝ)

theorem smallDenominatorModelCenters_card_le (Q : ℕ) :
    (smallDenominatorModelCenters Q).card ≤ Q^2 := by
  have h := Finset.card_filter_le (Icc 1 Q ×ˢ range Q)
    (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.2.Coprime p.1)
  simpa [smallDenominatorModelCenters, Finset.card_product, Nat.card_Icc, pow_two] using h

/-- Quantitative budget for the finite reduced-center model itself. -/
theorem norm_smallDenominator_triangularFejerModelPair_at_le {n M Q : ℕ}
    (hn : 1 ≤ n) (hM : 0 < M) (J : Finset ℕ) (y : ℕ × ℕ → ℝ) (α : ℕ × ℕ → ℂ)
    (hQ : (Q : ℝ) ≤ (n : ℝ)^(1/500 : ℝ))
    (hB : 64*((M : ℝ)-1) ≤ (n : ℝ)^(13/25 : ℝ))
    (hMean : (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) ≤ 2*(n : ℝ)^(-(3/25) : ℝ))
    (hα : ∀ i ∈ smallDenominatorModelCenters Q, ‖α i‖ ≤ 1)
    (hLeak : ∀ i ∈ smallDenominatorModelCenters Q,
      shiftedFejerPowerSum M J 64 (y i) ≤ (n : ℝ)^(-(1/10) : ℝ)) :
    ‖triangularFejerModelPair n M J (smallDenominatorModelCenters Q) y α‖ ≤
      7*(n : ℝ)^(231/250 : ℝ) := by
  let x : ℝ := n
  let B : ℤ := 64*((M : ℤ)-1)
  let S := Icc (-B) B
  let I := smallDenominatorModelCenters Q
  let A := ∑ i ∈ I, ‖α i‖
  let μ := ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx := zero_lt_one.trans_le hx1
  have hB0 : 0 ≤ B := by dsimp only [B]; omega
  have hBr0 : 0 ≤ (B : ℝ) := by exact_mod_cast hB0
  have hBr : (B : ℝ) ≤ x^(13/25 : ℝ) := by simpa [B,x] using hB
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hμ : 0 ≤ μ :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => fejerPow64_nonneg M J t)
  have hWeight : A ≤ x^(1/250 : ℝ) := calc
    _ ≤ ∑ _i ∈ I, (1 : ℝ) := Finset.sum_le_sum hα
    _ = (I.card : ℝ) := by simp
    _ ≤ (Q : ℝ)^2 := by exact_mod_cast smallDenominatorModelCenters_card_le Q
    _ ≤ ((n : ℝ)^(1/500 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num [x]
  have hCountInt : (S.card : ℤ) = B + 1 - (-B) := Int.card_Icc_of_le (-B) B (by omega)
  have hCount : (S.card : ℝ) = (B : ℝ)+1-(-(B : ℝ)) := by exact_mod_cast hCountInt
  have hCountBound : (S.card : ℝ) ≤ 3*x^(13/25 : ℝ) := by
    have hPower := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 13/25)
    linarith only [hCount,hPower,hBr]
  have hMain : x*(x^(-(1/10) : ℝ)*A) ≤ x^(113/125 : ℝ) := calc
    _ ≤ x*(x^(-(1/10) : ℝ)*x^(1/250 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWeight (by positivity)) hx.le
    _ = x^(1 : ℝ)*(x^(-(1/10) : ℝ)*x^(1/250 : ℝ)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  have hError : (S.card : ℝ)*((B : ℝ)*μ*A) ≤ 6*x^(231/250 : ℝ) := calc
    _ ≤ (3*x^(13/25 : ℝ))*((x^(13/25 : ℝ))*(2*x^(-(3/25) : ℝ))*x^(1/250 : ℝ)) :=
      mul_le_mul hCountBound
        (mul_le_mul (mul_le_mul hBr hMean hμ (by positivity)) hWeight hA (by positivity))
        (mul_nonneg (mul_nonneg hBr0 hμ) hA) (by positivity)
    _ = 6*(x^(13/25 : ℝ)*x^(13/25 : ℝ)*x^(-(3/25) : ℝ)*x^(1/250 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  have hMain' := hMain.trans (Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (113/125 : ℝ) ≤ 231/250))
  calc
    _ ≤ x*(x^(-(1/10) : ℝ)*A) + (S.card : ℝ)*((B : ℝ)*μ*A) :=
      norm_triangularFejerModelPair_le n M J I y α hLeak
    _ ≤ x^(231/250 : ℝ)+6*x^(231/250 : ℝ) := add_le_add hMain' hError
    _ = _ := by ring

theorem norm_smallDenominator_triangularFejerModelPair_le {n M Q : ℕ}
    (hn : 1 ≤ n) (hM : 0 < M) (J : Finset ℕ) (α : ℕ × ℕ → ℂ)
    (hQ : (Q : ℝ) ≤ (n : ℝ)^(1/500 : ℝ))
    (hB : 64*((M : ℝ)-1) ≤ (n : ℝ)^(13/25 : ℝ))
    (hMean : (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) ≤ 2*(n : ℝ)^(-(3/25) : ℝ))
    (hα : ∀ i ∈ smallDenominatorModelCenters Q, ‖α i‖ ≤ 1)
    (hLeak : ∀ i ∈ smallDenominatorModelCenters Q,
      shiftedFejerPowerSum M J 64 (smallDenominatorModelPoint i) ≤ (n : ℝ)^(-(1/10) : ℝ)) :
    ‖triangularFejerModelPair n M J (smallDenominatorModelCenters Q) smallDenominatorModelPoint α‖ ≤
      7*(n : ℝ)^(231/250 : ℝ) :=
  norm_smallDenominator_triangularFejerModelPair_at_le hn hM J smallDenominatorModelPoint α
    hQ hB hMean hα hLeak

theorem eventually_const_rpow_le_log_budget {K β ε : ℝ} (hK : 0 < K) (hβ : β < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K*(n : ℝ)^β ≤ ε*n/(1+Real.log n)^2 := by
  have hRatio : 0 < ε/K := div_pos hε hK
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_logScale_le_rpow
    (ε := (1-β)/2) (a := Real.sqrt (ε/K)) (by linarith) (Real.sqrt_pos.mpr hRatio)]
    with n hn hLog
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < 1+Real.log n := by linarith only [Real.log_natCast_nonneg n]
  have hSq : (1+Real.log n)^2 ≤ (ε/K)*(n : ℝ)^(1-β) := calc
    _ ≤ (Real.sqrt (ε/K)*(n : ℝ)^((1-β)/2))^2 := pow_le_pow_left₀ hL.le hLog 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt hRatio.le, ← Real.rpow_mul_natCast hx.le]
      congr 2
      norm_num
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ (K*(n : ℝ)^β)*((ε/K)*(n : ℝ)^(1-β)) :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = ε*((n : ℝ)^β*(n : ℝ)^(1-β)) := by field_simp [hK.ne']
    _ = _ := by rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]

/-- Any prescribed logarithmic budget for the finite reduced-center model. -/
theorem eventually_smallDenominator_triangularFejerModelPair_at_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M Q : ℕ) (J : Finset ℕ) (y : ℕ × ℕ → ℝ) (α : ℕ × ℕ → ℂ), 0 < M →
      (Q : ℝ) ≤ (n : ℝ)^(1/500 : ℝ) →
      64*((M : ℝ)-1) ≤ (n : ℝ)^(13/25 : ℝ) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) ≤ 2*(n : ℝ)^(-(3/25) : ℝ) →
      (∀ i ∈ smallDenominatorModelCenters Q, ‖α i‖ ≤ 1) →
      (∀ i ∈ smallDenominatorModelCenters Q,
        shiftedFejerPowerSum M J 64 (y i) ≤ (n : ℝ)^(-(1/10) : ℝ)) →
      ‖triangularFejerModelPair n M J (smallDenominatorModelCenters Q) y α‖ ≤
        ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_const_rpow_le_log_budget (K := 7) (β := 231/250) (by norm_num) (by norm_num) hε] with n hn hBudget
  intro M Q J y α hM hQ hB hMean hα hLeak
  exact (norm_smallDenominator_triangularFejerModelPair_at_le hn hM J y α hQ hB hMean hα hLeak).trans hBudget

theorem eventually_smallDenominator_triangularFejerModelPair_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M Q : ℕ) (J : Finset ℕ) (α : ℕ × ℕ → ℂ), 0 < M →
      (Q : ℝ) ≤ (n : ℝ)^(1/500 : ℝ) →
      64*((M : ℝ)-1) ≤ (n : ℝ)^(13/25 : ℝ) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) ≤ 2*(n : ℝ)^(-(3/25) : ℝ) →
      (∀ i ∈ smallDenominatorModelCenters Q, ‖α i‖ ≤ 1) →
      (∀ i ∈ smallDenominatorModelCenters Q,
        shiftedFejerPowerSum M J 64 (smallDenominatorModelPoint i) ≤ (n : ℝ)^(-(1/10) : ℝ)) →
      ‖triangularFejerModelPair n M J (smallDenominatorModelCenters Q) smallDenominatorModelPoint α‖ ≤
        ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_smallDenominator_triangularFejerModelPair_at_le hε] with n hBudget
  intro M Q J α
  exact hBudget M Q J smallDenominatorModelPoint α

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_smallDenominator_triangularFejerModelPair_le
#print axioms Goldbach.PrivateResearch.eventually_smallDenominator_triangularFejerModelPair_le
#print axioms Goldbach.PrivateResearch.norm_triangularFejerModelPair_le_sum
#print axioms Goldbach.PrivateResearch.eventually_const_rpow_le_log_budget
