import ReducedPrimeEnergyTransport

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open GoldbachGRHArcs

private theorem radius_nonneg (n H q : ℕ) : 0 ≤ radius n H q := by
  unfold radius
  positivity

private theorem continuous_fullPrimeLogSeries (n : ℕ) : Continuous (fullPrimeLogSeries n) := by
  unfold fullPrimeLogSeries primeSeriesPhase
  fun_prop

private theorem model_eq_kernel (n q : ℕ) (t : ℝ) :
    nearRootRationalModel n q t =
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * GoldbachGRHKernel.kernel n t := by
  rw [GoldbachGRHKernel.kernel_eq_sum]
  rfl

private theorem arc_integrable_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (n H : ℕ) (i : ℕ × ℕ) : IntegrableOn f (arc n H i) volume := by
  rw [arc_eq_Icc]
  exact hf.continuousOn.integrableOn_Icc

private theorem kernel_arc_integral (n H : ℕ) (i : ℕ × ℕ) :
    (∫ t in arc n H i, ‖GoldbachGRHKernel.kernel n (t - center i)‖ ^ 2) =
      GoldbachGRHKernel.mass n (radius n H i.1) :=
  GoldbachGRHArcTransport.arc_integral n H i
    (fun t => ‖GoldbachGRHKernel.kernel n t‖ ^ 2)

/-- The model on the part of the outer arc strictly beyond the inner radius. -/
theorem smallDenominator_model_tail_sq {n H W : ℕ} {i : ℕ × ℕ}
    (hWH : W ≤ H) (hi : 0 < i.1)
    (hb : 0 < radius n W i.1) (hR : radius n H i.1 ≤ 1 / 2) :
    (∫ t in arc n H i \ arc n W i, ‖nearRootRationalModel n i.1 (t - center i)‖ ^ 2) ≤
      (1 / (i.1.totient : ℝ)) ^ 2 / (2 * radius n W i.1) := by
  let F (t : ℝ) := ‖GoldbachGRHKernel.kernel n (t - center i)‖ ^ 2
  have hF : Continuous F :=
    (((GoldbachGRHKernel.kernel_continuous n).comp
      (continuous_id.sub continuous_const)).norm.pow 2)
  have him : MeasurableSet (arc n W i) := measurable_arc n W i
  have hsub := arc_mono (n := n) hWH i
  have hInt := arc_integrable_continuous hF n H i
  have hu := setIntegral_sdiff him hInt hsub
  change (∫ t in arc n H i \ arc n W i, F t) =
    (∫ t in arc n H i, ‖GoldbachGRHKernel.kernel n (t - center i)‖ ^ 2) -
    (∫ t in arc n W i, ‖GoldbachGRHKernel.kernel n (t - center i)‖ ^ 2) at hu
  rw [kernel_arc_integral, kernel_arc_integral] at hu
  have hRad : radius n W i.1 ≤ radius n H i.1 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hWH) (by positivity)
  have hB := GoldbachGRHKernel.mass_loss n hb (hRad.trans hR)
  have hU := GoldbachGRHKernel.mass_loss n (hb.trans_le hRad) hR
  have hTail : (∫ t in arc n H i \ arc n W i, F t) ≤ 1 / (2 * radius n W i.1) := by
    linarith only [hu, hU.1, hB.2]
  have hφ : 0 < (i.1.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hi)
  let c : ℂ := (ArithmeticFunction.moebius i.1 : ℂ) / (i.1.totient : ℂ)
  have hc : ‖c‖ ≤ 1 / (i.1.totient : ℝ) := by
    unfold c
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := i.1))) hφ.le
  calc
    _ = ‖c‖ ^ 2 * ∫ t in arc n H i \ arc n W i, F t := by
      simp only [model_eq_kernel, ← MeasureTheory.integral_const_mul, F, c, norm_mul, mul_pow]
    _ ≤ ‖c‖ ^ 2 * (1 / (2 * radius n W i.1)) :=
      mul_le_mul_of_nonneg_left hTail (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (by positivity)

def tailNumerators (q : ℕ) : Finset ℕ :=
  (range (q + 1)).filter (fun a => a.Coprime q)

private theorem card_tailNumerators_le (q : ℕ) (hq : 0 < q) :
    ((tailNumerators q).card : ℝ) ≤ 2 * (q.totient : ℝ) := by
  have hφ : 1 ≤ q.totient := Nat.totient_pos.mpr hq
  have hEq : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [mem_filter, Nat.coprime_comm]
  have hCard : (tailNumerators q).card ≤ q.totient + 1 := by
    unfold tailNumerators
    rw [range_add_one, filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (fun h => (Nat.lt_irrefl q) (mem_range.mp (mem_filter.mp h).1)),
        hEq]
    · rw [hEq]
      omega
  exact_mod_cast (show (tailNumerators q).card ≤ 2 * q.totient by omega)

private theorem norm_sq_le_error_add_model (F M : ℂ) :
    ‖F‖ ^ 2 ≤ 2 * ‖F - M‖ ^ 2 + 2 * ‖M‖ ^ 2 := by
  have h := (norm_add_le (F - M) M)
  rw [sub_add_cancel] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖F - M‖ - ‖M‖)]

private theorem smallDenominator_prime_tail_sq_single {n H W q a : ℕ}
    (hq : 0 < q) (hWH : W ≤ H) (hb : 0 < radius n W q)
    (hR : radius n H q ≤ 1 / 2) :
    (∫ t in arc n H (q, a) \ arc n W (q, a), ‖fullPrimeLogSeries n t‖ ^ 2) ≤
      2 * (∫ t in arc n H (q, a),
        ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - center (q, a))‖ ^ 2) +
        2 * ((1 / (q.totient : ℝ)) ^ 2 / (2 * radius n W q)) := by
  let A := arc n H (q, a)
  let S := A \ arc n W (q, a)
  let F := fullPrimeLogSeries n
  let M (t : ℝ) := nearRootRationalModel n q (t - center (q, a))
  let E (t : ℝ) := ‖F t - M t‖ ^ 2
  let P (t : ℝ) := ‖M t‖ ^ 2
  have hF := continuous_fullPrimeLogSeries n
  have hM : Continuous M := by
    simp only [M, model_eq_kernel]
    exact continuous_const.mul ((GoldbachGRHKernel.kernel_continuous n).comp
      (continuous_id.sub continuous_const))
  have hE : IntegrableOn E A volume :=
    arc_integrable_continuous ((hF.sub hM).norm.pow 2) n H (q, a)
  have hP : IntegrableOn P A volume := arc_integrable_continuous (hM.norm.pow 2) n H (q, a)
  have hS : S ⊆ A := Set.sdiff_subset
  change (∫ t in S, ‖F t‖ ^ 2) ≤ 2 * (∫ t in A, E t) + _
  calc
    _ ≤ ∫ t in S, (2 * E t + 2 * P t) :=
      setIntegral_mono (arc_integrable_continuous (hF.norm.pow 2) n H (q, a)
        |>.mono_set hS)
        (((hE.mono_set hS).const_mul 2).add ((hP.mono_set hS).const_mul 2))
        (fun t => norm_sq_le_error_add_model (F t) (M t))
    _ = 2 * (∫ t in S, E t) + 2 * (∫ t in S, P t) := by
      rw [integral_add ((hE.mono_set hS).const_mul 2) ((hP.mono_set hS).const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hE (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hS)) (by norm_num))
      (mul_le_mul_of_nonneg_left
        (smallDenominator_model_tail_sq (i := (q, a)) hWH hq hb hR) (by norm_num))

private theorem tail_model_coefficient {n q W φ : ℝ}
    (hn : n ≠ 0) (hq : q ≠ 0) (hW : W ≠ 0) (hφ : φ ≠ 0) :
    (2 * φ) * (2 * ((1 / φ) ^ 2 / (2 * (W / (q * n))))) =
      2 * (n / W) * (q / φ) := by
  field_simp [hn, hq, hW, hφ]

private theorem sum_le_twice_sum_add_card
    (J : Finset ℕ) (T E : ℕ → ℝ) (m : ℝ)
    (h : ∀ a ∈ J, T a ≤ 2 * E a + m) :
    (∑ a ∈ J, T a) ≤ 2 * (∑ a ∈ J, E a) + (J.card : ℝ) * m := by
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

/-- The actual prime spectrum on the shell at denominator q. The two
representatives at denominator one are both included. -/
theorem smallDenominator_prime_tail_sq {n H W q : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hW : 0 < W)
    (hWH : W ≤ H) (hR : radius n H q ≤ 1 / 2) :
    (∑ a ∈ tailNumerators q,
      ∫ t in arc n H (q, a) \ arc n W (q, a), ‖fullPrimeLogSeries n t‖ ^ 2) ≤
      2 * reducedUnitArcEnergy n q H +
        2 * ((n : ℝ) / W) * ((q : ℝ) / q.totient) := by
  let J := tailNumerators q
  let T (a : ℕ) := ∫ t in arc n H (q, a) \ arc n W (q, a), ‖fullPrimeLogSeries n t‖ ^ 2
  let E (a : ℕ) := ∫ t in arc n H (q, a),
    ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - center (q, a))‖ ^ 2
  let b := radius n W q
  let m := 2 * ((1 / (q.totient : ℝ)) ^ 2 / (2 * b))
  have hb : 0 < b := by unfold b radius; positivity
  have hm : 0 ≤ m :=
    mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hb.le))
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hPoint (a : ℕ) : T a ≤ 2 * E a + m :=
    smallDenominator_prime_tail_sq_single hq hWH hb hR
  have hArcSum : reducedUnitArcEnergy n q H = ∑ a ∈ J, E a := by
    unfold reducedUnitArcEnergy
    apply sum_congr rfl
    intro a _
    unfold E
    rw [arc_eq_Icc n H (q, a)]
    rfl
  have hCard : (J.card : ℝ) * m ≤ 2 * ((n : ℝ) / W) * ((q : ℝ) / q.totient) := by
    refine (mul_le_mul_of_nonneg_right (card_tailNumerators_le q hq) hm).trans_eq ?_
    exact tail_model_coefficient (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hq.ne')
      (Nat.cast_ne_zero.mpr hW.ne') hφ.ne'
  change (∑ a ∈ J, T a) ≤ 2 * reducedUnitArcEnergy n q H + _
  rw [hArcSum]
  exact (sum_le_twice_sum_add_card J T E m (fun a _ => hPoint a)).trans (add_le_add le_rfl hCard)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.smallDenominator_model_tail_sq
#print axioms Goldbach.PrivateResearch.smallDenominator_prime_tail_sq
