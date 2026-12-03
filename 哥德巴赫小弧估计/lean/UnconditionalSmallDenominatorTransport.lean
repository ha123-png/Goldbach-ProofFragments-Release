import Conjectures.Goldbach.LowSkirtFromShortProgressions
import TotientRatioAverage
import CubePrefixPrimeEnergy

/- The arc transport and model-tail proof are adapted from SmallDenominatorTail
and FrozenSmallDenominatorTail, using the LowSkirtFromShortProgressions definitions. -/

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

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

/-- Actual squared residual over all closed-unit-interval numerator representatives. -/
noncomputable def reducedUnitArcEnergy (n q H : ℕ) : ℝ :=
  let R := (H : ℝ) / ((q : ℝ) * n)
  ∑ a ∈ tailNumerators q,
    ∫ t in Set.Icc ((a : ℝ) / q - R) ((a : ℝ) / q + R),
      ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2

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

/-- Outer arcs with small denominator, after removing the frozen exclusion
of height W and denominator limit W. -/
noncomputable def smallDenominatorTail (n Q H W : ℕ) : Set ℝ :=
  Set.Icc 0 1 ∩ (cap n Q H \ cap n W W)

private theorem measurable_smallDenominatorTail (n Q H W : ℕ) :
    MeasurableSet (smallDenominatorTail n Q H W) :=
  measurableSet_Icc.inter ((measurable_cap n Q H).diff (measurable_cap n W W))

private theorem setIntegral_le_sum_of_cover {ι : Type*} (J : Finset ι)
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) {E : Set ℝ} {A : ι → Set ℝ}
    (hE : MeasurableSet E) (hA : ∀ i ∈ J, MeasurableSet (A i))
    (hIE : IntegrableOn f E volume) (hIA : ∀ i ∈ J, IntegrableOn f (A i) volume)
    (hCover : ∀ t ∈ E, ∃ i ∈ J, t ∈ A i) :
    (∫ t in E, f t) ≤ ∑ i ∈ J, ∫ t in A i, f t := by
  classical
  rw [← integral_indicator hE]
  calc
    _ ≤ ∫ t, ∑ i ∈ J, (A i).indicator f t := by
      apply integral_mono ((integrable_indicator_iff hE).mpr hIE)
        (integrable_finsetSum J (fun i hi => (integrable_indicator_iff (hA i hi)).mpr (hIA i hi)))
      intro t
      by_cases ht : t ∈ E
      · obtain ⟨i, hi, htA⟩ := hCover t ht
        rw [Set.indicator_of_mem ht]
        calc
          _ = (A i).indicator f t := by rw [Set.indicator_of_mem htA]
          _ ≤ _ := single_le_sum (fun j _ => Set.indicator_nonneg (fun _ _ => hf _) _) hi
      · rw [Set.indicator_of_notMem ht]
        exact sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => hf _) _)
    _ = _ := by
      rw [integral_finsetSum _ (fun i hi => (integrable_indicator_iff (hA i hi)).mpr (hIA i hi))]
      exact sum_congr rfl (fun i hi => integral_indicator (hA i hi))

/-- The sum of actual local residuals over all residue classes at a common radius. -/
noncomputable def denominatorSpectrumError (n q : ℕ) (δ : ℝ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ a : ZMod q, ∫ β in (-δ)..δ,
      ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2

noncomputable def totalSpectrumError (n Q : ℕ) (δ : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 Q, denominatorSpectrumError n q δ

private theorem denominatorSpectrumError_nonneg (n q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ denominatorSpectrumError n q δ := by
  unfold denominatorSpectrumError
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun _ _ => intervalIntegral.integral_nonneg_of_forall
      (by linarith) (fun _ => sq_nonneg _)

private theorem totalSpectrumError_mono {n Q P : ℕ} (hQP : Q ≤ P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    totalSpectrumError n Q δ ≤ totalSpectrumError n P δ := by
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQP)
  exact fun q _ _ => denominatorSpectrumError_nonneg n q hδ

private theorem reducedUnitArcEnergy_le_common_radius {n q H : ℕ} (hq : 0 < q)
    {δ : ℝ} (hRδ : radius n H q ≤ δ) :
    reducedUnitArcEnergy n q H ≤ 2 * denominatorSpectrumError n q δ := by
  letI : NeZero q := ⟨hq.ne'⟩
  let R := radius n H q
  let G (a : ZMod q) (β : ℝ) :=
    ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
  let E (a : ZMod q) := ∫ β in (-R)..R, G a β
  have hR0 : 0 ≤ R := radius_nonneg n H q
  have hE (a : ZMod q) : 0 ≤ E a :=
    intervalIntegral.integral_nonneg_of_forall (by linarith only [hR0]) (fun _ => sq_nonneg _)
  have hCell (a : ℕ) (ha : a ∈ tailNumerators q) :
      (∫ t in Set.Icc ((a : ℝ) / q - R) ((a : ℝ) / q + R),
        ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) =
          E (a : ZMod q) := by
    have hUnit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2
    have hPt (t : ℝ) :
        G (a : ZMod q) (t - (a : ℝ) / q) =
          ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2 := by
      have ht : (a : ℝ) / q + (t - (a : ℝ) / q) = t := by ring
      unfold G
      rw [GoldbachGRHAnalytic.shifted_error_eq, GoldbachGRHWindow.additiveModel_eq_moebius _ hUnit,
        ht, model_eq_kernel]
      rfl
    have h := GoldbachGRHArcTransport.arc_integral n H (q, a) (G (a : ZMod q))
    rw [arc_eq_Icc] at h
    change (∫ t in Set.Icc ((a : ℝ) / q - R) ((a : ℝ) / q + R),
      G (a : ZMod q) (t - (a : ℝ) / q)) = E (a : ZMod q) at h
    simpa only [hPt] using h
  have hExtend (a : ZMod q) : E a ≤ ∫ β in (-δ)..δ, G a β := by
    have hG : Continuous (G a) := by
      unfold G GoldbachWindow.poly GoldbachFourthMoment.phase
      fun_prop
    exact intervalIntegral.integral_mono_interval (neg_le_neg hRδ) (by linarith only [hR0]) hRδ
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hG.intervalIntegrable _ _)
  calc
    _ = ∑ a ∈ tailNumerators q, E (a : ZMod q) := sum_congr rfl hCell
    _ ≤ 2 * (∑ a : ZMod q, E a) := sum_numerators_le_real q E hE
    _ ≤ 2 * denominatorSpectrumError n q δ := by
      rw [denominatorSpectrumError, dif_neg hq.ne']
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hExtend a) (by norm_num)

/-- Direct energy on the entire small-denominator shell from a common-radius
variance bound. The subtracted prefix is counted once on the whole circle. -/
theorem shell_energy_le_common_residual {n Q H W P : ℕ} (hn : 0 < n) (hQ : 0 < Q)
    (hQW : Q ≤ W) (hWH : W ≤ H) (hQP : Q ≤ P)
    {δ D : ℝ} (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (hWidth : (H : ℝ) / (n : ℝ) ≤ δ)
    (hD : (∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient) ≤ D * Q) :
    (∫ t in smallDenominatorTail n Q H W, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
      8 * totalSpectrumError n P δ + 4 * D * n * Q / W +
        2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 := by
  classical
  let J := (Icc 1 Q).sigma tailNumerators
  let A (i : (q : ℕ) × ℕ) := arc n H (i.1, i.2) \ arc n W (i.1, i.2)
  let S := smallDenominatorTail n Q H W
  let F := fullPrimeLogSeries n
  let P₀ := cubePrefixPrimeLogSeries n
  let f (t : ℝ) := ‖F t‖ ^ 2
  have hF : Continuous F := continuous_fullPrimeLogSeries n
  have hf : Continuous f := hF.norm.pow 2
  have hS : S ⊆ Set.Icc 0 1 := Set.inter_subset_left
  have hFI : IntegrableOn f S volume := hf.continuousOn.integrableOn_Icc.mono_set hS
  have hCover (t : ℝ) (ht : t ∈ S) : ∃ i ∈ J, t ∈ A i := by
    obtain ⟨⟨q, a⟩, hi, htA⟩ := mem_cap.mp ht.2.1
    obtain ⟨hq1, hqQ, ha, hcop⟩ := mem_centers.mp hi
    refine ⟨⟨q, a⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq1, hqQ⟩, ?_⟩, htA, ?_⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha), hcop⟩
    · exact fun htW => ht.2.2 (mem_cap.mpr
        ⟨(q, a), mem_centers.mpr ⟨hq1, hqQ.trans hQW, ha, hcop⟩, htW⟩)
  have hCoverBound := setIntegral_le_sum_of_cover J (fun t => sq_nonneg _)
    (measurable_smallDenominatorTail n Q H W)
    (fun i _ => (measurable_arc n H (i.1, i.2)).diff (measurable_arc n W (i.1, i.2)))
    hFI (fun i _ => (arc_integrable_continuous hf n H (i.1, i.2)).mono_set Set.sdiff_subset)
    hCover
  have hPer (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ a ∈ tailNumerators q, ∫ t in A ⟨q, a⟩, f t) ≤
        4 * denominatorSpectrumError n q δ +
          2 * ((n : ℝ) / W) * ((q : ℝ) / q.totient) := by
    have hq1 := (mem_Icc.mp hq).1
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hRδ : radius n H q ≤ δ := by
      apply le_trans _ hWidth
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg H) hnR
        (le_mul_of_one_le_left hnR.le hqR)
    have hBudget := reducedUnitArcEnergy_le_common_radius hq1 hRδ
    exact (smallDenominator_prime_tail_sq hn hq1 (hQ.trans_le hQW) hWH
      (hRδ.trans hδhalf)).trans
      (add_le_add ((mul_le_mul_of_nonneg_left hBudget (by norm_num)).trans_eq (by ring)) le_rfl)
  have hFull : (∫ t in S, f t) ≤
      4 * totalSpectrumError n P δ + 2 * D * n * Q / W := by
    calc
      _ ≤ ∑ i ∈ J, ∫ t in A i, f t := hCoverBound
      _ ≤ ∑ q ∈ Icc 1 Q,
          (4 * denominatorSpectrumError n q δ +
            2 * ((n : ℝ) / W) * ((q : ℝ) / q.totient)) := by
        rw [show J = (Icc 1 Q).sigma tailNumerators from rfl, sum_sigma]
        exact sum_le_sum hPer
      _ = 4 * totalSpectrumError n Q δ +
          (2 * ((n : ℝ) / W)) * ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        rfl
      _ ≤ 4 * totalSpectrumError n P δ + (2 * ((n : ℝ) / W)) * (D * Q) :=
        add_le_add (mul_le_mul_of_nonneg_left (totalSpectrumError_mono hQP hδ) (by norm_num))
          (mul_le_mul_of_nonneg_left hD (by positivity))
      _ = _ := by ring
  have hP : Continuous P₀ := by
    unfold P₀ cubePrefixPrimeLogSeries primeSeriesPhase
    fun_prop
  have hPI : IntegrableOn (fun t => ‖P₀ t‖ ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (hP.norm.pow 2).continuousOn.integrableOn_Icc
  have hTI : IntegrableOn (fun t => ‖F t - P₀ t‖ ^ 2) S volume :=
    ((hF.sub hP).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hS
  have hSumI : IntegrableOn (fun t => 2 * f t + 2 * ‖P₀ t‖ ^ 2) S volume := by
    change Integrable ((fun t => 2 * f t) + (fun t => 2 * ‖P₀ t‖ ^ 2)) (volume.restrict S)
    exact (hFI.const_mul 2).add ((hPI.mono_set hS).const_mul 2)
  have hPoint (t : ℝ) : ‖F t - P₀ t‖ ^ 2 ≤ 2 * f t + 2 * ‖P₀ t‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F t) (P₀ t)) 2).trans ?_
    unfold f
    nlinarith only [sq_nonneg (‖F t‖ - ‖P₀ t‖)]
  have hPref : (∫ t in S, ‖P₀ t‖ ^ 2) ≤
      ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 :=
    (setIntegral_mono_set hPI (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hS)).trans (cubePrefixPrimeLogSeries_energy_le n)
  calc
    _ ≤ ∫ t in S, (2 * f t + 2 * ‖P₀ t‖ ^ 2) := setIntegral_mono hTI hSumI hPoint
    _ = 2 * (∫ t in S, f t) + 2 * (∫ t in S, ‖P₀ t‖ ^ 2) := by
      rw [integral_add (hFI.const_mul 2) ((hPI.mono_set hS).const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hFull (by norm_num))
      (mul_le_mul_of_nonneg_left hPref (by norm_num))).trans_eq (by ring)

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.shell_energy_le_common_residual
