import UnconditionalTailAsymptotic
import SelectedPrimeTransfer
import FareyArcMultiplicity

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

open GoldbachGRHArcs
open ImprovedPacketTail (length packet)

noncomputable def exactDirichletRadius (M q : ℕ) : ℝ :=
  1 / (((M : ℝ) + 1) * (q : ℝ))

private theorem exactDirichletRadius_nonneg (M q : ℕ) : 0 ≤ exactDirichletRadius M q := by
  unfold exactDirichletRadius
  positivity

private theorem exactDirichletRadius_le_arc {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    exactDirichletRadius n.sqrt q ≤ radius n (n.sqrt + 1) q := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsq : (n : ℝ) < ((n.sqrt : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  unfold exactDirichletRadius radius
  rw [Nat.cast_add, Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity) (mul_pos hqR hnR)).mpr
  rw [one_mul]
  calc
    _ ≤ (q : ℝ) * ((n.sqrt : ℝ) + 1)^2 := mul_le_mul_of_nonneg_left hsq.le hqR.le
    _ = _ := by ring

private noncomputable def cellMask (E : Set ℝ) : ℝ → ℝ :=
  E.indicator (fun _ => (1 : ℝ))

private theorem cellMask_nonneg (E : Set ℝ) (t : ℝ) : 0 ≤ cellMask E t :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem cellMask_le_one (E : Set ℝ) (t : ℝ) : cellMask E t ≤ 1 := by
  classical
  by_cases h : t ∈ E <;> simp [cellMask, h]

private theorem cellMask_mul (E : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    cellMask E t * f t = E.indicator f t := by
  classical
  by_cases h : t ∈ E
  · simp only [cellMask, Set.indicator_of_mem h, one_mul]
  · simp only [cellMask, Set.indicator_of_notMem h, zero_mul]

private theorem dirichletCell_energy_shift (M q a : ℕ) (E : Set ℝ)
    (hE : MeasurableSet E) (F : ℝ → ℂ) :
    (∫ t in E ∩ dirichletCell M (q, a), ‖F t‖ ^ 2) =
      ∫ β in -(exactDirichletRadius M q)..exactDirichletRadius M q,
        cellMask E ((a : ℝ) / q + β) * ‖F ((a : ℝ) / q + β)‖ ^ 2 := by
  let r := exactDirichletRadius M q
  let c := (a : ℝ) / q
  let f (t : ℝ) := ‖F t‖ ^ 2
  have hr : 0 ≤ r := exactDirichletRadius_nonneg M q
  have hc : dirichletCell M (q, a) = Set.Icc (c - r) (c + r) := by
    ext t
    change |t - c| ≤ r ↔ t ∈ Set.Icc (c - r) (c + r)
    rw [abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hShift := intervalIntegral.integral_comp_add_right
    (f := E.indicator f) (a := -r) (b := r) c
  rw [show -r + c = c - r by ring, add_comm r c] at hShift
  change (∫ t in E ∩ dirichletCell M (q, a), f t) =
    ∫ β in -r..r, cellMask E (c + β) * f (c + β)
  rw [Set.inter_comm, ← setIntegral_indicator hE, hc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hr] : c - r ≤ c + r)]
  rw [← hShift]
  apply intervalIntegral.integral_congr
  intro β _
  change E.indicator f (β + c) = cellMask E (c + β) * f (c + β)
  rw [add_comm β c, cellMask_mul]

private theorem sum_centers_eq_sum_numerators (P : ℕ) (F : ℕ × ℕ → ℝ) :
    (∑ i ∈ centers P, F i) = ∑ q ∈ Icc 1 P, ∑ a ∈ tailNumerators q, F (q,a) := by
  classical
  unfold centers
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro q hq
  rw [← sum_filter]
  congr 1
  ext a
  simp only [tailNumerators, mem_filter, mem_range]
  have hqP := (mem_Icc.mp hq).2
  omega

/-- Exact Dirichlet cells are summed with their actual real arc widths. -/
noncomputable def dirichletPrefixEnergy (n P : ℕ) (E : Set ℝ) (F : ℝ → ℂ) : ℝ :=
  ∑ i ∈ centers P, ∫ t in E ∩ dirichletCell n.sqrt i, ‖F t‖ ^ 2

private theorem dirichletPrefixEnergy_eq_selected (n P : ℕ) (E : Set ℝ)
    (hE : MeasurableSet E) (F : ℝ → ℂ) :
    dirichletPrefixEnergy n P E F =
      ∑ q ∈ Icc 1 P, selectedShiftedArcEnergy (tailNumerators q) q (cellMask E)
        (exactDirichletRadius n.sqrt q) (fun a β => F ((a : ℝ) / q + β)) := by
  rw [dirichletPrefixEnergy, sum_centers_eq_sum_numerators]
  apply sum_congr rfl
  intro q _
  exact sum_congr rfl (fun a _ => dirichletCell_energy_shift n.sqrt q a E hE F)

/-- The removed cube prefix is charged on the entire collection of exact
Dirichlet cells at once, using the multiplicity bound of two. -/
theorem dirichletPrefix_frozen_energy_le_full_add_prefix {n P : ℕ} (hP : P ≤ n.sqrt)
    (E : Set ℝ) (hE : E ⊆ Set.Icc 0 1) :
    dirichletPrefixEnergy n P E (frozenCubePrimeLogSeries n) ≤
      2 * dirichletPrefixEnergy n P E (fullPrimeLogSeries n) +
        4 * ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 := by
  let F := fullPrimeLogSeries n
  let S := cubePrefixPrimeLogSeries n
  have hF : Continuous F := by unfold F fullPrimeLogSeries primeSeriesPhase; fun_prop
  have hS : Continuous S := by unfold S cubePrefixPrimeLogSeries primeSeriesPhase; fun_prop
  have hSInt : IntegrableOn (fun t => ‖S t‖^2) (Set.Icc (0 : ℝ) 1) volume :=
    (hS.norm.pow 2).integrableOn_Icc
  have hpref : dirichletPrefixEnergy n P E S ≤
      2 * (((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2) := by
    unfold dirichletPrefixEnergy
    have hCopy := dirichletCell_energy_sum_le_two (M := n.sqrt) (centers P)
      (fun i hi => by
        obtain ⟨hq, hqP, ha, hc⟩ := mem_centers.mp hi
        exact ⟨hq, hqP.trans hP, ha, hc⟩)
      E (fun _ => sq_nonneg _) (hSInt.mono_set hE)
    exact hCopy.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set hSInt (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hE)).trans (cubePrefixPrimeLogSeries_energy_le n))
      (by norm_num))
  have hsplit (i : ℕ × ℕ) :
      (∫ t in E ∩ dirichletCell n.sqrt i, ‖F t - S t‖^2) ≤
        2 * (∫ t in E ∩ dirichletCell n.sqrt i, ‖F t‖^2) +
        2 * (∫ t in E ∩ dirichletCell n.sqrt i, ‖S t‖^2) := by
    let A := E ∩ dirichletCell n.sqrt i
    have hSub : A ⊆ Set.Icc 0 1 := Set.inter_subset_left.trans hE
    have hiF : IntegrableOn (fun t => ‖F t‖^2) A volume :=
      (hF.norm.pow 2).integrableOn_Icc.mono_set hSub
    have hiS : IntegrableOn (fun t => ‖S t‖^2) A volume := hSInt.mono_set hSub
    have hiDiff : IntegrableOn (fun t => ‖F t - S t‖^2) A volume :=
      ((hF.sub hS).norm.pow 2).integrableOn_Icc.mono_set hSub
    have hiAdd : IntegrableOn (fun t => 2 * ‖F t‖^2 + 2 * ‖S t‖^2) A volume := by
      change Integrable ((fun t => 2 * ‖F t‖^2) + (fun t => 2 * ‖S t‖^2)) (volume.restrict A)
      exact (hiF.const_mul 2).add (hiS.const_mul 2)
    calc
      _ ≤ ∫ t in A, (2 * ‖F t‖^2 + 2 * ‖S t‖^2) := by
        apply setIntegral_mono hiDiff hiAdd
        intro t
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F t) (S t)) 2).trans ?_
        nlinarith only [sq_nonneg (‖F t‖ - ‖S t‖)]
      _ = _ := by rw [integral_add (hiF.const_mul 2) (hiS.const_mul 2),
        integral_const_mul, integral_const_mul]
  calc
    _ ≤ 2 * dirichletPrefixEnergy n P E F + 2 * dirichletPrefixEnergy n P E S := by
      unfold dirichletPrefixEnergy frozenCubePrimeLogSeries
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum (fun i _ => hsplit i)
    _ ≤ _ := by
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hpref (by norm_num)).trans_eq ?_)
      ring

private noncomputable def rawModel (n q : ℕ) (β : ℝ) : ℂ :=
  shiftedRamanujanModel (range (n + 1)) q β

private noncomputable def rawResidual (n q a : ℕ) (β : ℝ) : ℂ :=
  fullPrimeLogSeries n ((a : ℝ) / q + β) - rawModel n q β

private theorem rawModel_eq (n q : ℕ) (β : ℝ) :
    rawModel n q β = nearRootRationalModel n q β := rfl

private theorem exactDirichletRadius_le_common {n q : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδn : ((n.sqrt + 1 : ℕ) : ℝ) / n ≤ δ) :
    exactDirichletRadius n.sqrt q ≤ δ := by
  by_cases hq : q = 0
  · simpa only [hq, exactDirichletRadius, Nat.cast_zero, mul_zero, div_zero] using hδ
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (by omega)
  exact (exactDirichletRadius_le_arc hn (by omega)).trans <|
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn)
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hq₁)).trans hδn

private theorem residual_selected_le_common {n q : ℕ} (hq : 0 < q)
    (E : Set ℝ) (hE : MeasurableSet E) {δ : ℝ} (hρδ : exactDirichletRadius n.sqrt q ≤ δ) :
    selectedShiftedArcEnergy (tailNumerators q) q (cellMask E)
      (exactDirichletRadius n.sqrt q) (rawResidual n q) ≤
      2 * denominatorSpectrumError n q δ := by
  letI : NeZero q := ⟨hq.ne'⟩
  let ρ := exactDirichletRadius n.sqrt q
  let G (a : ZMod q) (β : ℝ) :=
    ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
  let B (a : ZMod q) := ∫ β in (-δ)..δ, G a β
  have hρ : 0 ≤ ρ := exactDirichletRadius_nonneg _ _
  have hδ : 0 ≤ δ := hρ.trans hρδ
  have hB (a : ZMod q) : 0 ≤ B a :=
    intervalIntegral.integral_nonneg_of_forall (neg_le_self hδ) (fun _ => sq_nonneg _)
  have hTerm (a : ℕ) (ha : a ∈ tailNumerators q) :
      (∫ β in (-ρ)..ρ, cellMask E ((a : ℝ) / q + β) * ‖rawResidual n q a β‖^2) ≤
        B (a : ZMod q) := by
    have hCop := (mem_filter.mp ha).2
    have hEq (β : ℝ) : ‖rawResidual n q a β‖^2 = G (a : ZMod q) β := by
      have hKernel : GoldbachGRHKernel.kernel n β = sharpUnitExpSum n β := by
        rw [GoldbachGRHKernel.kernel_eq_sum]
        rfl
      unfold G
      rw [GoldbachGRHAnalytic.shifted_error_eq,
        GoldbachGRHWindow.additiveModel_eq_moebius _ ((ZMod.isUnit_iff_coprime a q).mpr hCop),
        hKernel, rawResidual, rawModel_eq]
      rfl
    have hCont : Continuous (G (a : ZMod q)) := by
      unfold G GoldbachWindow.poly GoldbachFourthMoment.phase
      fun_prop
    have hWeight : Measurable (fun β => cellMask E ((a : ℝ) / q + β)) :=
      (measurable_const.indicator hE).comp (measurable_const.add measurable_id)
    have hPoint (β : ℝ) :
        cellMask E ((a : ℝ) / q + β) * G (a : ZMod q) β ≤ G (a : ZMod q) β :=
      mul_le_of_le_one_left (sq_nonneg _) (cellMask_le_one E _)
    have hInt : IntervalIntegrable (fun β => cellMask E ((a : ℝ) / q + β) * G (a : ZMod q) β)
        volume (-ρ) ρ := by
      apply (hCont.intervalIntegrable _ _).mono_fun' (hWeight.mul hCont.measurable).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun β => by
        change ‖cellMask E ((a : ℝ) / q + β) * G (a : ZMod q) β‖ ≤ G (a : ZMod q) β
        have hG0 : 0 ≤ G (a : ZMod q) β := sq_nonneg _
        rw [Real.norm_of_nonneg (mul_nonneg (cellMask_nonneg E _) hG0)]
        exact hPoint β
    simp_rw [hEq]
    exact (intervalIntegral.integral_mono (neg_le_self hρ) hInt
      (hCont.intervalIntegrable _ _) hPoint).trans <|
      intervalIntegral.integral_mono_interval (neg_le_neg hρδ) (neg_le_self hρ) hρδ
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hCont.intervalIntegrable _ _)
  calc
    _ ≤ ∑ a ∈ tailNumerators q, B (a : ZMod q) := sum_le_sum hTerm
    _ ≤ 2 * (∑ a : ZMod q, B a) := sum_numerators_le_real q B hB
    _ = _ := by rw [denominatorSpectrumError, dite_eq_right hq.ne']

private theorem tailNumerators_card_le (q : ℕ) (hq : 0 < q) :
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
    · rw [card_insert_of_notMem (fun h =>
        (Nat.lt_irrefl q) (mem_range.mp (mem_filter.mp h).1)), hEq]
    · rw [hEq]
      omega
  exact_mod_cast (show (tailNumerators q).card ≤ 2 * q.totient by omega)

private theorem smallModel_selected_le {n q W : ℕ} (hn : 0 < n)
    (hq : 0 < q) (hW : 0 < W) (hqW : q ≤ W) (hWH : W ≤ n.sqrt + 1)
    (hHalf : radius n (n.sqrt + 1) q ≤ 1 / 2) (E : Set ℝ) (hE : MeasurableSet E)
    (hCut : ∀ t ∈ E, t ∉ cap n W W) :
    selectedShiftedArcEnergy (tailNumerators q) q (cellMask E)
      (exactDirichletRadius n.sqrt q) (fun _ => rawModel n q) ≤
        ((n : ℝ) / W) * ((q : ℝ) / q.totient) := by
  let b := radius n W q
  let K := (1 / (q.totient : ℝ)) ^ 2 / (2 * b)
  have hb : 0 < b := by unfold b radius; positivity
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hb.le)
  have hCell (a : ℕ) (ha : a ∈ tailNumerators q) :
      (∫ β in -(exactDirichletRadius n.sqrt q)..exactDirichletRadius n.sqrt q,
        cellMask E ((a : ℝ) / q + β) * ‖rawModel n q β‖^2) ≤ K := by
    let M (t : ℝ) := nearRootRationalModel n q (t - center (q, a))
    let A := arc n (n.sqrt + 1) (q, a)
    let B := arc n W (q, a)
    have hM : Continuous M := by
      unfold M nearRootRationalModel sharpUnitExpSum center
      fun_prop
    have hS : E ∩ dirichletCell n.sqrt (q, a) ⊆ A \ B := by
      intro t ht
      have haQ : a ≤ q := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)
      have hCop := (mem_filter.mp ha).2
      have htR : |t - center (q, a)| ≤ exactDirichletRadius n.sqrt q := ht.2
      refine ⟨htR.trans (exactDirichletRadius_le_arc hn hq), ?_⟩
      intro htB
      exact hCut t ht.1 (mem_cap.mpr ⟨(q,a),
        mem_centers.mpr ⟨hq, hqW, haQ, hCop⟩, htB⟩)
    have hInt : IntegrableOn (fun t => ‖M t‖^2) (A \ B) volume := by
      apply IntegrableOn.mono_set _ Set.sdiff_subset
      unfold A
      rw [arc_eq_Icc]
      exact (hM.norm.pow 2).integrableOn_Icc
    have hShift := dirichletCell_energy_shift n.sqrt q a E hE M
    have hMeq (β : ℝ) : M ((a : ℝ) / q + β) = rawModel n q β := by
      unfold M center
      change nearRootRationalModel n q ((a : ℝ) / q + β - (a : ℝ) / q) = _
      rw [add_sub_cancel_left, rawModel_eq]
    simp_rw [hMeq] at hShift
    rw [← hShift]
    exact (setIntegral_mono_set hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hS)).trans
      (smallDenominator_model_tail_sq (i := (q,a)) hWH hq hb hHalf)
  calc
    _ ≤ ∑ a ∈ tailNumerators q, K := sum_le_sum hCell
    _ = (tailNumerators q).card * K := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (q.totient : ℝ)) * K :=
      mul_le_mul_of_nonneg_right (tailNumerators_card_le q hq) hK
    _ = _ := by
      dsimp only [K,b,radius]
      field_simp [Nat.cast_ne_zero.mpr hn.ne', Nat.cast_ne_zero.mpr hq.ne',
        Nat.cast_ne_zero.mpr hW.ne', hφ.ne']

private theorem tailNumerators_eq_range_of_one_lt {q : ℕ} (hq : 1 < q) :
    tailNumerators q = (range q).filter (fun a => a.Coprime q) := by
  have hnot : ¬q.Coprime q := by simpa using hq.ne'
  rw [tailNumerators, range_add_one, filter_insert, ite_eq_right hnot]

/-- The residual and both model ranges for the complete prime-logarithmic
polynomial over all exact Dirichlet cells at small denominators. -/
theorem dirichletPrefix_full_energy_le :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {n Q P W : ℕ},
      0 < n → 2^49 ≤ Q → Q ≤ P → Q ≤ W → W ≤ n.sqrt + 1 → P ≤ n →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1/2 → ((n.sqrt + 1 : ℕ) : ℝ)/n ≤ δ →
      ∀ E : Set ℝ, MeasurableSet E →
      (∀ t ∈ E, t ∉ cap n W W) →
      (∀ t ∈ E, (length n : ℝ)/2 < packet (length n) t) →
      dirichletPrefixEnergy n P E (fullPrimeLogSeries n) ≤
        4 * totalSpectrumError n P δ + 2 * D * n * Q / W +
          2 * C * ((n : ℝ) + 1) * (Q : ℝ)^(-(1/24000):ℝ) := by
  obtain ⟨C,hC,hTail⟩ := shifted_ramanujan_model_tail_le
  obtain ⟨D,hD,hRatio⟩ := sum_totientRatio_le_linear
  refine ⟨C,D,hC,hD,?_⟩
  intro n Q P W hn hQ hQP hQW hWH hP δ hδ hHalf hWidth E hE hCut hHigh
  let ρ (q : ℕ) := exactDirichletRadius n.sqrt q
  let w := cellMask E
  let modelEnergy (q : ℕ) :=
    selectedShiftedArcEnergy (tailNumerators q) q w (ρ q) (fun _ => rawModel n q)
  have hρ (q : ℕ) : 0 ≤ ρ q := exactDirichletRadius_nonneg _ _
  have hρδ (q : ℕ) : ρ q ≤ δ := exactDirichletRadius_le_common hn hδ hWidth
  have hw : Measurable w := measurable_const.indicator hE
  have hw₀ : ∀ t, 0 ≤ w t := cellMask_nonneg E
  have hw₁ : ∀ t, w t ≤ 1 := cellMask_le_one E
  have hWeak (t : ℝ) (ht : packet (length n) t ≤ (length n : ℝ)/2-2) : w t ≤ 0 := by
    have htE : t ∉ E := fun h => by linarith only [hHigh t h, ht]
    simp only [w, cellMask, Set.indicator_of_notMem htE, le_rfl]
  have hRaw (q : ℕ) (hq : q ∈ Icc 1 P) :
      selectedShiftedArcEnergy (tailNumerators q) q w (ρ q)
        (fun a β => fullPrimeLogSeries n ((a : ℝ) / q + β)) ≤
        4 * denominatorSpectrumError n q δ + 2 * modelEnergy q := by
    have hq₁ := (mem_Icc.mp hq).1
    have hM (a : ℕ) : Continuous ((fun _ => rawModel n q : ℕ → ℝ → ℂ) a) := by
      unfold rawModel shiftedRamanujanModel ramanujanPhaseSum
      fun_prop
    have hR (a : ℕ) : Continuous (rawResidual n q a) := by
      unfold rawResidual fullPrimeLogSeries primeSeriesPhase rawModel shiftedRamanujanModel ramanujanPhaseSum
      fun_prop
    have hAdd := selected_shifted_arc_energy_add_le (tailNumerators q) q w hw hw₀ hw₁
      (hρ q) (by norm_num : 0 < (1 : ℝ)) (rawResidual n q) (fun _ => rawModel n q) hR hM
    have hEq : (fun a β => rawResidual n q a β + rawModel n q β) =
        (fun (a : ℕ) β => fullPrimeLogSeries n ((a : ℝ) / q + β)) :=
      funext fun a => funext fun β => sub_add_cancel _ _
    rw [hEq] at hAdd
    norm_num at hAdd
    exact hAdd.trans (add_le_add
      ((mul_le_mul_of_nonneg_left (residual_selected_le_common hq₁ E hE (hρδ q))
        (by norm_num : 0 ≤ (2 : ℝ))).trans_eq (by ring)) le_rfl)
  have hSmall : (∑ q ∈ Icc 1 Q, modelEnergy q) ≤ D * n * Q / W := by
    have hEach (q : ℕ) (hq : q ∈ Icc 1 Q) :
        modelEnergy q ≤ ((n : ℝ)/W)*((q : ℝ)/q.totient) := by
      obtain ⟨hq₁,hqQ⟩ := mem_Icc.mp hq
      have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq₁
      have hArc : radius n (n.sqrt + 1) q ≤ 1/2 :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn)
          (le_mul_of_one_le_left (Nat.cast_nonneg _) hqR)).trans (hWidth.trans hHalf)
      exact smallModel_selected_le hn hq₁ (by omega) (hqQ.trans hQW) hWH hArc E hE hCut
    calc
      _ ≤ ∑ q ∈ Icc 1 Q, ((n : ℝ)/W)*((q : ℝ)/q.totient) := sum_le_sum hEach
      _ = ((n : ℝ)/W)*(∑ q ∈ Icc 1 Q, (q : ℝ)/q.totient) := by rw [mul_sum]
      _ ≤ ((n : ℝ)/W)*(D*Q) := mul_le_mul_of_nonneg_left (hRatio Q) (by positivity)
      _ = _ := by ring
  have hLarge : (∑ q ∈ Ioc Q P, modelEnergy q) ≤
      C * ((n : ℝ) + 1) * (Q : ℝ)^(-(1/24000):ℝ) := by
    let A (q : ℕ) := (range q).filter (fun a => a.Coprime q)
    have hModel (q : ℕ) (hq : q ∈ Ioc Q P) :
        modelEnergy q = shiftedRamanujanModelArcEnergy (range (n+1)) (A q) q w (ρ q) := by
      unfold modelEnergy
      rw [tailNumerators_eq_range_of_one_lt (by have := (mem_Ioc.mp hq).1; omega)]
      exact selected_shifted_arc_energy_model_eq (range (n+1)) (A q) q w hw hw₀ hw₁ (ρ q)
    apply le_of_eq_of_le (sum_congr rfl hModel)
    exact hTail hQ hP (range (n+1)) (Subset.refl _) A (fun q => filter_subset _ _)
      w hw hw₀ hw₁ hWeak ρ hρ (fun q => (hρδ q).trans hHalf)
  have hSplit : (∑ q ∈ Icc 1 P, modelEnergy q) =
      (∑ q ∈ Icc 1 Q, modelEnergy q) + ∑ q ∈ Ioc Q P, modelEnergy q := by
    have hD : Disjoint (Icc 1 Q) (Ioc Q P) := Finset.disjoint_left.mpr (by
      intro q hq hq'
      exact (not_lt_of_ge (mem_Icc.mp hq).2) (mem_Ioc.mp hq').1)
    rw [← sum_union hD]
    congr 1
    ext q
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  rw [dirichletPrefixEnergy_eq_selected n P E hE]
  calc
    _ ≤ ∑ q ∈ Icc 1 P, (4 * denominatorSpectrumError n q δ + 2 * modelEnergy q) :=
      sum_le_sum hRaw
    _ = 4 * totalSpectrumError n P δ +
        2 * ((∑ q ∈ Icc 1 Q, modelEnergy q) + ∑ q ∈ Ioc Q P, modelEnergy q) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hSplit]
      rfl
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hSmall hLarge) (by norm_num : 0 ≤ (2 : ℝ))
      exact (add_le_add le_rfl h).trans_eq (by ring)

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.dirichletPrefix_frozen_energy_le_full_add_prefix
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.dirichletPrefix_full_energy_le
