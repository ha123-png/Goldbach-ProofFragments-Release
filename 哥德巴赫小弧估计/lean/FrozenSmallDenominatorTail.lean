import SmallDenominatorTail
import TotientRatioAverage
import SpectrumUnderGRH
import CubePrefixPrimeEnergy

open Filter Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open GoldbachGRHArcs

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

/-- Bound the full prime spectrum on the union of small-denominator shells
using the official variance input. The arcs need not be disjoint. -/
theorem smallDenominatorTail_fullPrime_sq_of_arcEnergy {C D : ℝ}
    (hVar : ReducedUnitArcEnergyInput C)
    (hD : ∀ Q : ℕ, (∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient) ≤ D * Q)
    {n Q H W : ℕ} (hn : 2 ≤ n) (hQ : 0 < Q) (hQW : Q ≤ W)
    (hWH : W ≤ H) (hH : 24 * H ≤ n) :
    (∫ t in smallDenominatorTail n Q H W, ‖fullPrimeLogSeries n t‖ ^ 2) ≤
      2 * C * H * Q * (1 + Real.log (n : ℝ)) ^ 4 + 2 * D * n * Q / W := by
  classical
  let J := (Icc 1 Q).sigma tailNumerators
  let A (i : (q : ℕ) × ℕ) := arc n H (i.1, i.2) \ arc n W (i.1, i.2)
  let f (t : ℝ) := ‖fullPrimeLogSeries n t‖ ^ 2
  have hf : Continuous f := by
    unfold f fullPrimeLogSeries primeSeriesPhase
    fun_prop
  have hIE : IntegrableOn f (smallDenominatorTail n Q H W) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.inter_subset_left
  have hCover (t : ℝ) (ht : t ∈ smallDenominatorTail n Q H W) :
      ∃ i ∈ J, t ∈ A i := by
    obtain ⟨⟨q, a⟩, hi, htA⟩ := mem_cap.mp ht.2.1
    obtain ⟨hq1, hqQ, ha, hcop⟩ := mem_centers.mp hi
    refine ⟨⟨q, a⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq1, hqQ⟩, ?_⟩, htA, ?_⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha), hcop⟩
    · exact fun htW => ht.2.2 (mem_cap.mpr
        ⟨(q, a), mem_centers.mpr ⟨hq1, hqQ.trans hQW, ha, hcop⟩, htW⟩)
  have hCoverBound := setIntegral_le_sum_of_cover J (fun t => sq_nonneg _)
    (measurable_smallDenominatorTail n Q H W)
    (fun i _ => (measurable_arc n H (i.1, i.2)).diff (measurable_arc n W (i.1, i.2)))
    hIE (fun i _ => by
      apply IntegrableOn.mono_set _ Set.sdiff_subset
      rw [arc_eq_Icc]
      exact hf.continuousOn.integrableOn_Icc)
    hCover
  have hPer (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ a ∈ tailNumerators q, ∫ t in A ⟨q, a⟩, f t) ≤
        2 * (C * (1 + Real.log (n : ℝ)) ^ 4 * (H : ℝ)) +
          2 * ((n : ℝ) / W) * ((q : ℝ) / q.totient) := by
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hHR : (24 : ℝ) * H ≤ n := by exact_mod_cast hH
    have hqH : (q : ℝ) ≤ H := by exact_mod_cast hqQ.trans (hQW.trans hWH)
    have hRadiusSmall : radius n H q ≤ 1 / 24 := by
      apply (div_le_iff₀ (mul_pos (zero_lt_one.trans_le hqR) hnR)).mpr
      have hm := le_mul_of_one_le_left hnR.le hqR
      linarith only [hHR, hm]
    have hRadiusLarge : 1 ≤ ((n : ℝ) + 1) * radius n H q := by
      have hd : 0 < (q : ℝ) * n := mul_pos (zero_lt_one.trans_le hqR) hnR
      rw [radius, ← mul_div_assoc, le_div_iff₀ hd, one_mul]
      calc
        _ ≤ (H : ℝ) * n := mul_le_mul_of_nonneg_right hqH hnR.le
        _ = (n : ℝ) * H := mul_comm _ _
        _ ≤ ((n : ℝ) + 1) * H := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg H)
    have hRadiusPos : 0 < radius n H q := by
      exact div_pos (Nat.cast_pos.mpr (hQ.trans_le (hQW.trans hWH)))
        (mul_pos (zero_lt_one.trans_le hqR) hnR)
    have hBudget := hVar n q H hn hq1 (by omega) hRadiusPos hRadiusSmall hRadiusLarge
    exact (smallDenominator_prime_tail_sq (by omega) hq1 (hQ.trans_le hQW) hWH
      (hRadiusSmall.trans (by norm_num))).trans
      (add_le_add (mul_le_mul_of_nonneg_left hBudget (by norm_num)) le_rfl)
  calc
    _ ≤ ∑ i ∈ J, ∫ t in A i, f t := hCoverBound
    _ ≤ ∑ q ∈ Icc 1 Q,
        (2 * (C * (1 + Real.log (n : ℝ)) ^ 4 * (H : ℝ)) +
          2 * ((n : ℝ) / W) * ((q : ℝ) / q.totient)) := by
      rw [show J = (Icc 1 Q).sigma tailNumerators from rfl, sum_sigma]
      exact sum_le_sum hPer
    _ = (Q : ℝ) * (2 * (C * (1 + Real.log (n : ℝ)) ^ 4 * (H : ℝ))) +
        (2 * ((n : ℝ) / W)) * ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← mul_sum]
    _ ≤ (Q : ℝ) * (2 * (C * (1 + Real.log (n : ℝ)) ^ 4 * (H : ℝ))) +
        (2 * ((n : ℝ) / W)) * (D * Q) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hD Q) (by positivity))
    _ = _ := by ring

/-- GRH energy on the small-denominator tails with the frozen inner height Q².
The variance is charged at the outer height, and the cut-off prime prefix is
paid just once on the full unit interval. -/
theorem frozenCubePrimeLogSeries_smallDenominatorTail_grh (hGRH : Goldbach.GRH) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n Q H : ℕ, 2 ≤ n → 0 < Q →
      Q ^ 2 ≤ H → 24 * H ≤ n → (H : ℝ) ≤ 2 * Real.sqrt n →
      (∫ t in smallDenominatorTail n Q H (Q ^ 2), ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
        A * Real.sqrt n * Q * (1 + Real.log (n : ℝ)) ^ 4 +
          B * (n : ℝ) / Q + 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 1) *
            (1 + Real.log (n : ℝ)) ^ 2 := by
  let _ : Fact Goldbach.GRH := ⟨hGRH⟩
  obtain ⟨C, hC, hOfficial⟩ := SpectrumUnderGRH.per_denominator_energy_l2
  obtain ⟨D, hD, hRatio⟩ := sum_totientRatio_le_linear
  have hVar := reducedUnitArcEnergyInput_of_official_spectrum hC.le hOfficial
  refine ⟨16 * C, 4 * D, by positivity, by positivity, ?_⟩
  intro n Q H hn hQ hQH hH hS
  let E := smallDenominatorTail n Q H (Q ^ 2)
  let F := fullPrimeLogSeries n
  let P := cubePrefixPrimeLogSeries n
  let L := 1 + Real.log (n : ℝ)
  have hE : E ⊆ Set.Icc 0 1 := Set.inter_subset_left
  have hF : Continuous F := by
    unfold F fullPrimeLogSeries primeSeriesPhase
    fun_prop
  have hP : Continuous P := by
    unfold P cubePrefixPrimeLogSeries primeSeriesPhase
    fun_prop
  have hFI : IntegrableOn (fun t => ‖F t‖ ^ 2) E volume :=
    (hF.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE
  have hPI : IntegrableOn (fun t => ‖P t‖ ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (hP.norm.pow 2).continuousOn.integrableOn_Icc
  have hTI : IntegrableOn (fun t => ‖F t - P t‖ ^ 2) E volume :=
    ((hF.sub hP).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE
  have hSumI : IntegrableOn (fun t => 2 * ‖F t‖ ^ 2 + 2 * ‖P t‖ ^ 2) E volume := by
    change Integrable ((fun t => 2 * ‖F t‖ ^ 2) + (fun t => 2 * ‖P t‖ ^ 2)) (volume.restrict E)
    exact (hFI.const_mul 2).add ((hPI.mono_set hE).const_mul 2)
  have hPoint (t : ℝ) : ‖F t - P t‖ ^ 2 ≤ 2 * ‖F t‖ ^ 2 + 2 * ‖P t‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F t) (P t)) 2).trans ?_
    nlinarith only [sq_nonneg (‖F t‖ - ‖P t‖)]
  have hFull : (∫ t in E, ‖F t‖ ^ 2) ≤
      2 * (2 * C) * H * Q * L ^ 4 + 2 * D * n * Q / ((Q ^ 2 : ℕ) : ℝ) :=
    smallDenominatorTail_fullPrime_sq_of_arcEnergy hVar hRatio hn hQ
      (by simpa only [pow_two] using Nat.le_mul_self Q) hQH hH
  have hPref : (∫ t in E, ‖P t‖ ^ 2) ≤ ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * L ^ 2 :=
    (setIntegral_mono_set hPI (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hE)).trans (cubePrefixPrimeLogSeries_energy_le n)
  have hHvariance : 2 * (2 * C) * (H : ℝ) * Q * L ^ 4 ≤
      8 * C * Real.sqrt n * Q * L ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hS (show 0 ≤ 4 * C * Q * L ^ 4 by positivity)
    convert h using 1 <;> ring
  have hModel : (2 * D) * (n : ℝ) * Q / ((Q ^ 2 : ℕ) : ℝ) = 2 * D * n / Q := by
    have hq : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    push_cast
    field_simp [hq.ne']
  calc
    _ ≤ ∫ t in E, (2 * ‖F t‖ ^ 2 + 2 * ‖P t‖ ^ 2) :=
      setIntegral_mono hTI hSumI hPoint
    _ = 2 * (∫ t in E, ‖F t‖ ^ 2) + 2 * (∫ t in E, ‖P t‖ ^ 2) := by
      rw [integral_add (hFI.const_mul 2) ((hPI.mono_set hE).const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (8 * C * Real.sqrt n * Q * L ^ 4 + 2 * D * n / Q) +
        2 * (((n : ℝ) ^ (1 / 3 : ℝ) + 1) * L ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hFull.trans (add_le_add hHvariance hModel.le))
        (by norm_num)) (mul_le_mul_of_nonneg_left hPref (by norm_num))
    _ = _ := by unfold L; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenCubePrimeLogSeries_smallDenominatorTail_grh
