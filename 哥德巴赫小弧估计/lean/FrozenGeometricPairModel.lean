import FrozenGeometricTest
import FrozenCircleModelSmall
import GuardedModelCircleTail

open Filter Finset MeasureTheory
open scoped Interval Topology

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (packet length)

private theorem geometricModelRow_cont (B q : ℕ) :
    Continuous (fun t : ℝ => ∑ a ∈ reducedNumerators q,
      flatIntervalEnergy B (t-(a:ℝ)/q)) :=
  continuous_finsetSum _ fun _ _ => (flatIntervalEnergy_continuous B).comp
    (continuous_id.sub continuous_const)

private theorem geometricModelBand_cont (B S Q : ℕ) :
    Continuous (pairModelBandEnergy B S Q) :=
  continuous_finsetSum _ fun q _ => continuous_const.mul (geometricModelRow_cont B q)

private theorem geometricModelTrunc_cont (B S : ℕ) :
    Continuous (truncatedPairModelEnergy B S) :=
  continuous_finsetSum _ fun q _ => continuous_const.mul (geometricModelRow_cont B q)

private theorem geometricModelBand_nonneg (B S Q : ℕ) (t : ℝ) :
    0 ≤ pairModelBandEnergy B S Q t :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Fixed denominators see uniformly separated phases, including the period endpoints. -/
theorem eventually_geometricSmallModel_le (S : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ,
      (∫ t in frozenTrimmedGeometricTest n, truncatedPairModelEnergy B S t) ≤ ε*(n:ℝ) := by
  let A : ℝ := 4*((S:ℝ)+1)^4
  have hA : 0 < A := by dsimp [A]; positivity
  have hDecay := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hQS : ∀ᶠ n : ℕ in atTop, S ≤ cutoff n :=
    UnconditionalSmallDenominatorTail.frozenQ_tendsto_atTop.eventually_ge_atTop S
  filter_upwards [eventually_frozenTrimmedGeometricTest_measure_le,hQS,
    eventually_ge_atTop (1:ℕ),hDecay.eventually_lt_const (div_pos hε hA)] with n hVol hS hn hTiny
  intro B
  let U := frozenTrimmedGeometricTest n
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hf : 1 ≤ ⌊(n:ℝ)^(1/20:ℝ)⌋₊ := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hWide : n.sqrt+1 ≤ 3*⌊(n:ℝ)^(1/20:ℝ)⌋₊*(n.sqrt+1)+3*cutoff n := by
    have hh := Nat.le_mul_of_pos_left (n.sqrt+1) (show 0 < 3*⌊(n:ℝ)^(1/20:ℝ)⌋₊ by omega)
    omega
  have hSq : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hRoot : (n.sqrt:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (Nat.sqrt_le_self n)
  have hA' : 4*(S:ℝ)^4 ≤ A := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 4
  have hBound (t : ℝ) (ht : t ∈ U) : truncatedPairModelEnergy B S t ≤ (n:ℝ)*A := by
    calc
      _ ≤ (((n.sqrt:ℝ)+1)^2)*(S:ℝ)^4 := circleModel_trunc_le_exterior hn hWide
        (frozenTrimmedGeometricTest_subset_Icc n ht) (frozenTrimmedGeometricTest_not_mem_wide_cap ht) hS B
      _ ≤ (4*(n:ℝ))*(S:ℝ)^4 := mul_le_mul_of_nonneg_right (by nlinarith only [hSq,hRoot,hn1]) (by positivity)
      _ = (n:ℝ)*(4*(S:ℝ)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg _)
  have hU := frozenTrimmedGeometricTest_subset_Icc n
  have hFinite : volume U ≠ ⊤ := measure_ne_top_of_subset hU measure_Icc_lt_top.ne
  calc
    _ ≤ ∫ _t in U, (n:ℝ)*A := setIntegral_mono_on
      ((geometricModelTrunc_cont B S).integrableOn_Icc.mono_set hU)
      (integrableOn_const hFinite) (measurable_frozenTrimmedGeometricTest n) hBound
    _ = (n:ℝ)*(volume.real U*A) := by rw [setIntegral_const,smul_eq_mul]; ring
    _ ≤ (n:ℝ)*ε := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hA).mp (hVol.trans (le_of_lt hTiny))) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

/-- On the trimmed geometric test the whole model band up to n has sublinear energy,
uniformly for intervals of at most n+1 terms. The moving-denominator input is
periodic circle-tail theorem from GuardedModelCircleTail. -/
theorem eventually_geometricFullModel_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, B ≤ n+1 →
      (∫ t in frozenTrimmedGeometricTest n, truncatedPairModelEnergy B n t) ≤ ε*(n:ℝ) := by
  obtain ⟨C,hC,hTail⟩ := pairModelCircleTail_le
  have hDecay := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/24000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨S,hS,hTailFactor⟩ := ((eventually_ge_atTop (2^49:ℕ)).and
    (hDecay.eventually_lt_const (show 0 < ε/(4*C) by positivity))).exists
  filter_upwards [eventually_geometricSmallModel_le S (half_pos hε), eventually_ge_atTop S,
    eventually_ge_atTop (1:ℕ)] with n hSmall hnS hn
  intro B hB
  let U := frozenTrimmedGeometricTest n
  let D := {t : ℝ | (length n:ℝ)/2 < packet (length n) t}
  let E := Set.Icc (0:ℝ) 1 ∩ D
  let w := D.indicator (fun _ : ℝ => (1:ℝ))
  have hD : MeasurableSet D := (isOpen_lt continuous_const
    (show Continuous (packet (length n)) by unfold packet; fun_prop)).measurableSet
  have hW0 (t : ℝ) : 0 ≤ w t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hW1 (t : ℝ) : w t ≤ 1 := by by_cases ht : t ∈ D <;> simp [w,ht]
  have hPer : Function.Periodic w 1 := by
    intro t
    have he := packet_add_int (length n) t 1
    simp only [Int.cast_one] at he
    simp only [w,D,Set.indicator,Set.mem_ofPred_eq,he]
  have hLow (t : ℝ) (ht : packet (length n) t ≤ (length n:ℝ)/2-2) : w t ≤ 0 := by
    have h : t ∉ D := by change ¬ ((length n:ℝ)/2 < packet (length n) t); linarith
    simp [w,h]
  have hBand := hTail hS (le_refl n) hB w (measurable_const.indicator hD) hW0 hW1 hPer hLow
  have hID : (∫ t in E, pairModelBandEnergy B S n t) =
      ∫ t in (0:ℝ)..1, w t*pairModelBandEnergy B S n t := by
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    change (∫ t in Set.Icc (0:ℝ) 1 ∩ D, _) = _
    rw [← setIntegral_indicator hD]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ D <;> simp [w,ht]
  have hU := frozenTrimmedGeometricTest_subset_Icc n
  have hUE : U ⊆ E := fun t ht => ⟨hU ht, frozenTrimmedGeometricTest_half_packet ht⟩
  have hCont := geometricModelBand_cont B S n
  have hDom := setIntegral_mono_set (μ := volume)
    (hCont.integrableOn_Icc.mono_set (show E ⊆ Set.Icc 0 1 from Set.inter_subset_left))
    (Eventually.of_forall (geometricModelBand_nonneg B S n)) (Eventually.of_forall hUE)
  rw [hID] at hDom
  have hFac : 4*C*(S:ℝ)^(-(1/24000):ℝ) ≤ ε := by
    have hh := (lt_div_iff₀ (show 0 < 4*C by positivity)).mp hTailFactor
    change (S:ℝ)^(-(1/24000):ℝ)*(4*C) < ε at hh
    linarith only [hh]
  have hN : (n:ℝ)+1 ≤ 2*n := by linarith only [(Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n)]
  have hPay : C*((n:ℝ)+1)*(S:ℝ)^(-(1/24000):ℝ) ≤ ε/2*n := by
    calc
      _ ≤ C*(2*(n:ℝ))*(S:ℝ)^(-(1/24000):ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC.le) (by positivity)
      _ = ((4*C*(S:ℝ)^(-(1/24000):ℝ))/2)*n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hFac]) (Nat.cast_nonneg _)
  calc
    _ = ∫ t in U, truncatedPairModelEnergy B S t + pairModelBandEnergy B S n t := by
      apply setIntegral_congr_fun (measurable_frozenTrimmedGeometricTest n)
      intro t _
      exact (truncatedPairModelEnergy_add_band B hnS t).symm
    _ = (∫ t in U, truncatedPairModelEnergy B S t) + ∫ t in U, pairModelBandEnergy B S n t :=
      integral_add ((geometricModelTrunc_cont B S).integrableOn_Icc.mono_set hU)
        (hCont.integrableOn_Icc.mono_set hU)
    _ ≤ _ := by linarith only [hSmall B,hDom.trans (hBand.trans hPay)]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_geometricSmallModel_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_geometricFullModel_le
