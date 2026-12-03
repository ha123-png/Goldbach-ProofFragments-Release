import SharpGuardedHigherPeakTarget
import LongConductorExceptionalEnergy

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

noncomputable def regularLongDenominators (n : ℕ) : Finset ℕ :=
  (longDenominators n).filter (fun q => conductorRegular (conductorLogScale n) q)

noncomputable def guardedCofactorRemainder (n : ℕ) (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
    ∑ a ∈ reducedNumerators q,
      staticLongHighConductorWeight ((conductorRowCutoff (conductorLogScale n) q)^2)
        q (A q) a * ‖frozenCubePrimeLogSeries n ((a : ℝ)/q)‖^2

private noncomputable def regularShortEnergy (n : ℕ) (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
    ∑ a ∈ reducedNumerators q,
      staticLongShortConductorWeight ((conductorRowCutoff (conductorLogScale n) q)^2)
        q (A q) a * ‖frozenCubePrimeLogSeries n ((a : ℝ)/q)‖^2

private theorem regularCenteredEnergy_eq {n : ℕ} (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q) :
    staticPrimitiveSignedPrimePairs n (regularLongDenominators n) A =
      guardedCofactorRemainder n A + regularShortEnergy n A := by
  have hG (q : ℕ) (hq : q ∈ regularLongDenominators n) : 0 < q :=
    (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [staticPrimitiveSignedPrimePairs_eq_covariance _ A hG hA]
  unfold guardedCofactorRemainder regularShortEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [← mul_add]
  congr 1
  simp_rw [staticLongHighConductorWeight, sub_mul]
  rw [sum_sub_distrib, sub_add_cancel]

private theorem selectedEnergy_regular_add_irregular (n : ℕ) (A : ℕ → Finset ℕ) :
    staticPrimitiveSelectedEnergy n (longDenominators n) A =
      staticPrimitiveSelectedEnergy n (regularLongDenominators n) A +
        staticPrimitiveSelectedEnergy n
          ((longDenominators n).filter (fun q => ¬ conductorRegular (conductorLogScale n) q)) A := by
  unfold staticPrimitiveSelectedEnergy regularLongDenominators
  exact (sum_filter_add_sum_filter_not (longDenominators n)
    (fun q => conductorRegular (conductorLogScale n) q) _).symm

private theorem eventually_regularShortEnergy_abs_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ regularLongDenominators n, ∀ a ∈ A q,
        (length n : ℝ)/2-2 < packet (length n) ((a : ℝ)/q)) →
      |regularShortEnergy n A| ≤ ε * (n : ℝ) := by
  let C : ℝ := 2 * Real.log 4 + 1
  let D : ℝ := 24 * Real.exp 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_staticCompleteCenterEnergy_le, eventually_long_denominators_large,
    hLog.eventually_ge_atTop (D*C/ε)] with n hComplete hLong hGrow
  intro A hA
  let T := conductorLogScale n
  let G := regularLongDenominators n
  let δ : ℝ := D/(T : ℝ)^4
  let V (q a : ℕ) : ℝ := ‖frozenCubePrimeLogSeries n ((a : ℝ)/q)‖^2
  have hT : 2 ≤ T := by unfold T conductorLogScale; omega
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hTpos : 0 < (T : ℝ) := by linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hTL : 1 + Real.log (n : ℝ) ≤ (T : ℝ) := conductorLogScale_log_le n
  have hComplete' := hComplete G (fun q hq => by
    have hq' := (mem_filter.mp hq).1
    exact ⟨(hLong q hq').1, (mem_Ioc.mp hq').1, (hLong q hq').2.1⟩)
  have hBase : |regularShortEnergy n A| ≤
      δ * staticPrimitiveSelectedEnergy n G reducedNumerators := by
    unfold regularShortEnergy staticPrimitiveSelectedEnergy
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro q hq
    have hRow := (mem_filter.mp hq).1
    have hq0 : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hRow).1
    let _ : NeZero q := ⟨hq0.ne'⟩
    have hw : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
    rw [abs_mul, abs_of_nonneg hw, mul_left_comm δ]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro a _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ V q a from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (regular_shortConductorWeight_le (hLong q hRow).2.1 hT (mem_filter.mp hq).2
        (A q) (hA q hq) a) (sq_nonneg _)
  have hCut : D*C/(T : ℝ)^3 ≤ ε := by
    apply (div_le_iff₀ (pow_pos hTpos 3)).2
    have hg : D*C/ε ≤ (T : ℝ) := by
      exact hGrow.trans (le_add_of_nonneg_left zero_le_one |>.trans hTL)
    have hp : (T : ℝ) ≤ (T : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hTr (by decide : 1 ≤ 3)
    exact ((div_le_iff₀ hε).1 (hg.trans hp)).trans_eq (mul_comm _ _)
  calc
    _ ≤ δ * staticPrimitiveSelectedEnergy n G reducedNumerators := hBase
    _ ≤ δ * (C * n * (1 + Real.log n)) := mul_le_mul_of_nonneg_left hComplete' hδ
    _ ≤ δ * (C * n * (T : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hTL (by positivity)) hδ
    _ = (D*C/(T : ℝ)^3) * n := by dsimp [δ]; field_simp [hTpos.ne']
    _ ≤ ε * n := mul_le_mul_of_nonneg_right hCut (Nat.cast_nonneg _)

private theorem higherNumerators_subset_selected (n q : ℕ) :
    sharpGuardedHigherPeakNumerators n q ⊆ selectedNumerators n q := by
  classical
  intro a ha
  have hIntermediate := (mem_filter.mp ha).1
  have hGuarded := ((mem_intermediatePeakNumeratorsWithin n q a _).mp hIntermediate).1
  exact (mem_filter.mp hGuarded).1

private theorem eventually_mask_energy_le_guardedHigherSelected {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        staticPrimitiveSelectedEnergy n (longDenominators n) (sharpGuardedHigherPeakNumerators n) +
          ε * (n : ℝ) := by
  classical
  let e := ε/3
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [eventually_mask_energy_le_sharpGuardedCore he,
    eventually_sharpGuardedCore_energy_le_intermediate_selected he,
    eventually_static_center_energy_below_sharp_height_le he] with n hCore hCenter hLow
  let P (q a : ℕ) := higherPeakCenterHeight n <
    ‖frozenCubePrimeLogSeries n ((a : ℝ)/q)‖^2
  let A (q : ℕ) := (sharpGuardedIntermediateNumerators n q).filter (fun a => ¬ P q a)
  have hA (q : ℕ) : A q ⊆ selectedNumerators n q := by
    intro a ha
    have hGuarded := ((mem_intermediatePeakNumeratorsWithin n q a _).mp
      (mem_filter.mp ha).1).1
    exact (mem_filter.mp hGuarded).1
  have hDiscard := hLow A (fun q _ => hA q)
    (fun q _ a ha => le_of_not_gt (mem_filter.mp ha).2)
  have hSplit : staticPrimitiveSelectedEnergy n (longDenominators n)
        (sharpGuardedIntermediateNumerators n) =
      staticPrimitiveSelectedEnergy n (longDenominators n) (sharpGuardedHigherPeakNumerators n) +
        staticPrimitiveSelectedEnergy n (longDenominators n) A := by
    unfold staticPrimitiveSelectedEnergy
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_add]
    congr 1
    exact (sum_filter_add_sum_filter_not (sharpGuardedIntermediateNumerators n q) (P q) _).symm
  rw [hSplit] at hCenter
  have hEN : 3*(e * (n : ℝ)) = ε*n := by dsimp [e]; ring
  linarith only [hCore,hCenter,hDiscard,hEN]

/-- Split the higher guarded center family into exceptional and regular
denominators, then remove the primitive means and the row-dependent short
conductor projection on the regular part. -/
theorem eventually_mask_energy_le_guardedCofactorRemainder {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        guardedCofactorRemainder n (sharpGuardedHigherPeakNumerators n) + ε * (n : ℝ) := by
  classical
  let e := ε/4
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [eventually_mask_energy_le_guardedHigherSelected he,
    eventually_irregularLong_selectedEnergy_le he, eventually_staticPrimitiveMeanEnergy_le he,
    eventually_selectedNumerators_density, eventually_long_denominators_large,
    eventually_regularShortEnergy_abs_le he] with n hCenter hExceptionalN hMean hDensity hLong hShort
  let A := sharpGuardedHigherPeakNumerators n
  let G := regularLongDenominators n
  have hSelected (q : ℕ) : A q ⊆ selectedNumerators n q :=
    higherNumerators_subset_selected n q
  have hAReduced (q : ℕ) : A q ⊆ reducedNumerators q :=
    (hSelected q).trans (filter_subset _ _)
  have hG (q : ℕ) (hq : q ∈ G) : 0 < q :=
    (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hMean' := hMean G A (fun q hq => by
    have hq' := (mem_filter.mp hq).1
    exact ⟨(hLong q hq').1,(mem_Ioc.mp hq').1,(hLong q hq').2.1⟩)
    (fun q hq => by
      unfold staticPrimitiveRatio
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hSelected q)))
        (Nat.cast_nonneg _)).trans (hDensity q (mem_filter.mp hq).1))
  have hMeanN : staticPrimitiveMeanEnergy n G A ≤ e*(n : ℝ) :=
    hMean'.trans (div_le_self (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg n))))
  have hShort' := hShort A (fun q _ a ha => by
    have h := (mem_filter.mp (hSelected q ha)).2.1
    linarith only [h])
  have hShortN : regularShortEnergy n A ≤ e*(n : ℝ) :=
    (le_abs_self _).trans hShort'
  have hIrregular := hExceptionalN A (fun q _ => hAReduced q)
  have hRegEq : staticPrimitiveSelectedEnergy n G A =
      guardedCofactorRemainder n A + regularShortEnergy n A + staticPrimitiveMeanEnergy n G A := by
    rw [staticPrimitiveSelectedEnergy_eq_signedPairs_add_mean G A hG (fun q _ => hAReduced q),
      regularCenteredEnergy_eq A (fun q _ => hAReduced q)]
  have hCenter' := hCenter
  change _ ≤ staticPrimitiveSelectedEnergy n (longDenominators n) A + e*n at hCenter'
  rw [selectedEnergy_regular_add_irregular, hRegEq] at hCenter'
  have hEN : 4*(e * (n : ℝ)) = ε*n := by dsimp [e]; ring
  linarith only [hCenter',hMeanN,hShortN,hIrregular,hEN]

/-- A strict linear margin for the remaining regular-row covariance gives
the literal frozen target. -/
theorem frozenTargetOfGuardedCofactorMargin {c : ℝ} (hc : c < 1/2304)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6*k) →
      guardedCofactorRemainder n (sharpGuardedHigherPeakNumerators n) ≤ c*(n : ℝ)) :
    leasedStatement := by
  let ε : ℝ := 1/2304-c
  have hε : 0 < ε := sub_pos.mpr hc
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_guardedCofactorRemainder hε, hRows]
    with n hEnergy hSigned
  intro he h6
  have hEq : c*(n : ℝ) + ε*n = n/2304 := by dsimp [ε]; ring
  linarith only [hEnergy,hSigned he h6,hEq]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_guardedCofactorRemainder
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfGuardedCofactorMargin
