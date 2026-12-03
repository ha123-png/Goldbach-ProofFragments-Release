import GuardedModelAtLength
import TruncatedPairModelSpectrum
import PrimeDifferenceAverageRamanujanTail
import TightGuardedSingularSeries

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

private theorem retained_length_le (n : ℕ) : (frozenRamanujanIndices n).card ≤ n := by
  simpa only [tightModelLagLength,Nat.sub_zero] using tightModelLagLength_le n 0

private theorem higherPeak_to_guard (n q : ℕ) :
    sharpGuardedHigherPeakNumerators n q ⊆ sharpGuardedNumerators n q := by
  classical
  intro a ha
  exact ((mem_intermediatePeakNumeratorsWithin n q a _).mp (mem_filter.mp ha).1).1

private theorem higherPeak_to_reduced (n q : ℕ) :
    sharpGuardedHigherPeakNumerators n q ⊆ reducedNumerators q := by
  classical
  exact ((higherPeak_to_guard n q).trans (filter_subset _ _)).trans (filter_subset _ _)

private theorem pair_model_nonneg (B J : ℕ) (t : ℝ) : 0 ≤ truncatedPairModelEnergy B J t :=
  sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

private noncomputable def lengthModelMass (n : ℕ) : ℝ :=
  ∑ h ∈ Icc 1 n, (tightModelLagLength n h:ℝ)*primeDifferenceSingularSeriesCut h n *
    tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h

private theorem eventually_lengthModelMass_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, lengthModelMass n ≤ ε*n := by
  let B (n : ℕ) := (frozenRamanujanIndices n).card
  let A := sharpGuardedHigherPeakNumerators
  filter_upwards [eventually_guarded_weighted_model_at_length_le A B
    (fun n q _ => higherPeak_to_guard n q) (Eventually.of_forall retained_length_le) hε] with n hM
  have hs := tight_model_center_sum_eq_positive_differences (n:=n) (B:=B n)
    ((retained_length_le n).trans (Nat.le_succ n)) n (A n) (fun q _ => higherPeak_to_reduced n q)
  change _ = lengthModelMass n at hs
  rw [← hs]
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (le_abs_self _)
      (pair_model_nonneg (B n) n ((a:ℝ)/q))) (by unfold staticDirichletWidth; positivity)).trans hM

/-- All terms other than the actual complete-series deviation have a
one-sided sublinear budget on the same kernel, uniformly in n. -/
theorem eventually_tightGuardedCofactorRemainder_le_deviation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      tightGuardedCofactorRemainder n (sharpGuardedHigherPeakNumerators n) ≤
        tightPrimeDifferenceDeviationSum n ∅ + ε*n := by
  let A := sharpGuardedHigherPeakNumerators
  let K (n h : ℕ) := tightDifferenceKernel n (A n) h
  let N (n h : ℕ) := (tightModelLagLength n h:ℝ)
  have hN (n h : ℕ) (_ : h ∈ Icc 1 n) : |N n h| ≤ n := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (tightModelLagLength_le n h)
  have hK : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Icc 1 n, |K n h| ≤ (n:ℝ)^(-(1/20):ℝ) := by
    filter_upwards [eventually_abs_tightDifferenceKernel_le_power] with n hn
    exact fun h _ => hn h
  obtain ⟨C,hC,hTail⟩ := eventually_abs_weighted_primeDifferenceSingularSeries_sub_cut_at_length_le
    N K hN hK
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/(ε/2))
  filter_upwards [hGrow,eventually_ge_atTop (1:ℕ),hTail,eventually_lengthModelMass_le (half_pos hε)]
    with n hG hn hTailN hM
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hBudget : C*(n:ℝ)^(99/100:ℝ) ≤ (ε/2)*n := by
    have h := (div_le_iff₀ (half_pos hε)).mp hG
    calc
      _ ≤ ((n:ℝ)^(1/100:ℝ)*(ε/2))*(n:ℝ)^(99/100:ℝ) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hnR.le _)
      _ = (ε/2)*((n:ℝ)^(1/100:ℝ)*(n:ℝ)^(99/100:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hnR]; norm_num
  have hEq :
      tightGuardedCofactorRemainder n (A n) -
        (tightPrimeDifferenceDeviationSum n ∅ + lengthModelMass n) =
      ∑ h ∈ Icc 1 n, (primeDifferenceSingularSeries h-primeDifferenceSingularSeriesCut h n)*
        N n h*K n h := by
    rw [tightGuardedCofactorRemainder_eq_positive_differences n _ (fun q _ => higherPeak_to_reduced n q)]
    unfold tightPrimeDifferenceDeviationSum lengthModelMass tightPrimeDifferenceDeviation
    simp only [sdiff_empty,← sum_add_distrib,← sum_sub_distrib,N,K,A]
    exact sum_congr rfl fun _ _ => by ring
  rw [← hEq] at hTailN
  have hOne := ((le_abs_self _).trans hTailN).trans hBudget
  change tightGuardedCofactorRemainder n (A n) ≤ _
  linarith only [hOne,hM]

/-- The signed finite large model in the earlier interface can be discharged. -/
theorem eventually_tightTruncatedRamanujanMass_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, tightTruncatedRamanujanMass n ≤ ε*n := by
  filter_upwards [eventually_tightGuardedCofactorRemainder_le_deviation (half_pos hε),
    eventually_abs_tightGuardedCofactorRemainder_sub_model_deviation_le_linear (half_pos hε)]
      with n hR hTail
  have hLower := (abs_le.mp hTail).1
  linarith only [hLower,hR]

/-- A single signed arithmetic margin for the complete-series deviation
on the genuine retained prime pairs implies the frozen statement. -/
theorem frozenTargetOfSignedPrimeDifferenceDeviation {c : ℝ} (hc : c < 1/2304)
    (hSigned : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n=6*k) →
      tightPrimeDifferenceDeviationSum n ∅ ≤ c*n) : leasedStatement :=
  frozenTargetOfTightPrimeDifferenceMargin hc
    (fun _ he => (eventually_tightTruncatedRamanujanMass_le he).mono (fun _ h _ _ => h)) hSigned

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_tightGuardedCofactorRemainder_le_deviation
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_tightTruncatedRamanujanMass_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfSignedPrimeDifferenceDeviation
