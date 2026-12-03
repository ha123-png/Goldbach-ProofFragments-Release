import TightDifferenceLocalAverage
import TightHighpassSparseDeletion

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

def tightPositiveLagSupport (n : ℕ) : Finset ℤ :=
  (Icc 1 n).image (fun h : ℕ => (h:ℤ))

def tightTranslatedLagSupport {ι : Type*} (n : ℕ) (I : Finset ι) (shift : ι → ℤ) : Finset ℤ :=
  tightPositiveLagSupport n ∪ (tightPositiveLagSupport n).biUnion
    (fun h => I.image (fun v => h+shift v))

private theorem zeroExtension_eq_positiveDeviation (n : ℕ) (h : ℤ) :
    (if h ∈ tightPositiveLagSupport n then tightExtendedPrimeDifferenceDeviation n false h else 0) =
      tightExtendedPrimeDifferenceDeviation n false h := by
  classical
  split_ifs with hs
  · rfl
  · cases h with
    | ofNat k =>
      have hk : k ∉ Icc 1 n := fun h => hs (mem_image.mpr ⟨k,h,rfl⟩)
      simp [tightExtendedPrimeDifferenceDeviation,hk]
    | negSucc k => simp [tightExtendedPrimeDifferenceDeviation]

/-- The one-sided extension retains all translated outputs, including zero
and negative outputs. Consequently it needs no symmetry of the shift law. -/
theorem tightPrimeDifferenceDeviationSum_local_identity {ι : Type*}
    (n : ℕ) (I : Finset ι) (κ : ι → ℝ) (shift : ι → ℤ) :
    let K := tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n)
    tightPrimeDifferenceDeviationSum n ∅ =
      (∑ h ∈ tightTranslatedLagSupport n I shift,
        tightHighpassPrimeDifferenceDeviation n false I κ shift h * K h) +
      ∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h * ∑ v ∈ I, κ v*K ((h:ℤ)+shift v) := by
  classical
  let S := tightPositiveLagSupport n
  let O := tightTranslatedLagSupport n I shift
  let E := tightExtendedPrimeDifferenceDeviation n false
  let K := tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n)
  have hSO : S ⊆ O := subset_union_left
  have hOS (h : ℤ) (hh : h ∈ S) (v : ι) (hv : v ∈ I) : h+shift v ∈ O :=
    mem_union_right _ (mem_biUnion.mpr ⟨h,hh,mem_image.mpr ⟨v,hv,rfl⟩⟩)
  have he (h : ℕ) (hh : h ∈ Icc 1 n) : E (h:ℤ) = tightPrimeDifferenceDeviation n h := by
    have hne : h ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hh).1
    simp [E,tightExtendedPrimeDifferenceDeviation,hh,hne]
  have hSum (f : ℤ → ℝ) :
      (∑ h ∈ S, E h*f h) = ∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h*f h := by
    change (∑ h ∈ (Icc 1 n).image (fun k : ℕ => (k:ℤ)), E h*f h) = _
    rw [sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    exact sum_congr rfl fun h hh => by rw [he h hh]
  have hAvg (h : ℤ) : zeroExtendedLagAverage S I shift κ E h =
      ∑ v ∈ I, κ v*E (h-shift v) := by
    unfold zeroExtendedLagAverage
    simp_rw [show ∀ u : ℤ, (if u ∈ S then E u else 0) = E u from
      zeroExtension_eq_positiveDeviation n]
  have hid := tightDifferenceKernel_local_average_identity n (sharpGuardedHigherPeakNumerators n)
    S O I shift κ E hSO hOS
  change (∑ h ∈ S, E h*K h) =
    (∑ h ∈ O, ((if h ∈ S then E h else 0)-zeroExtendedLagAverage S I shift κ E h)*K h) +
      ∑ h ∈ S, E h*∑ v ∈ I, κ v*K (h+shift v) at hid
  simp_rw [show ∀ h : ℤ, (if h ∈ S then E h else 0) = E h from
    zeroExtension_eq_positiveDeviation n,hAvg] at hid
  rw [hSum, hSum] at hid
  simpa only [tightPrimeDifferenceDeviationSum,sdiff_empty,tightHighpassPrimeDifferenceDeviation] using hid

/-- A fixed signed margin on the retained local differences suffices after
charging the translated kernel and the model. The deleted set may change
with n, without any restriction on the signs or positions of its lags. -/
theorem frozenTargetOfTightHighpassSparseMargin {ι : Type*} {γ c : ℝ}
    (hγ : γ < sharpHalfPacketExponent) (hc : c < 1/2304)
    (I : ℕ → Finset ι) (κ : ℕ → ι → ℝ) (shift : ℕ → ι → ℤ) (D : ℕ → Finset ℤ)
    (hProb : ∀ᶠ n : ℕ in atTop, (∀ v ∈ I n, 0 ≤ κ n v) ∧ ∑ v ∈ I n, κ n v = 1)
    (hD : ∀ᶠ n : ℕ in atTop, ((D n).card:ℝ) ≤ (n:ℝ)^γ)
    (hPaid : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n=6*k) →
      tightTruncatedRamanujanMass n +
        (∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h * ∑ v ∈ I n, κ n v *
          tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) ((h:ℤ)+shift n v)) ≤ ε*n)
    (hSigned : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n=6*k) →
      (∑ h ∈ tightTranslatedLagSupport n (I n) (shift n) \ D n,
        tightHighpassPrimeDifferenceDeviation n false (I n) (κ n) (shift n) h *
        tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h) ≤ c*n) :
    leasedStatement := by
  classical
  let ε := (1/2304-c)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hc) (by norm_num)
  apply frozenTargetOfTightGuardedCofactorMargin (c:=c+3*ε) (by dsimp [ε]; linarith)
  filter_upwards [hProb,hD,hPaid ε hε,hSigned,
    eventually_tightHighpass_sparse_mass_le (ι:=ι) hγ hε,
    eventually_abs_tightGuardedCofactorRemainder_sub_model_deviation_le_linear hε]
      with n hProbN hDN hPaidN hSignedN hSparse hTail
  intro hn h6
  let O := tightTranslatedLagSupport n (I n) (shift n)
  let Z (h : ℤ) := tightHighpassPrimeDifferenceDeviation n false (I n) (κ n) (shift n) h *
    tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h
  have hInter : O ∩ D n ⊆ D n := inter_subset_right
  have hRemove : (∑ h ∈ O ∩ D n, Z h) ≤ ε*n := by
    refine (sum_le_sum fun h _ => le_abs_self (Z h)).trans ?_
    exact hSparse false (I n) (κ n) hProbN.1 hProbN.2 (shift n) (O ∩ D n)
      ((Nat.cast_le.mpr (card_le_card hInter)).trans hDN)
  have hKeep : (∑ h ∈ O \ D n, Z h) ≤ c*n := hSignedN hn h6
  have hPartition : (∑ h ∈ O ∩ D n, Z h) + (∑ h ∈ O \ D n, Z h) = ∑ h ∈ O, Z h :=
    sum_inter_add_sum_sdiff O (D n) Z
  have hEq := tightPrimeDifferenceDeviationSum_local_identity n (I n) (κ n) (shift n)
  change tightPrimeDifferenceDeviationSum n ∅ = (∑ h ∈ O, Z h) + _ at hEq
  have hErr := (le_abs_self _).trans hTail
  linarith only [hPaidN hn h6,hKeep,hRemove,hPartition,hEq,hErr]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.tightPrimeDifferenceDeviationSum_local_identity
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfTightHighpassSparseMargin
