import FrozenGeometricFejerModel

open Filter Finset MeasureTheory OAI.Problem337
open scoped ArithmeticFunction.Moebius Interval Topology

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

private theorem fixedMeshWeight_periodic (M : ℕ) (J : Finset ℕ) :
    Function.Periodic (shiftedFejerPowerSum M J 64) 1 := by
  intro t
  unfold shiftedFejerPowerSum
  apply sum_congr rfl
  intro a _
  have hShift : t + 1 - (a : ℝ) / M = (t - (a : ℝ) / M) + ((1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hShift, normalizedFejer_add_int]

/-- The full positive circle model through denominator n has sublinear energy
against any finite mesh weight whose chosen centers lift back to the actual
trimmed geometric set. The retained integer interval may have any size up to n+1. -/
theorem eventually_geometricFejer_fullModel_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ, J ⊆ range (packetFejerMesh n) →
      (∀ j ∈ J, ∃ x ∈ frozenTrimmedGeometricTest n, ∃ z : ℤ,
        |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) →
      ∀ B : ℕ, B ≤ n + 1 →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t *
        truncatedPairModelEnergy B n t) ≤ ε * (n : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := pairModelCircleTail_le
  let e := ε / 3
  have he : 0 < e := by dsimp only [e]; positivity
  have hDecay := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const (show 0 < e / (2 * C) by positivity)
  obtain ⟨S, hS, hDecayS⟩ := ((eventually_ge_atTop (2 ^ 49 : ℕ)).and hDecay).exists
  filter_upwards [eventually_geometricFejer_smallModel_le S he,
    eventually_fullCirclePairModel_sparse_leakage he, eventually_shiftedFejerPow64_packet_leakage,
    eventually_ge_atTop S, eventually_ge_atTop (1 : ℕ)] with n hSmall hMass hLeak hnS hn
  intro J hJ hBack B hB
  let U := frozenTrimmedGeometricTest n
  let M := packetFejerMesh n
  let w := shiftedFejerPowerSum M J 64
  let P : Set ℝ := {t | (length n : ℝ) / 2 - 2 < packet (length n) t}
  let wHi := P.indicator w
  let η := (n : ℝ) ^ (-(1 / 10) : ℝ)
  let R := truncatedPairModelEnergy B S
  let T := pairModelBandEnergy B S n
  let F := truncatedPairModelEnergy B n
  have hM : 0 < M := packetFejerMesh_pos n
  have hw : Continuous w := fejer_weight_continuous M J
  have hw₀ (t : ℝ) : 0 ≤ w t := (fejer_weight_between_zero_and_grid hM J t).1
  have hw₁ (t : ℝ) : w t ≤ 1 :=
    (fejer_weight_between_zero_and_grid hM J t).2.trans
      (normalizedFejer_grid_partial_nonneg_le_one hM J hJ t).2
  have hP : MeasurableSet P := measurableSet_lt measurable_const
    ((show Continuous (packet (length n)) by unfold packet; fun_prop).measurable)
  have hwHi : Measurable wHi := hw.measurable.indicator hP
  have hwHi₀ (t : ℝ) : 0 ≤ wHi t := Set.indicator_nonneg (fun t _ => hw₀ t) t
  have hwHi₁ (t : ℝ) : wHi t ≤ 1 := by
    by_cases ht : t ∈ P
    · simpa only [wHi, Set.indicator_of_mem ht] using hw₁ t
    · simp [wHi, ht]
  have hwHiPer : Function.Periodic wHi 1 := by
    intro t
    have hStep : t + 1 ∈ P ↔ t ∈ P := by
      change (length n : ℝ) / 2 - 2 < packet (length n) (t + 1) ↔
        (length n : ℝ) / 2 - 2 < packet (length n) t
      rw [show packet (length n) (t + 1) = packet (length n) t by
        simpa only [Int.cast_one] using packet_add_int (length n) t 1]
    by_cases ht : t ∈ P
    · simp only [wHi, Set.indicator_of_mem (hStep.mpr ht), Set.indicator_of_mem ht]
      exact fixedMeshWeight_periodic M J t
    · have hOutside : t + 1 ∉ P := fun hx => ht (hStep.mp hx)
      simp only [wHi, Set.indicator_of_notMem hOutside, Set.indicator_of_notMem ht]
  have hwHiLow (t : ℝ) (ht : packet (length n) t ≤ (length n : ℝ) / 2 - 2) : wHi t ≤ 0 := by
    have htP : t ∉ P := not_lt_of_ge ht
    simp only [wHi, Set.indicator_of_notMem htP, le_rfl]
  have hη : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hUPacket (t : ℝ) (ht : t ∈ U) : (length n : ℝ) / 2 < packet (length n) t :=
    frozenTrimmedGeometricTest_half_packet ht
  have hWDom (t : ℝ) : w t ≤ wHi t + η := by
    by_cases ht : t ∈ P
    · simpa only [wHi, Set.indicator_of_mem ht] using le_add_of_nonneg_right hη (a := w t)
    · have htLow : packet (length n) t ≤ (length n : ℝ) / 2 - 2 := le_of_not_gt ht
      rw [wHi, Set.indicator_of_notMem ht, zero_add]
      exact hLeak U J hJ hUPacket hBack t htLow
  have hRow (q : ℕ) : Continuous (fun t : ℝ => ∑ a ∈ reducedNumerators q,
      flatIntervalEnergy B (t - (a : ℝ) / q)) :=
    continuous_finsetSum _ fun _ _ => (flatIntervalEnergy_continuous B).comp
      (continuous_id.sub continuous_const)
  have hRcont (Q : ℕ) : Continuous (truncatedPairModelEnergy B Q) :=
    continuous_finsetSum _ fun q _ => continuous_const.mul (hRow q)
  have hTcont : Continuous T := continuous_finsetSum _ fun q _ => continuous_const.mul (hRow q)
  have hR₀ (t : ℝ) : 0 ≤ R t :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hT₀ (t : ℝ) : 0 ≤ T t :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hSplit (t : ℝ) : R t + T t = F t := truncatedPairModelEnergy_add_band B hnS t
  have hTF (t : ℝ) : T t ≤ F t := (le_add_of_nonneg_left (hR₀ t)).trans_eq (hSplit t)
  have hHiInt : IntervalIntegrable (fun t => wHi t * T t) volume 0 1 := by
    have hEq : (fun t => wHi t * T t) = P.indicator (fun t => w t * T t) := by
      funext t
      by_cases ht : t ∈ P <;> simp [wHi, ht]
    rw [hEq]
    have h := (hw.mul hTcont).intervalIntegrable (μ := volume) 0 1
    exact ⟨h.1.indicator hP, h.2.indicator hP⟩
  have hRI : IntervalIntegrable (fun t => w t * R t) volume 0 1 :=
    (hw.mul (hRcont S)).intervalIntegrable ..
  have hFI : IntervalIntegrable (fun t => η * F t) volume 0 1 :=
    (continuous_const.mul (hRcont n)).intervalIntegrable ..
  have hSmallPaid : (∫ t in (0 : ℝ)..1, w t * R t) ≤ e * (n : ℝ) := by
    calc
      _ ≤ ∫ _t in (0 : ℝ)..1, e * (n : ℝ) :=
        intervalIntegral.integral_mono zero_le_one hRI intervalIntegrable_const (hSmall J hJ hBack B hB)
      _ = _ := by simp
  have hBigPaid : (∫ t in (0 : ℝ)..1, wHi t * T t) ≤ e * (n : ℝ) := by
    have hnTwo : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      linarith only [Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n]
    have hSDecay : (S : ℝ) ^ (-(1 / 24000) : ℝ) ≤ e / (2 * C) := hDecayS.le
    calc
      _ ≤ C * ((n : ℝ) + 1) * (S : ℝ) ^ (-(1 / 24000) : ℝ) :=
        hTail (n := n) (Q := n) hS le_rfl hB wHi hwHi hwHi₀ hwHi₁ hwHiPer hwHiLow
      _ ≤ C * (2 * (n : ℝ)) * (e / (2 * C)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnTwo hC.le) hSDecay (by positivity) (by positivity)
      _ = _ := by field_simp [hC.ne'] <;> ring
  have hLeakPaid : (∫ t in (0 : ℝ)..1, η * F t) ≤ e * (n : ℝ) := by
    rw [intervalIntegral.integral_const_mul]
    exact hMass B hB
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (w t * R t + wHi t * T t) + η * F t := by
      apply intervalIntegral.integral_mono zero_le_one ((hw.mul (hRcont n)).intervalIntegrable ..)
        ((hRI.add hHiInt).add hFI)
      intro t
      change w t * F t ≤ (w t * R t + wHi t * T t) + η * F t
      have hEq : w t * F t = w t * R t + w t * T t := by rw [← hSplit t, mul_add]
      rw [hEq]
      have h := mul_le_mul_of_nonneg_right (hWDom t) (hT₀ t)
      rw [add_mul] at h
      linarith only [h, mul_le_mul_of_nonneg_left (hTF t) hη]
    _ = (∫ t in (0 : ℝ)..1, w t * R t) + (∫ t in (0 : ℝ)..1, wHi t * T t) +
        ∫ t in (0 : ℝ)..1, η * F t := by
      rw [intervalIntegral.integral_add (hRI.add hHiInt) hFI, intervalIntegral.integral_add hRI hHiInt]
    _ ≤ _ := by dsimp only [e] at *; linarith only [hSmallPaid, hBigPaid, hLeakPaid]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_geometricFejer_fullModel_le
