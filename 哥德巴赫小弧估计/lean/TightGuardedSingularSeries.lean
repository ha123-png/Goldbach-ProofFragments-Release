import TightGuardedDifferences
import PrimeDifferenceRamanujanTail
import GuardedSparseDifferenceBudget
import SelectedPrimeTransfer

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

private theorem sharpGuardedHigherPeakNumerators_subset_selected (n q : ℕ) :
    sharpGuardedHigherPeakNumerators n q ⊆ selectedNumerators n q := by
  classical
  intro a ha
  have hGuarded := ((mem_intermediatePeakNumeratorsWithin n q a _).mp
    (mem_filter.mp ha).1).1
  exact (mem_filter.mp hGuarded).1

private theorem sharpGuardedHigherPeakNumerators_subset_reduced (n q : ℕ) :
    sharpGuardedHigherPeakNumerators n q ⊆ reducedNumerators q := by
  classical
  exact (sharpGuardedHigherPeakNumerators_subset_selected n q).trans (filter_subset _ _)

private theorem sharpGuardedHigherPeakNumerators_half_packet {n q a : ℕ}
    (ha : a ∈ sharpGuardedHigherPeakNumerators n q) :
    (length n : ℝ) / 2 - 2 < packet (length n) ((a : ℝ) / q) := by
  classical
  have h := (mem_filter.mp (sharpGuardedHigherPeakNumerators_subset_selected n q ha)).2.1
  linarith only [h]

/-- The retained integer interval contains this many pairs at positive lag h. -/
def tightModelLagLength (n h : ℕ) : ℕ :=
  (frozenRamanujanIndices n).card - h

theorem tightModelLagLength_le (n h : ℕ) : tightModelLagLength n h ≤ n := by
  have hSub : frozenRamanujanIndices n ⊆ Icc 1 n := by
    intro k hk
    have hp := mem_filter.mp hk
    have hlo : 1 ≤ k := by
      by_contra! hZero
      have he : k = 0 := by omega
      simp [he] at hp
    exact mem_Icc.mpr ⟨hlo, Nat.le_of_lt_succ (mem_range.mp hp.1)⟩
  have hCard : (Icc 1 n).card = n := by simp [Nat.card_Icc]
  exact (Nat.sub_le (frozenRamanujanIndices n).card h).trans ((card_le_card hSub).trans_eq hCard)

/-- The polynomial truncation's signed contribution on the exact same kernel
as the true pair mass, with the zero lag omitted. -/
noncomputable def tightTruncatedRamanujanMass (n : ℕ) : ℝ :=
  ∑ h ∈ Icc 1 n, (tightModelLagLength n h : ℝ) *
    primeDifferenceSingularSeriesCut h (n^16) *
    tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h

/-- The true retained prime-pair mass less the complete two-prime series. -/
noncomputable def tightPrimeDifferenceDeviation (n h : ℕ) : ℝ :=
  retainedPrimeDifferenceMass n h -
    (tightModelLagLength n h : ℝ) * primeDifferenceSingularSeries h

/-- The signed positive-lag remainder, with any named deletions. -/
noncomputable def tightPrimeDifferenceDeviationSum (n : ℕ) (D : Finset ℕ) : ℝ :=
  ∑ h ∈ (Icc 1 n) \ D, tightPrimeDifferenceDeviation n h *
    tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h

/-- Replacing the truncated model by the complete series costs \(O(1/n)\)
on the actual tight kernel. The bounded extension is used only to invoke
the global finite-sum bound, and agrees with the kernel for all large n. -/
theorem eventually_abs_tightGuardedCofactorRemainder_sub_model_deviation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |tightGuardedCofactorRemainder n (sharpGuardedHigherPeakNumerators n) -
          (tightTruncatedRamanujanMass n + tightPrimeDifferenceDeviationSum n ∅)| ≤
        C * 8 / (n : ℝ) := by
  let clipped (n h : ℕ) : ℝ :=
    max (-8) (min 8 (tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h))
  have hClipped (n h : ℕ) (_ : h ∈ Icc 1 n) : |clipped n h| ≤ 8 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hLength (n h : ℕ) (_ : h ∈ Icc 1 n) : |(tightModelLagLength n h : ℝ)| ≤ n := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (tightModelLagLength_le n h)
  obtain ⟨C, hC, hTail⟩ := eventually_weighted_primeDifferenceSingularSeries_sub_pow_cut_le
    (fun n h => (tightModelLagLength n h : ℝ)) clipped hLength hClipped
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_abs_tightDifferenceKernel_le, hTail] with n hKernel hTail
  have hClip_eq (h : ℕ) :
      clipped n h = tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h := by
    have hb := abs_le.mp (hKernel (sharpGuardedHigherPeakNumerators n)
      (fun q _ => sharpGuardedHigherPeakNumerators_subset_reduced n q)
      (fun _ _ _ ha => sharpGuardedHigherPeakNumerators_half_packet ha) (h : ℤ))
    simp only [clipped, min_eq_right hb.2, max_eq_right hb.1]
  simp_rw [hClip_eq] at hTail
  have hEq :
      tightGuardedCofactorRemainder n (sharpGuardedHigherPeakNumerators n) -
          (tightTruncatedRamanujanMass n + tightPrimeDifferenceDeviationSum n ∅) =
        ∑ h ∈ Icc 1 n, (primeDifferenceSingularSeries h -
          primeDifferenceSingularSeriesCut h (n^16)) * (tightModelLagLength n h : ℝ) *
          tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h := by
    rw [tightGuardedCofactorRemainder_eq_positive_differences n _
      (fun q _ => sharpGuardedHigherPeakNumerators_subset_reduced n q)]
    unfold tightTruncatedRamanujanMass tightPrimeDifferenceDeviationSum tightPrimeDifferenceDeviation
    simp only [sdiff_empty, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun h _ => by ring
  rw [hEq]
  exact hTail

theorem eventually_abs_tightGuardedCofactorRemainder_sub_model_deviation_le_linear
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |tightGuardedCofactorRemainder n (sharpGuardedHigherPeakNumerators n) -
          (tightTruncatedRamanujanMass n + tightPrimeDifferenceDeviationSum n ∅)| ≤
        ε * (n : ℝ) := by
  obtain ⟨C, _, hTail⟩ := eventually_abs_tightGuardedCofactorRemainder_sub_model_deviation_le
  have hGrow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C * 8 / ε)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow, hTail] with n hn hGrow hTail
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  refine hTail.trans ?_
  calc
    _ ≤ ((n : ℝ) * ε) / (n : ℝ) :=
      div_le_div_of_nonneg_right ((div_le_iff₀ hε).mp hGrow) hn₀.le
    _ = ε := by field_simp
    _ ≤ ε * (n : ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn₁ hε.le

/-- The two analytic inputs are the one-sided smallness of the polynomially
truncated model and a strict linear bound for the genuine signed deviation. -/
theorem frozenTargetOfTightPrimeDifferenceMargin {c : ℝ} (hc : c < 1 / 2304)
    (hModel : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      (∃ k : ℕ, n = 6*k) → tightTruncatedRamanujanMass n ≤ ε * (n : ℝ))
    (hDeviation : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6*k) →
      tightPrimeDifferenceDeviationSum n ∅ ≤ c * (n : ℝ)) :
    leasedStatement := by
  let ε : ℝ := (1 / 2304 - c) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hc) (by norm_num)
  apply frozenTargetOfTightGuardedCofactorMargin (c := c + 2 * ε) (by dsimp [ε]; linarith)
  filter_upwards [eventually_abs_tightGuardedCofactorRemainder_sub_model_deviation_le_linear hε,
    hModel ε hε, hDeviation] with n hTail hM hD
  intro hn h6
  have hOneSide := (le_abs_self _).trans hTail
  linarith only [hOneSide, hM hn h6, hD hn h6]

theorem abs_tightDifferenceKernel_le_width (n : ℕ) (h : ℤ) :
    |tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h| ≤
      2 * (2 + (conductorLogScale n : ℝ)^24) *
        guardedSelectedWidth n (sharpGuardedHigherPeakNumerators n) := by
  let T := conductorLogScale n
  let A := sharpGuardedHigherPeakNumerators n
  unfold tightDifferenceKernel
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold guardedSelectedWidth
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro q hq
  have hq0 : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hτ : (q.divisors.card : ℝ) ≤ (T : ℝ)^12 := by
    exact_mod_cast (mem_filter.mp hq).2.1
  have hτ₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q.divisors.card) hτ 2
  rw [← pow_mul] at hτ₂
  have hw : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
  rw [abs_mul, abs_of_nonneg hw, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hw
  let : NeZero q := ⟨hq0.ne'⟩
  have hRow :
      |tightDifferenceRow n q (A q) h| ≤ (2 + (q.divisors.card : ℝ)^2) * (A q).card := by
    rw [tightDifferenceRow, dite_eq_right hq0.ne']
    exact abs_signedPrimitiveLag_staticLongHighConductorWeight_le (A q)
      (sharpGuardedHigherPeakNumerators_subset_reduced n q) h
  exact hRow.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hτ₂) (Nat.cast_nonneg _))

theorem eventually_tightConductorLog_pow_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (conductorLogScale n : ℝ)^k ≤ (n : ℝ)^δ := by
  filter_upwards [GoldbachBeaumontParameters.eventually_mul_logScale_power_le_rpow
    ((3 : ℝ)^k) (by positivity) k δ hδ] with n hScale
  have hLog : Nat.log 2 (n+2) ≤ GoldbachBeaumontParameters.logScale n := by
    change Nat.log 2 (n+2) ≤ Nat.log 2 (3*n+2)
    exact Nat.log_mono_right (by omega)
  have hLogPos := GoldbachBeaumontParameters.logScale_pos n
  have hT : (conductorLogScale n : ℝ) ≤ 3 * (GoldbachBeaumontParameters.logScale n : ℝ) := by
    exact_mod_cast (show conductorLogScale n ≤ 3 * GoldbachBeaumontParameters.logScale n by
      unfold conductorLogScale
      omega)
  calc
    _ ≤ (3 * (GoldbachBeaumontParameters.logScale n : ℝ))^k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hT _
    _ = (3 : ℝ)^k * (GoldbachBeaumontParameters.logScale n : ℝ)^k := mul_pow _ _ _
    _ ≤ _ := hScale

/-- The actual selected kernel has a power saving uniformly in every lag. -/
theorem eventually_abs_tightDifferenceKernel_le_power :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℤ,
      |tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h| ≤
        (n : ℝ)^(-(1/20) : ℝ) := by
  have hExp : 0 < sharpHalfPacketExponent - 1/20 := by norm_num [sharpHalfPacketExponent]
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_guardedSelectedWidth_le (show (0 : ℝ) < 1/6 by norm_num),
    eventually_tightConductorLog_pow_le 24 hExp] with n hn hWidth hScale
  intro h
  let A := sharpGuardedHigherPeakNumerators n
  let Ω := guardedSelectedWidth n A
  let T := (conductorLogScale n : ℝ)
  have hΩ : 0 ≤ Ω := guardedSelectedWidth_nonneg n A
  have hT1 : 1 ≤ T := Nat.one_le_cast.mpr (by unfold conductorLogScale; omega)
  have hT24 : 1 ≤ T^24 := one_le_pow₀ hT1
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSmall := hWidth A (fun q _ => sharpGuardedHigherPeakNumerators_subset_selected n q)
  calc
    _ ≤ 2 * (2 + T^24) * Ω := abs_tightDifferenceKernel_le_width n h
    _ ≤ 6 * T^24 * Ω := mul_le_mul_of_nonneg_right (by linarith only [hT24]) hΩ
    _ ≤ 6 * (n : ℝ)^(sharpHalfPacketExponent - 1/20) *
        ((1/6 : ℝ) * (n : ℝ)^(-sharpHalfPacketExponent)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hScale (by norm_num)) hSmall hΩ (by positivity)
    _ = (n : ℝ)^(-(1/20) : ℝ) := by
      calc
        _ = (n : ℝ)^(sharpHalfPacketExponent - 1/20) * (n : ℝ)^(-sharpHalfPacketExponent) := by ring
        _ = _ := by
          rw [← Real.rpow_add hnR, show (sharpHalfPacketExponent - 1/20) +
            -sharpHalfPacketExponent = -(1/20 : ℝ) by ring]

/-- A fixed finite set of positive lags has arbitrarily small linear mass in
the complete signed deviation. Its model terms are bounded using the finite
sum of the absolute values of their complete coefficients. -/
theorem eventually_abs_tightPrimeDifferenceDeviationSum_sub_finite_le (D : Finset ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |tightPrimeDifferenceDeviationSum n ∅ - tightPrimeDifferenceDeviationSum n D| ≤
        ε * (n : ℝ) := by
  let C : ℝ := 1 + Real.log 4 + ∑ h ∈ D.erase 0, |primeDifferenceSingularSeries h|
  let B : ℝ := 6 * C * ((D.card : ℝ) + 1)
  have hC : 0 < C := by
    unfold C
    have hLog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hSum : 0 ≤ ∑ h ∈ D.erase 0, |primeDifferenceSingularSeries h| :=
      sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hExp : 0 < sharpHalfPacketExponent := by norm_num [sharpHalfPacketExponent]
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_guardedSelectedWidth_le (div_pos hε hB), eventually_tightConductorLog_pow_le 25 hExp]
    with n hn hWidth hScale
  let A := sharpGuardedHigherPeakNumerators n
  let Ω := guardedSelectedWidth n A
  let T := (conductorLogScale n : ℝ)
  let F := (Icc 1 n).filter (fun h => h ∈ D)
  let f (h : ℕ) := tightPrimeDifferenceDeviation n h * tightDifferenceKernel n A h
  have hT1 : 1 ≤ T := Nat.one_le_cast.mpr (by unfold conductorLogScale; omega)
  have hΩ : 0 ≤ Ω := guardedSelectedWidth_nonneg n A
  have hBound : Ω * T^25 ≤ ε / B := by
    have hW := hWidth A (fun q _ => sharpGuardedHigherPeakNumerators_subset_selected n q)
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      _ ≤ ((ε / B) * (n : ℝ)^(-sharpHalfPacketExponent)) * (n : ℝ)^sharpHalfPacketExponent :=
        mul_le_mul hW hScale (by positivity : 0 ≤ T^25) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, mul_one]
  have hComplement : (Icc 1 n).filter (fun h => h ∉ D) = (Icc 1 n) \ D := by
    ext h
    simp [and_comm]
  have hSplit : (∑ h ∈ F, f h) + (∑ h ∈ (Icc 1 n) \ D, f h) = ∑ h ∈ Icc 1 n, f h := by
    rw [← hComplement]
    exact sum_filter_add_sum_filter_not _ _ _
  have hTerm (h : ℕ) (hh : h ∈ F) : |f h| ≤ 6 * C * (n : ℝ) * (Ω * T^25) := by
    have hhD : h ∈ D := (mem_filter.mp hh).2
    have hh0 : h ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hh).1).1
    have hSeries := Finset.single_le_sum (f := fun u => |primeDifferenceSingularSeries u|)
      (fun _ _ => abs_nonneg _) (mem_erase.mpr ⟨hh0, hhD⟩)
    have hLog := conductorLogScale_log_le n
    have hLog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hLag : |tightPrimeDifferenceDeviation n h| ≤ C * n * T := by
      unfold tightPrimeDifferenceDeviation
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (retainedPrimeDifferenceMass_nonneg n h), abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (tightModelLagLength n h))]
      calc
        _ ≤ Real.log 4 * n * Real.log n + (n : ℝ) * |primeDifferenceSingularSeries h| :=
          add_le_add (retainedPrimeDifferenceMass_le n h)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tightModelLagLength_le n h))
              (abs_nonneg _))
        _ ≤ Real.log 4 * n * T + (n : ℝ) * |primeDifferenceSingularSeries h| * T :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hLog])
            (mul_nonneg hLog4 (Nat.cast_nonneg _)))
            (le_mul_of_one_le_right (by positivity) hT1)
        _ = (Real.log 4 + |primeDifferenceSingularSeries h|) * n * T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hSeries])
            (Nat.cast_nonneg _)) (zero_le_one.trans hT1)
    have hT24 : 1 ≤ T^24 := one_le_pow₀ hT1
    have hK : |tightDifferenceKernel n A h| ≤ 6 * T^24 * Ω := by
      refine (abs_tightDifferenceKernel_le_width n h).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hT24]) hΩ
    change |tightPrimeDifferenceDeviation n h * tightDifferenceKernel n A h| ≤ _
    rw [abs_mul]
    calc
      _ ≤ (C * n * T) * (6 * T^24 * Ω) := mul_le_mul hLag hK (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold tightPrimeDifferenceDeviationSum
  rw [sdiff_empty]
  change |(∑ h ∈ Icc 1 n, f h) - ∑ h ∈ (Icc 1 n) \ D, f h| ≤ _
  rw [← hSplit, add_sub_cancel_right]
  have hCard : (F.card : ℝ) ≤ (D.card : ℝ) + 1 := by
    have hFD := card_le_card (show F ⊆ D from fun _ hh => (mem_filter.mp hh).2)
    exact (Nat.cast_le.mpr hFD).trans (by linarith)
  calc
    _ ≤ ∑ h ∈ F, |f h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ F, 6 * C * (n : ℝ) * (Ω * T^25) := sum_le_sum hTerm
    _ ≤ ((D.card : ℝ) + 1) * (6 * C * (n : ℝ) * (Ω * T^25)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = B * n * (Ω * T^25) := by dsimp [B]; ring
    _ ≤ B * n * (ε / B) := mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = ε * n := by field_simp [hB.ne']

/-- The genuine signed deviation may omit any fixed finite set of lags. -/
theorem frozenTargetOfTightPrimeDifferenceMarginFinite (D : Finset ℕ) {c : ℝ} (hc : c < 1 / 2304)
    (hModel : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      (∃ k : ℕ, n = 6*k) → tightTruncatedRamanujanMass n ≤ ε * (n : ℝ))
    (hDeviation : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6*k) →
      tightPrimeDifferenceDeviationSum n D ≤ c * (n : ℝ)) :
    leasedStatement := by
  let ε : ℝ := (1 / 2304 - c) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hc)
  apply frozenTargetOfTightPrimeDifferenceMargin (c := c + ε) (by dsimp [ε]; linarith) hModel
  filter_upwards [eventually_abs_tightPrimeDifferenceDeviationSum_sub_finite_le D hε,
    hDeviation] with n hDelete hD
  intro hn h6
  have hOneSide := (le_abs_self _).trans hDelete
  linarith only [hOneSide, hD hn h6]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_abs_tightGuardedCofactorRemainder_sub_model_deviation_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfTightPrimeDifferenceMargin
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_abs_tightPrimeDifferenceDeviationSum_sub_finite_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_abs_tightDifferenceKernel_le_power
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfTightPrimeDifferenceMarginFinite
