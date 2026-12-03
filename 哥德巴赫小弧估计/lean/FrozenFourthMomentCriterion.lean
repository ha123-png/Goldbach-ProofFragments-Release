import FrozenGeometricTest

open Filter MeasureTheory
open scoped Interval Topology

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

private theorem norm_sq_le_residual_and_model {η : ℝ} (hη : 0 < η) (z v : ℂ) :
    ‖z‖ ^ 2 ≤ (1 + η) * ‖z - v‖ ^ 2 + (1 + 1 / η) * ‖v‖ ^ 2 := by
  let a := ‖z - v‖
  let b := ‖v‖
  have hTriangle : ‖z‖ ≤ a + b := by
    simpa only [a, b, sub_add_cancel] using norm_add_le (z - v) v
  refine (pow_le_pow_left₀ (norm_nonneg z) hTriangle 2).trans ?_
  change (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2
  apply (mul_le_mul_left₀ hη).mp
  calc
    η * (a + b) ^ 2 ≤ η * (a + b) ^ 2 + (η * a - b) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = η * ((1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2) := by
      field_simp [hη.ne'] <;> ring

/-- An adjustable comparison between the energy on a measurable test set and
a weighted residual on the unit interval. -/
theorem setIntegral_sq_le_weighted_residual_unit {U : Set ℝ}
    (hU : MeasurableSet U) (hSub : U ⊆ Set.Icc 0 1)
    {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    {w : ℝ → ℝ} (hw : Continuous w) (hwNonneg : ∀ t, 0 ≤ w t)
    (hwOne : ∀ t ∈ U, 1 ≤ w t) {η : ℝ} (hη : 0 < η) :
    (∫ t in U, ‖F t‖ ^ 2) ≤
      (1 + η) * (∫ t in (0 : ℝ)..1, w t * ‖F t - G t‖ ^ 2) +
        (1 + 1 / η) * (∫ t in U, ‖G t‖ ^ 2) := by
  let R (t : ℝ) := w t * ‖F t - G t‖ ^ 2
  let M (t : ℝ) := ‖G t‖ ^ 2
  have hRI : IntegrableOn R (Set.Icc (0 : ℝ) 1) volume :=
    (hw.mul ((hF.sub hG).norm.pow 2)).integrableOn_Icc
  have hMI : IntegrableOn M U volume := (hG.norm.pow 2).integrableOn_Icc.mono_set hSub
  have hFI : IntegrableOn (fun t => ‖F t‖ ^ 2) U volume :=
    (hF.norm.pow 2).integrableOn_Icc.mono_set hSub
  have hLeft := (hRI.mono_set hSub).const_mul (1 + η)
  have hRight := hMI.const_mul (1 + 1 / η)
  have hSumI : IntegrableOn (fun t => (1 + η) * R t + (1 + 1 / η) * M t) U volume :=
    hLeft.add hRight
  have hWhole : (∫ t in U, R t) ≤ ∫ t in (0 : ℝ)..1, R t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hRI
      (Eventually.of_forall fun t => mul_nonneg (hwNonneg t) (sq_nonneg _))
      (Eventually.of_forall hSub)
  have hPos : 0 ≤ 1 + η := by positivity
  have hPoint (t : ℝ) (ht : t ∈ U) :
      ‖F t‖ ^ 2 ≤ (1 + η) * R t + (1 + 1 / η) * M t := by
    have hWeight : ‖F t - G t‖ ^ 2 ≤ R t := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (hwOne t ht)
        (sq_nonneg ‖F t - G t‖))
    exact (norm_sq_le_residual_and_model hη (F t) (G t)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hWeight hPos) _)
  calc
    _ ≤ ∫ t in U, (1 + η) * R t + (1 + 1 / η) * M t :=
      setIntegral_mono_on hFI hSumI hU hPoint
    _ = (1 + η) * (∫ t in U, R t) + (1 + 1 / η) * (∫ t in U, M t) := by
      rw [integral_add hLeft hRight, integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hWhole hPos) _

/-- The real Fourier multiplier of the symmetric dyadic shift average
with normalization by the number of exponents. -/
noncomputable def frozenPacketMultiplier (n : ℕ) (t : ℝ) : ℝ :=
  2 * packet (length n) t / (length n : ℝ)

theorem continuous_frozenPacketMultiplier (n : ℕ) : Continuous (frozenPacketMultiplier n) := by
  unfold frozenPacketMultiplier packet
  fun_prop

theorem one_le_frozenPacketMultiplier {n : ℕ} {t : ℝ}
    (ht : t ∈ frozenTrimmedGeometricTest n) : 1 ≤ frozenPacketMultiplier n t := by
  have hLength : 0 < (length n : ℝ) := by
    exact_mod_cast (show 0 < length n by unfold length; omega)
  unfold frozenPacketMultiplier
  apply (le_div_iff₀ hLength).mpr
  linarith only [frozenTrimmedGeometricTest_half_packet ht]

/-- A strict margin for the dyadically weighted residual proves the frozen
statement when the comparison function has sublinear energy on the test set. -/
theorem frozenTargetOfFourthMomentMargin (G : ℕ → ℝ → ℂ) (hG : ∀ n, Continuous (G n))
    (hSmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ t in frozenTrimmedGeometricTest n, ‖G n t‖ ^ 2) ≤ ε * (n : ℝ))
    {δ : ℝ} (hδ : 0 < δ)
    (hMoment : ∀ᶠ n : ℕ in atTop, (∃ k : ℕ, n = 6 * k) →
      (∫ t in (0 : ℝ)..1, frozenPacketMultiplier n t ^ 4 *
        ‖frozenCubePrimeLogSeries n t - G n t‖ ^ 2) ≤ (1 / 2304 - δ) * (n : ℝ)) :
    leasedStatement := by
  let ε := (δ / 4) / (1 + 1 / δ)
  have hCoeff : 0 < 1 + 1 / δ := by positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hScale : (1 + 1 / δ) * ε = δ / 4 := by
    rw [mul_comm, show ε = (δ / 4) / (1 + 1 / δ) from rfl, div_mul_cancel₀ _ hCoeff.ne']
  have hRetainMargin : (1 + δ) * (1 / 2304 - δ) ≤ 1 / 2304 - δ / 2 := by
    nlinarith only [hδ.le, sq_nonneg δ]
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_frozenTrimmedGeometricTest_energy_compare
    (show 0 < δ / 4 by positivity), hSmall ε hε, hMoment] with n hGeom hModel hResidual
  intro _ hSix
  have hF : Continuous (frozenCubePrimeLogSeries n) := by
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hCompare := setIntegral_sq_le_weighted_residual_unit
    (measurable_frozenTrimmedGeometricTest n) (frozenTrimmedGeometricTest_subset_Icc n)
    hF (hG n) ((continuous_frozenPacketMultiplier n).pow 4)
    (fun t => by positivity)
    (fun t ht => by
      simpa only [one_pow] using
        pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) (one_le_frozenPacketMultiplier ht) 4) hδ
  have hPaidResidual :
      (1 + δ) * (∫ t in (0 : ℝ)..1, frozenPacketMultiplier n t ^ 4 *
        ‖frozenCubePrimeLogSeries n t - G n t‖ ^ 2) ≤ (1 / 2304 - δ / 2) * (n : ℝ) := by
    calc
      _ ≤ (1 + δ) * ((1 / 2304 - δ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hResidual hSix) (by positivity)
      _ = ((1 + δ) * (1 / 2304 - δ)) * (n : ℝ) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRetainMargin (Nat.cast_nonneg n)
  have hPaidModel :
      (1 + 1 / δ) * (∫ t in frozenTrimmedGeometricTest n, ‖G n t‖ ^ 2) ≤
        (δ / 4) * (n : ℝ) := by
    calc
      _ ≤ (1 + 1 / δ) * (ε * (n : ℝ)) := mul_le_mul_of_nonneg_left hModel hCoeff.le
      _ = ((1 + 1 / δ) * ε) * (n : ℝ) := by rw [mul_assoc]
      _ = _ := by rw [hScale]
  linarith only [hGeom.1, hCompare, hPaidResidual, hPaidModel]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.setIntegral_sq_le_weighted_residual_unit
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfFourthMomentMargin
