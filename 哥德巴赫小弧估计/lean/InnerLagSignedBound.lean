import LocalEvenDeletedPeakMass
import FejerShiftMeanSquare

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Positive component of the deviation in the direction tested by the moment.
A vanishing moment gives zero by the real-field division convention. -/
noncomputable def lagMomentPositiveProjection (m z : ℂ) : ℝ :=
  max 0 ((m * z).re / ‖m‖)

private theorem norm_mul_lagMomentPositiveProjection (m z : ℂ) :
    ‖m‖ * lagMomentPositiveProjection m z = max 0 ((m * z).re) := by
  by_cases hm : m = 0
  · simp [lagMomentPositiveProjection, hm]
  · unfold lagMomentPositiveProjection
    rw [mul_max_of_nonneg _ _ (norm_nonneg m), mul_zero, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hm)]

/-- Squared sum of the tapered positive projections on the retained shifts. -/
noncomputable def innerLagPositiveProjectionSquareSum (n : ℕ) (J : Finset ℕ)
    (Z : ℤ → ℂ) : ℝ :=
  let m := intervalWeightFourierMoment (shiftedFejerPowerSum (packetFejerMesh n) J 64)
  ∑ h ∈ innerNondivisibleDyadicPrimePairShifts n,
    ((1 - plateauLagWeight (packetBandRadius n / 2) h) * lagMomentPositiveProjection (m h) (Z h))^2

/-- The positive part of the signed test is bounded using Parseval and the
positive projection of each lag deviation onto its own selected-grid moment. -/
theorem taperedGridLagTest_inner_positive_part_sq_le (n : ℕ) (J : Finset ℕ) (Z : ℤ → ℂ)
    (hr : 0 < packetBandRadius n / 2)
    (hJ : J ⊆ range (packetFejerMesh n))
    (hMean : (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
      2 * (n : ℝ)^(-(3/25) : ℝ)) :
    (max 0 (taperedGridLagTest n J (innerNondivisibleDyadicPrimePairShifts n) Z))^2 ≤
      2 * (n : ℝ)^(-(3/25) : ℝ) * innerLagPositiveProjectionSquareSum n J Z := by
  let M := packetFejerMesh n
  let S := innerNondivisibleDyadicPrimePairShifts n
  let B : ℤ := 64 * ((M : ℤ) - 1)
  let m := intervalWeightFourierMoment (shiftedFejerPowerSum M J 64)
  let ρ (h : ℤ) := 1 - plateauLagWeight (packetBandRadius n / 2) h
  let q (h : ℤ) := ρ h * lagMomentPositiveProjection (m h) (Z h)
  have hρ (h : ℤ) : 0 ≤ ρ h := sub_nonneg.mpr (plateauWeight_between_zero_one hr h).2
  have hPoint (h : ℤ) : ρ h * (m h * Z h).re ≤ ‖m h‖ * q h := calc
    _ ≤ ρ h * max 0 ((m h * Z h).re) := mul_le_mul_of_nonneg_left (le_max_right _ _) (hρ h)
    _ = _ := by
      rw [← norm_mul_lagMomentPositiveProjection]
      dsimp only [q]
      ring
  have hSum : taperedGridLagTest n J S Z ≤ ∑ h ∈ S, ‖m h‖ * q h :=
    sum_le_sum (fun h _ => hPoint h)
  have hNonneg : 0 ≤ ∑ h ∈ S, ‖m h‖ * q h :=
    sum_nonneg (fun h _ => mul_nonneg (norm_nonneg _)
      (mul_nonneg (hρ h) (le_max_left 0 _)))
  have hSet : S ⊆ Icc (-B) B := by
    intro h hh
    have hMedium : h ∈ mediumEvenPrimeShifts n := (mem_filter.mp (mem_sdiff.mp hh).1).1
    exact (mem_filter.mp (mem_filter.mp hMedium).1).1
  have hMoment : (∑ h ∈ S, ‖m h‖^2) ≤ 2 * (n : ℝ)^(-(3/25) : ℝ) := calc
    _ ≤ ∑ h ∈ Icc (-B) B, ‖m h‖^2 :=
      sum_le_sum_of_subset_of_nonneg hSet (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (fejer_moment_sq_sum_le_mean (packetFejerMesh_pos n) J hJ).trans hMean
  change (max 0 (taperedGridLagTest n J S Z))^2 ≤
    2 * (n : ℝ)^(-(3/25) : ℝ) * ∑ h ∈ S, (q h)^2
  calc
    _ ≤ (∑ h ∈ S, ‖m h‖ * q h)^2 :=
      pow_le_pow_left₀ (le_max_left 0 _) (max_le hNonneg hSum) 2
    _ ≤ (∑ h ∈ S, ‖m h‖^2) * ∑ h ∈ S, (q h)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun h => ‖m h‖) q
    _ ≤ _ := mul_le_mul_of_nonneg_right hMoment (sum_nonneg fun _ _ => sq_nonneg _)

/-- A bound on the positive-projection square sum suffices for the desired
one-sided estimate of the signed test. -/
theorem taperedGridLagTest_inner_le_of_positive_projection_square_sum
    {n : ℕ} (hn : 0 < n) (J : Finset ℕ) (Z : ℤ → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hr : 0 < packetBandRadius n / 2)
    (hJ : J ⊆ range (packetFejerMesh n))
    (hMean : (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
      2 * (n : ℝ)^(-(3/25) : ℝ))
    (hSq : innerLagPositiveProjectionSquareSum n J Z ≤
      (η^2 / 2) * (n : ℝ)^(53/25 : ℝ) / (1 + Real.log n)^4) :
    taperedGridLagTest n J (innerNondivisibleDyadicPrimePairShifts n) Z ≤
      η * (n : ℝ) / (1 + Real.log n)^2 := by
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPos : 0 ≤ η * (n : ℝ) / (1 + Real.log n)^2 := by positivity
  have hEq : (2 * (n : ℝ)^(-(3/25) : ℝ)) *
      ((η^2/2) * (n : ℝ)^(53/25 : ℝ) / (1 + Real.log n)^4) =
        (η * (n : ℝ) / (1 + Real.log n)^2)^2 := by
    calc
      _ = η^2 * ((n : ℝ)^(-(3/25) : ℝ) * (n : ℝ)^(53/25 : ℝ)) /
          (1 + Real.log n)^4 := by ring
      _ = _ := by
        rw [← Real.rpow_add hx, show (-(3/25) : ℝ) + 53/25 = 2 by norm_num,
          Real.rpow_two, div_pow, mul_pow, ← pow_mul]
  have h₂ := (taperedGridLagTest_inner_positive_part_sq_le n J Z hr hJ hMean).trans
    ((mul_le_mul_of_nonneg_left hSq (by positivity)).trans_eq hEq)
  exact (le_max_right _ _).trans ((sq_le_sq₀ (le_max_left _ _) hPos).mp h₂)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.taperedGridLagTest_inner_positive_part_sq_le
#print axioms Goldbach.PrivateResearch.taperedGridLagTest_inner_le_of_positive_projection_square_sum
