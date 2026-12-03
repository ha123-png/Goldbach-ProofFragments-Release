import LimitingPrimePairCriterion
import FejerShiftMeanSquare

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The unweighted mean-square test here is solely about the ordinary
odd-prime correlations at the surviving even shifts. -/
noncomputable def mediumPairErrorSquareSum (n : ℕ) : ℝ :=
  ∑ h ∈ mediumEvenPrimeShifts n, ‖(oddPrimeLogShift n h:ℂ) -
    ((n:ℂ)-(↑|h|:ℂ))*infiniteMangoldtCorrelation h‖^2

theorem eventually_limitingPrimePairError_sq_le :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ), J ⊆ range (packetFejerMesh n) →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2*(n:ℝ)^(-(3/25):ℝ) →
      (limitingPrimePairError n J)^2 ≤ 2*(n:ℝ)^(-(3/25):ℝ)*mediumPairErrorSquareSum n := by
  filter_upwards [eventually_packetBand_halfRadius_scale] with n hScale J hJ hMean
  let M := packetFejerMesh n
  let r := packetBandRadius n/2
  let S := mediumEvenPrimeShifts n
  let B : ℤ := 64*((M:ℤ)-1)
  let w := shiftedFejerPowerSum M J 64
  let ρ (h : ℤ) := 1-plateauLagWeight r h
  let E (h : ℤ) := (oddPrimeLogShift n h:ℂ) -
    ((n:ℂ)-(↑|h|:ℂ))*infiniteMangoldtCorrelation h
  let m := intervalWeightFourierMoment w
  have hElem (h : ℤ) : |ρ h * (m h * E h).re| ≤ ‖m h‖ * ‖E h‖ := by
    obtain ⟨hlo,hhi⟩ := plateauWeight_between_zero_one hScale.1 h
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hhi),← norm_mul]
    calc
      _ ≤ 1 * |(m h * E h).re| := mul_le_mul_of_nonneg_right (sub_le_self _ hlo) (abs_nonneg _)
      _ ≤ _ := (one_mul _).le.trans (Complex.abs_re_le_norm _)
  have hAbs : |limitingPrimePairError n J| ≤ ∑ h ∈ S, ‖m h‖ * ‖E h‖ :=
    (Finset.abs_sum_le_sum_abs (fun h => ρ h * (m h * E h).re) S).trans (sum_le_sum fun h _ => hElem h)
  have hSet : S ⊆ Icc (-B) B := fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  have hPower : (∑ h ∈ S, ‖m h‖^2) ≤ 2*(n:ℝ)^(-(3/25):ℝ) := calc
    _ ≤ ∑ h ∈ Icc (-B) B, ‖m h‖^2 := sum_le_sum_of_subset_of_nonneg hSet (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (fejer_moment_sq_sum_le_mean (packetFejerMesh_pos n) J hJ).trans hMean
  calc
    _ = |limitingPrimePairError n J|^2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq S (fun h => ‖m h‖) (fun h => ‖E h‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right hPower (sum_nonneg fun _ _ => sq_nonneg _)

theorem eventually_limitingPrimePairError_le_of_square_sum {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ), J ⊆ range (packetFejerMesh n) →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2*(n:ℝ)^(-(3/25):ℝ) →
      mediumPairErrorSquareSum n ≤ (η^2/2)*(n:ℝ)^(53/25:ℝ)/(1+Real.log n)^4 →
      |limitingPrimePairError n J| ≤ η*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_limitingPrimePairError_sq_le,eventually_ge_atTop (1:ℕ)] with n hN hn J hJ hMean hSq
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hPos : 0 ≤ η*n/(1+Real.log n)^2 := by positivity
  have hEq : (2*(n:ℝ)^(-(3/25):ℝ))*((η^2/2)*(n:ℝ)^(53/25:ℝ)/(1+Real.log n)^4) =
      (η*n/(1+Real.log n)^2)^2 := by
    calc
      _ = η^2*((n:ℝ)^(-(3/25):ℝ)*(n:ℝ)^(53/25:ℝ))/(1+Real.log n)^4 := by ring
      _ = _ := by
        rw [← Real.rpow_add hx,show (-(3/25):ℝ)+53/25=2 by norm_num,Real.rpow_two,
          div_pow,mul_pow,← pow_mul]
  have h2 := (hN J hJ hMean).trans ((mul_le_mul_of_nonneg_left hSq (by positivity)).trans_eq hEq)
  rw [← sq_abs] at h2
  exact (sq_le_sq₀ (abs_nonneg _) hPos).mp h2

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_limitingPrimePairError_sq_le
#print axioms Goldbach.PrivateResearch.eventually_limitingPrimePairError_le_of_square_sum
