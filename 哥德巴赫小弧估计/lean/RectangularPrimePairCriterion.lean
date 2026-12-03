import RectangularPairCorrection

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

theorem signed_moment_sum_le_of_difference (S : Finset ℤ) (ρ : ℤ → ℝ)
    (m A B : ℤ → ℂ) (hρ : ∀ h ∈ S, 0 ≤ ρ h ∧ ρ h ≤ 1) :
    (∑ h ∈ S, ρ h * (m h * A h).re) ≤ (∑ h ∈ S, ρ h * (m h * B h).re) +
      ∑ h ∈ S, ‖m h * (A h - B h)‖ := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro h hh
  have hi : m h * A h = m h * B h + m h * (A h - B h) := by ring
  rw [hi,Complex.add_re,mul_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ρ h * ‖m h * (A h - B h)‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hρ h hh).1
    _ ≤ 1 * ‖m h * (A h - B h)‖ := mul_le_mul_of_nonneg_right (hρ h hh).2 (norm_nonneg _)
    _ = _ := one_mul _

theorem eventually_limiting_prime_pair_le_rectangular {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ,
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      limitingPrimePairError n J ≤ ε*n/(1+Real.log n)^2 + rectangularWeightedPrimePairError n J := by
  filter_upwards [eventually_rectangular_pair_correction_le,
    eventually_fejer_supported_count_perturbation_le (by norm_num : (0:ℝ)<9)
      (by norm_num : (27/50:ℝ)<3/5) hε,eventually_packetBand_halfRadius_scale]
    with n hCorr hPert hR J hMean
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  let S := mediumEvenPrimeShifts n
  let ρ (h : ℤ) := 1-plateauLagWeight (packetBandRadius n/2) h
  let A (h : ℤ) := (oddPrimeLogShift n h:ℂ) - ((n:ℂ)-(↑|h|:ℂ))*infiniteMangoldtCorrelation h
  let B := rectangularPrimePairDeviation n
  have hSupport : S ⊆ Icc (-(64*((packetFejerMesh n:ℤ)-1))) (64*((packetFejerMesh n:ℤ)-1)) :=
    fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  have hAbs := hPert J S (fun h => A h-B h) hMean hSupport hCorr
  have hρ (h : ℤ) (_ : h∈S) : 0 ≤ ρ h ∧ ρ h ≤ 1 := by
    obtain ⟨hlo,hhi⟩ := plateauWeight_between_zero_one hR.1 h
    exact ⟨sub_nonneg.mpr hhi,sub_le_self _ hlo⟩
  exact (signed_moment_sum_le_of_difference S ρ (intervalWeightFourierMoment w) A B hρ).trans
    ((add_le_add le_rfl hAbs).trans_eq (add_comm _ _))

/-- This peak bound uses the classical rectangular shift sum with no endpoint
or prime-power correction. The grid still comes from the original peak set. -/
theorem eventually_rectangularPrimePairError_controls_peak_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        (1/4:ℝ)^64 * (y * volume.real D) ≤
          256*(ε*n/(1+Real.log n)^2 + rectangularWeightedPrimePairError n J) := by
  filter_upwards [eventually_limitingPrimePairError_controls_peak_mass (half_pos hε),
    eventually_limiting_prime_pair_le_rectangular (half_pos hε)] with n hGrid hSub y D hy hD hWin hPeak
  obtain ⟨J,hJ,hBack,hMean,hE⟩ := hGrid y D hy hD hWin hPeak
  refine ⟨J,hJ,hBack,hMean,hE.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (ε/2)*n/(1+Real.log n)^2 + ((ε/2)*n/(1+Real.log n)^2+rectangularWeightedPrimePairError n J) :=
      add_le_add le_rfl (hSub J hMean)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_limiting_prime_pair_le_rectangular
#print axioms Goldbach.PrivateResearch.eventually_rectangularPrimePairError_controls_peak_mass
