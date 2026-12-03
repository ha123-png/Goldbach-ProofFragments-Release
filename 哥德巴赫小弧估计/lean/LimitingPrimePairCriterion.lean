import TaperedPrimePairCriterion
import PrimePairModelSubstitution
import FejerMangoldtCorrelationLimit

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

noncomputable def mediumEvenPrimeShifts (n : ℕ) : Finset ℤ :=
  (evenFejerShifts (packetFejerMesh n)).filter
    (fun h : ℤ => ((packetBandRadius n/2:ℕ):ℤ) < |h|)

/-- Only the genuine odd-prime-pair error against the limit of the
Ramanujan sums remains; all weights are fixed by n and the chosen grid. -/
noncomputable def limitingPrimePairError (n : ℕ) (J : Finset ℕ) : ℝ :=
  signedPrimePairErrorWithModel n (packetFejerMesh n) J (mediumEvenPrimeShifts n)
    (fun h => 1-plateauLagWeight (packetBandRadius n/2) h) infiniteMangoldtCorrelation

theorem eventually_mediumEvenPrimeShifts_range :
    ∀ᶠ n : ℕ in atTop, ∀ h ∈ mediumEvenPrimeShifts n,
      Even h ∧ (n:ℝ)^(23/100:ℝ)/3 < (h.natAbs:ℝ) ∧ (h.natAbs:ℝ) ≤ (n:ℝ)^(13/25:ℝ) := by
  filter_upwards [eventually_packetBand_halfRadius_scale,eventually_packetFejer_bandwidth_le_rpow]
    with n hR hB h hh
  have hmid := mem_filter.mp hh
  have hev := mem_filter.mp hmid.1
  have hl : ((packetBandRadius n/2:ℕ):ℤ) < (h.natAbs:ℤ) := by
    rw [Nat.cast_natAbs]; exact hmid.2
  have hu : (h.natAbs:ℤ) ≤ 64*((packetFejerMesh n:ℤ)-1) := by
    rw [Nat.cast_natAbs]; exact abs_le.mpr (mem_Icc.mp hev.1)
  have huReal := (Int.cast_le (R := ℝ)).mpr hu
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_ofNat] at huReal
  exact ⟨hev.2,hR.2.1.trans_lt (by exact_mod_cast hl),huReal.trans hB⟩

theorem eventually_finite_tapered_error_le_limiting {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ,
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      taperedPrimePairError n (packetFejerMesh n) n (packetBandRadius n/2) J ≤
        ε*n/(1+Real.log n)^2 + limitingPrimePairError n J := by
  obtain ⟨C,hC,hTail⟩ := norm_smallDenominatorMangoldtCorrelation_infinite_sub_at_n_le
  filter_upwards [eventually_fejer_supported_model_perturbation_le hC
    (by norm_num : (2/5:ℝ)<23/50) hε,eventually_packetBand_halfRadius_scale,
    eventually_mediumEvenPrimeShifts_range,eventually_ge_atTop (1:ℕ)]
    with n hPert hR hRange hn J hMean
  let M := packetFejerMesh n
  let r := packetBandRadius n/2
  let S := mediumEvenPrimeShifts n
  let ρ (h : ℤ) := 1-plateauLagWeight r h
  let F := smallDenominatorMangoldtCorrelation n
  let G := infiniteMangoldtCorrelation
  have hSupport : S ⊆ Icc (-(64*((M:ℤ)-1))) (64*((M:ℤ)-1)) :=
    fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  have hNorm := hPert J S (fun h => G h-F h) hMean hSupport (fun h hh =>
    hTail n h hn (fun hz => by
      have hp := (mem_filter.mp hh).2
      change ((r:ℕ):ℤ) < |h| at hp
      rw [hz,abs_zero] at hp
      omega) (hRange h hh).2.2)
  have hρ (h : ℤ) (_ : h∈S) : 0 ≤ ρ h ∧ ρ h ≤ 1 := by
    obtain ⟨hlo,hhi⟩ := plateauWeight_between_zero_one hR.1 h
    exact ⟨sub_nonneg.mpr hhi,sub_le_self _ hlo⟩
  have hCmp := signedPrimePairErrorWithModel_le n M J S ρ F G hρ
  change signedPrimePairErrorWithModel n M J S ρ F ≤ ε*n/(1+Real.log n)^2 +
    signedPrimePairErrorWithModel n M J S ρ G
  exact hCmp.trans ((add_le_add le_rfl hNorm).trans_eq (add_comm _ _))

/-- Middle-height near-root peaks reduced directly to the weighted error
in the actual classical shifted pair counts on a finite set of even shifts. -/
theorem eventually_limitingPrimePairError_controls_peak_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        (1/4:ℝ)^64 * (y * volume.real D) ≤
          256*(ε*n/(1+Real.log n)^2 + limitingPrimePairError n J) := by
  filter_upwards [eventually_tapered_primePair_error_controls_peak_mass 1 (half_pos hε),
    eventually_finite_tapered_error_le_limiting (half_pos hε)] with n hGrid hSub y D hy hD hWin hPeak
  obtain ⟨J,hJ,hBack,hMean,hE⟩ := hGrid y D hy hD hWin hPeak
  refine ⟨J,hJ,hBack,hMean,?_⟩
  apply (hE n (by rw [Real.rpow_one])).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (ε/2)*n/(1+Real.log n)^2 + ((ε/2)*n/(1+Real.log n)^2+limitingPrimePairError n J) :=
      add_le_add le_rfl (hSub J hMean)
    _ = _ := by ring

/-- This last implication has the numerical measure budget of the original
middle-height reduction. Its sole remaining numerical input tests the
actual pair error against the limiting singular-series model. -/
theorem eventually_limitingPrimePairError_suffices {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (256*(ε*n/(1+Real.log n)^2 + limitingPrimePairError n J) ≤
          (1/4:ℝ)^64 * ((n:ℝ)/(6400000*(1+Real.log n)^2)) →
        y*volume.real D ≤ (n:ℝ)/(6400000*(1+Real.log n)^2)) := by
  filter_upwards [eventually_limitingPrimePairError_controls_peak_mass hε] with n hG y D hy hD hWin hPeak
  obtain ⟨J,hJ,_,_,hMass⟩ := hG y D hy hD hWin hPeak
  refine ⟨J,hJ,fun h => ?_⟩
  have hScaled := hMass.trans h
  linarith only [hScaled]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_mediumEvenPrimeShifts_range
#print axioms Goldbach.PrivateResearch.eventually_finite_tapered_error_le_limiting
#print axioms Goldbach.PrivateResearch.eventually_limitingPrimePairError_controls_peak_mass
#print axioms Goldbach.PrivateResearch.eventually_limitingPrimePairError_suffices
