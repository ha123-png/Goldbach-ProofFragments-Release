import FejerMangoldtShifts
import FejerSmallCenterModel
import PrimeFejerPeakTransfer

open MeasureTheory Filter Finset

namespace Goldbach.PrivateResearch

/-- Error of the actual two-point Mangoldt correlation against the finite
singular series, tested with the moments of the selected grid weight. -/
noncomputable def fejerMangoldtShiftError (n M Q : ℕ) (J : Finset ℕ) : ℝ :=
  let B : ℤ := 64*((M:ℤ)-1)
  (∑ h ∈ Icc (-B) B, intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h *
    ((mangoldtShift n h:ℂ)-((n:ℂ)-(↑|h|:ℂ))*smallDenominatorMangoldtCorrelation Q h)).re

theorem weighted_mangoldt_energy_eq_model_add_error (n M Q : ℕ) (J : Finset ℕ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64*((M:ℤ)-1)
    (∫ t in (0:ℝ)..1, w t *
      ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2) =
      (∑ h ∈ Icc (-B) B, ((n:ℂ)-(↑|h|:ℂ)) *
        (intervalWeightFourierMoment w h * smallDenominatorMangoldtCorrelation Q h)).re +
      fejerMangoldtShiftError n M Q J := by
  dsimp only
  rw [integral_fejerPow64_mangoldt_eq_shift_pair,fejerMangoldtShiftError,← Complex.add_re,
    ← Finset.sum_add_distrib]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- Each point is an actual Mangoldt residual peak on at least one of the
specified near-square-root arcs. -/
def HasNearRootResidualPeaks (n : ℕ) (y : ℝ) (D : Set ℝ) : Prop :=
  ∀ t ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n/(1+Real.log n)^8 ≤ (q:ℝ) ∧
    (q:ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n) ∧
    y/64 < ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
      nearRootRationalModel n q (t-(a:ℝ)/q)‖^2

/-- Direct connection to ordinary shifted Mangoldt correlations. A single
grid for the actual peak set works for every permitted singular-series cutoff. -/
theorem eventually_mangoldt_shift_error_controls_peak_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        ∀ Q : ℕ, (Q:ℝ) ≤ (n:ℝ)^(1/500:ℝ) →
          (1/4:ℝ)^64 * (y * volume.real D) ≤
            256*(ε*n/(1+Real.log n)^2 + fejerMangoldtShiftError n (packetFejerMesh n) Q J) := by
  filter_upwards [eventually_exists_fejer_mangoldt_peak_cover,
    eventually_nearRoot_smallDenominatorMangoldtCorrelation_budget hε] with n hSet hModel
  intro y D hy hD hWin hPeak
  obtain ⟨J,hJ,hBack,hMean,hE⟩ := hSet y D hy hD hWin hPeak
  refine ⟨J,hJ,hBack,hMean,?_⟩
  intro Q hQ
  have hBound := hModel D J hJ (fun t ht => by
    obtain ⟨a,q,hq,hLo,hHi,hC,hA,_⟩ := hPeak t ht
    exact ⟨a,q,hq,hLo,hHi,hC,hA⟩) hBack hMean Q hQ
  rw [weighted_mangoldt_energy_eq_model_add_error n _ Q J] at hE
  apply hE.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (Complex.re_le_norm _ |>.trans hBound) le_rfl

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.weighted_mangoldt_energy_eq_model_add_error
#print axioms Goldbach.PrivateResearch.eventually_mangoldt_shift_error_controls_peak_mass
