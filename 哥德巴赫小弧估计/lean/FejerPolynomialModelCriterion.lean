import FejerMangoldtModelCriterion
import FejerCenterAverageBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

theorem eventually_polynomial_mangoldt_shift_error_controls_peak_mass (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        ∀ Q : ℕ, (Q:ℝ) ≤ (n:ℝ)^A →
          (1/4:ℝ)^64 * (y * volume.real D) ≤
            256*(ε*n/(1+Real.log n)^2 + fejerMangoldtShiftError n (packetFejerMesh n) Q J) := by
  filter_upwards [eventually_exists_fejer_mangoldt_peak_cover,
    eventually_nearRoot_mangoldt_center_model_budget A hε] with n hSet hModel
  intro y D hy hD hWin hPeak
  obtain ⟨J,hJ,hBack,hMean,hE⟩ := hSet y D hy hD hWin hPeak
  refine ⟨J,hJ,hBack,hMean,?_⟩
  intro Q hQ
  have hBound := hModel D J Q hQ hJ (fun t ht => (hWin ht).2) (fun t ht => by
    obtain ⟨a,q,hq,hLo,hHi,hC,hA,_⟩ := hPeak t ht
    exact ⟨a,q,hq,hLo,hHi,hC,hA⟩) hBack hMean
  rw [weighted_mangoldt_energy_eq_model_add_error n _ Q J] at hE
  apply hE.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add ((Complex.re_le_norm _).trans hBound) le_rfl

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_polynomial_mangoldt_shift_error_controls_peak_mass
