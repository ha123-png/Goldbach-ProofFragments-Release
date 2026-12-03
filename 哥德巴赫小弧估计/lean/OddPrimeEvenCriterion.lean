import OddPrimeEvenError
import OddPrimeDiagonalBudget

open MeasureTheory Filter Finset

namespace Goldbach.PrivateResearch

/-- The middle-height measure budget now requires only a signed error of
the genuine odd prime pairs at nonzero even shifts. -/
theorem eventually_oddPrime_even_error_controls_peak_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        ∀ Q : ℕ, 2*(Q:ℝ) ≤ (n:ℝ)^(1/500:ℝ) →
          (1/4:ℝ)^64 * (y * volume.real D) ≤
            256*(ε*n/(1+Real.log n)^2 + oddPrimeFejerEvenError n (packetFejerMesh n) Q J) := by
  filter_upwards [eventually_exists_fejer_oddPrime_peak_cover,
    eventually_nearRoot_smallDenominatorMangoldtCorrelation_parity_budget (half_pos hε),
    eventually_oddPrime_fejer_diagonal_le (half_pos hε)] with n hSet hModel hDiag
  intro y D hy hD hWin hPeak
  obtain ⟨J,hJ,hBack,hMean,hE⟩ := hSet y D hy hD hWin hPeak
  refine ⟨J,hJ,hBack,hMean,?_⟩
  intro Q hQ
  have hBound := (hModel D J hJ (fun t ht => by
    obtain ⟨a,q,hq,hLo,hHi,hC,hA,_⟩ := hPeak t ht
    exact ⟨a,q,hq,hLo,hHi,hC,hA⟩) hBack hMean Q hQ).2
  have hReal := (Complex.re_le_norm _).trans hBound
  have hDiag' := hDiag _ hMean
  simp only [intervalWeightFourierMoment_zero,intervalIntegral.integral_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re] at hDiag'
  apply hE.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (oddPrime_fejer_energy_le_even_error n _ Q (packetFejerMesh_pos n) J).trans
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ (ε/2)*n/(1+Real.log n)^2 + (ε/2)*n/(1+Real.log n)^2 := add_le_add hDiag' hReal
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_oddPrime_even_error_controls_peak_mass
