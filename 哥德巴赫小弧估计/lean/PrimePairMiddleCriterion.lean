import OddPrimeSparseCriterion
import FejerParityCenterModel

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The remaining signed error for ordinary odd primes has neither zero,
odd, nor short shifts. The geometric bandwidth is independent of Q. -/
noncomputable def primePairMiddleError (n Q : ℕ) (J : Finset ℕ) : ℝ :=
  let M := packetFejerMesh n
  (∑ h ∈ ((evenFejerShifts M).erase 0).filter
    (fun h : ℤ => (n:ℝ)^(11/100:ℝ) < (|h|:ℝ)), weightedOddPrimeError n M Q J h).re

theorem eventually_primePairMiddleError_controls_peak_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        ∀ Q : ℕ, Q ≤ n →
          (1/4:ℝ)^64 * (y * volume.real D) ≤
            256*(ε*n/(1+Real.log n)^2 + primePairMiddleError n Q J) := by
  let η := ε/3
  have hη : 0 < η := div_pos hε (by norm_num)
  filter_upwards [eventually_exists_fejer_oddPrime_peak_cover,
    eventually_nearRoot_mangoldt_center_model_parity_budget 1 hη,
    eventually_oddPrime_fejer_diagonal_le hη,eventually_oddPrime_even_error_remove_short hη]
    with n hSet hModel hDiag hShort
  intro y D hy hD hWin hPeak
  obtain ⟨J,hJ,hBack,hMean,hE⟩ := hSet y D hy hD hWin hPeak
  refine ⟨J,hJ,hBack,hMean,?_⟩
  intro Q hQ
  have hQR : (Q:ℝ) ≤ (n:ℝ)^(1:ℝ) := by simpa only [Real.rpow_one] using (Nat.cast_le.mpr hQ : (Q:ℝ)≤n)
  have hBound := (hModel D J Q hQR hJ (fun t ht => (hWin ht).2) (fun t ht => by
    obtain ⟨a,q,hq,hLo,hHi,hC,hA,_⟩ := hPeak t ht
    exact ⟨a,q,hq,hLo,hHi,hC,hA⟩) hBack hMean).2
  have hReal := (Complex.re_le_norm _).trans hBound
  have hDiag' := hDiag _ hMean
  simp only [intervalWeightFourierMoment_zero,intervalIntegral.integral_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re] at hDiag'
  have hs := hShort Q J hQ hMean
  apply hE.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (oddPrime_fejer_energy_le_even_error n _ Q (packetFejerMesh_pos n) J).trans
  calc
    _ ≤ (η*n/(1+Real.log n)^2 + η*n/(1+Real.log n)^2) +
        (η*n/(1+Real.log n)^2 + primePairMiddleError n Q J) :=
      add_le_add (add_le_add hDiag' hReal) hs
    _ = _ := by dsimp only [η]; ring

/-- In particular one may take the denominator cutoff to be n, without any
loss from the rational model. Only the indicated signed estimate is assumed. -/
theorem eventually_primePairMiddleError_suffices {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (256*(ε*n/(1+Real.log n)^2 + primePairMiddleError n n J) ≤
          (1/4:ℝ)^64 * ((n:ℝ)/(6400000*(1+Real.log n)^2)) →
        y*volume.real D ≤ (n:ℝ)/(6400000*(1+Real.log n)^2)) := by
  filter_upwards [eventually_primePairMiddleError_controls_peak_mass hε] with n hGrid y D hy hD hWin hPeak
  obtain ⟨J,hJ,_,_,hE⟩ := hGrid y D hy hD hWin hPeak
  refine ⟨J,hJ,fun h => ?_⟩
  have hCharge := (hE n le_rfl).trans h
  linarith only [hCharge]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_primePairMiddleError_controls_peak_mass
#print axioms Goldbach.PrivateResearch.eventually_primePairMiddleError_suffices
