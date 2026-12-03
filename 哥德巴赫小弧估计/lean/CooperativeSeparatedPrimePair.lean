import DyadicDivisibleShiftBudget
import DyadicRemainderUnderGRH
import SeparatedFejerGrid

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Combines divisible-shift bound with 
return-arc estimate. Each selected grid numerator passes the explicit
integer step separation test and is witnessed by an actual non-return peak. -/
theorem eventually_separated_grid_sparse_shifts_control_peaks
    (hGRH : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601/20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, SeparatedPacketGridPoint n j) ∧
        (∀ j ∈ J, ∃ x ∈ D \ dyadicReturnSet (dyadicStepLength n) (dyadicStepArcHeight n),
          ∃ z : ℤ, |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤
            1 / (packetFejerMesh n : ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2 * (n:ℝ)^(-(3/25):ℝ) ∧
        (1/4:ℝ)^64 * (y * volume.real D) ≤ 512 * (ε*n/(1+Real.log n)^2 +
          rectangularDyadicWeightedPrimePairError_withoutDivisible n J (logCutoffDyadicDepth n)
            (sparseDyadicShiftModulus n)) := by
  filter_upwards [eventually_dyadicReturn_remainder_under_grh hGRH (half_pos hε),
    eventually_logCutoff_dyadicPrimePairError_withoutDivisible_controls_peak_mass (half_pos hε),
    eventually_grid_separated_of_nonreturn_witness] with n hReturn hSparse hGrid
  intro y D hy hD hWindow hPeaks
  let R := dyadicReturnSet (dyadicStepLength n) (dyadicStepArcHeight n)
  have hFull := hReturn y D hy hD (fun x hx =>
    ⟨(hWindow hx).1.1.le, (hWindow hx).1.2⟩) hPeaks
  have hSmall := hSparse y (D \ R) hy (hD.diff (measurableSet_dyadicReturnSet _ _))
    (fun _ hx => hWindow hx.1) (fun x hx => hPeaks x hx.1)
  obtain ⟨J,hJ,hBack,hMean,hLess⟩ := hSmall
  refine ⟨J,hJ,?_,hBack,hMean,?_⟩
  · intro j hj
    obtain ⟨x,hx,z,hz⟩ := hBack j hj
    exact hGrid j x z hx.2 hz
  · let e := ε/2*(n:ℝ)/(1+Real.log n)^2
    let c := (1/4:ℝ)^64
    have hc : 0 ≤ c := by norm_num [c]
    have hc' : c ≤ 512 := by norm_num [c]
    have he : 0 ≤ e := by dsimp only [e]; positivity
    change y * volume.real D ≤ e + y * volume.real (D \ R) at hFull
    change c * (y * volume.real (D \ R)) ≤ 512 * (e + _) at hLess
    have hPaid := mul_le_mul_of_nonneg_right hc' he
    have hWhole := mul_le_mul_of_nonneg_left hFull hc
    rw [mul_add] at hWhole
    change c * (y * volume.real D) ≤ 512 * (ε*n/(1+Real.log n)^2 + _)
    rw [show ε*n/(1+Real.log n)^2 = 2*e by dsimp only [e]; ring]
    linarith only [hWhole,hLess,hPaid]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_separated_grid_sparse_shifts_control_peaks
