import FrozenOrbitArcBudgetCore
import FrozenOrbitResidueError

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

/-- The all-radius residue bound is one sufficient input at the shallow depth. -/
theorem eventually_frozen_orbit_arc_energy (hGRH : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
      let G := dyadicOrbitAvoid (shallowPacketDepth n) (smallOrbitBase n)
      (∫ t in D \ G, ‖frozenPrimeSpectrum n t‖^2) ≤ ε * n := by
  apply eventually_frozen_orbit_arc_energy_of_residual _ hε
  intro δ hδ
  obtain ⟨C,hC,hVariance⟩ := frozenOrbitResidueError_of_GRH hGRH
  filter_upwards [eventually_orbit_residual_scale hC.le hδ] with n hScale
  obtain ⟨hn,hPn,hr48,_,hCost⟩ := hScale
  let W := (frozenOrbitHeight n : ℝ)
  let r := W/(n:ℝ)
  let P := orbitDepthCutoff n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr : 0 ≤ r := by dsimp [r,W]; positivity
  apply (hVariance n P r hn hPn hr hr48).trans
  dsimp only [r]
  rw [show 2*C*(W/(n:ℝ))*(n:ℝ) = 2*C*W by field_simp]
  exact hCost

/-- After accounting for the swept arcs, only the early cross-residue series
and the late same-residue trace enter the energy bound. -/
theorem eventually_frozen_two_residue_budgets (hGRH : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
      let G := dyadicOrbitAvoid j (smallOrbitBase n)
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
        (∫ t in (D ∩ G) ∩ earlyPacketSet j, frozenPrimeCrossResidue n j t) +
        (∫ t in (0 : ℝ)..1, (G ∩ latePacketSet (length n) j).indicator (frozenPrimeTrace n j) t) +
        ε * n + (n : ℝ)/(1+Real.log n)^5 := by
  filter_upwards [eventually_frozen_orbit_arc_energy hGRH hε,
    eventually_frozenMask_dyadic_orbit_split smallOrbitBase smallOrbitBase_measurable] with n hArc hSplit
  dsimp only at hArc hSplit ⊢
  linarith only [hArc, hSplit]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozen_orbit_arc_energy
#print axioms Goldbach.PrivateResearch.eventually_frozen_two_residue_budgets
