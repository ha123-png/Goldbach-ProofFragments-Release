import FrozenOrbitArcBudgetCore
import FrozenShallowUnconditionalError
import DyadicLateTraceBand
import FrozenSignedBandScale

open Filter MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

theorem eventually_unconditional_frozen_orbit_arc_energy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
      let G := dyadicOrbitAvoid (shallowPacketDepth n) (smallOrbitBase n)
      (∫ t in D \ G, ‖frozenPrimeSpectrum n t‖^2) ≤ ε * n :=
  eventually_frozen_orbit_arc_energy_of_residual (fun _ h => eventually_frozenShallowUnconditionalError h) hε

/-- Without an analytic hypothesis, the two signed bands suffice on the
shallow orbit guard. The residual linear budget can be arbitrarily small. -/
theorem eventually_unconditional_frozen_two_signed_bands {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let k := length n
      let D := Set.Ioc (0:ℝ) 1 ∩ primeRowMask n
      let G := dyadicOrbitAvoid j (smallOrbitBase n)
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
        (∫ t in (D ∩ G) ∩ earlyPacketSet j, frozenPrimeCrossResidue n j t) +
        (∫ t in (0:ℝ)..1, (G ∩ latePacketSet k j).indicator
          (fun u => frozenPrimeTrace n j u-frozenPrimeTrace n k u) t) + ε*n := by
  have he : 0 < ε/2 := by positivity
  filter_upwards [eventually_unconditional_frozen_orbit_arc_energy he,
    eventually_frozenMask_dyadic_orbit_split smallOrbitBase smallOrbitBase_measurable,
    eventually_frozen_signed_band_scale he, eventually_shallowPacketDepth_le]
    with n hArc hSplit hScale hjk
  have hTail := guarded_lateTrace_le
    (dyadicOrbitAvoid_measurable (shallowPacketDepth n) (smallOrbitBase_measurable n)) n hjk
  dsimp only at hArc hSplit hScale ⊢
  linarith only [hArc,hSplit,hScale,hTail]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_unconditional_frozen_orbit_arc_energy
#print axioms Goldbach.PrivateResearch.eventually_unconditional_frozen_two_signed_bands
