import DyadicReturnRemainder
import ReducedPrimeEnergyTransport
import SpectrumUnderGRH

open Filter MeasureTheory

namespace Goldbach.PrivateResearch

/-- The only analytic premise is the GRH statement used by the research station. -/
theorem eventually_dyadicReturn_remainder_under_grh (hGRH : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601/20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      let R := dyadicReturnSet (dyadicStepLength n) (dyadicStepArcHeight n)
      y * volume.real D ≤ ε * n / (1 + Real.log n)^2 + y * volume.real (D \ R) := by
  let _ : Fact Goldbach.GRH := ⟨hGRH⟩
  obtain ⟨C, hC, hSpect⟩ := SpectrumUnderGRH.per_denominator_energy_l2
  exact eventually_dyadicReturn_remainder_peak_mass_of_reducedUnitArcEnergy
    (mul_nonneg (by norm_num) hC.le) hε (reducedUnitArcEnergyInput_of_official_spectrum hC.le hSpect)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_dyadicReturn_remainder_under_grh
