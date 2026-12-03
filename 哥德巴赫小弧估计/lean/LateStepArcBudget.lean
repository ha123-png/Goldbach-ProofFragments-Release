import LateStepPeakMass
import ReducedPrimeEnergyTransport
import ReducedOfficialRadius

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- A return to the integer lattice gives a prime peak budget for the full
range of steps allowed by the official arc width. -/
theorem eventually_lateStep_peak_mass_of_reducedUnitArcEnergy {C : ℝ} (hC : 0 ≤ C)
    (hEnergy : ReducedUnitArcEnergyInput C) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D E : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
      E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
      ∀ (d : ℕ) (H : ℝ), 0 < d → 6 ≤ H → 8 * H * (d : ℝ) ≤ n →
      (∀ t ∈ E, ∃ z : ℕ, z ≤ d ∧ |(d : ℝ) * t - z| ≤ 1 / (8 * H)) →
      y * volume.real E ≤ 256 * C * n * (1 + Real.log (n : ℝ)) ^ 5 / H := by
  filter_upwards [eventually_step_peak_mass_le_reduced_prime_energy_up_to_n,
    eventually_ge_atTop (2 : ℕ)] with n hPeak hn
  intro y D E hy hResidual hSubset hMeas hDomain d H hd hH hWidth hReturns
  let L := 1 + Real.log (n : ℝ)
  let U := (n : ℝ) / (8 * H)
  have hH0 : 0 < H := by linarith
  have hScale : (1 : ℝ) ≤ 8 * H := by linarith only [hH]
  have hdN : (d : ℝ) ≤ n := by
    exact (le_mul_of_one_le_left (Nat.cast_nonneg d) hScale).trans hWidth
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hdU : (d : ℝ) ≤ U := by
    apply (le_div_iff₀ (by positivity : 0 < 8 * H)).mpr
    simpa only [mul_comm (d : ℝ)] using hWidth
  have hStep := hPeak y D E hy hResidual hSubset hMeas hDomain d H hd hdN hH0 hReturns
  have hLog : 1 + Real.log (d : ℝ) ≤ L :=
    add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hd) hdN)
  have hHeight : ∑ q ∈ d.divisors, (reducedStepArcHeight U d q : ℝ) ≤ 2 * (U * L) := by
    calc
      _ ≤ U * (1 + Real.log (d : ℝ)) + d := sum_reducedStepArcHeight_le hU hd
      _ ≤ U * L + U := add_le_add (mul_le_mul_of_nonneg_left hLog hU) hdU
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hL hU]
  have hEach (q : ℕ) (hq : q ∈ d.divisors) :
      reducedUnitArcEnergy n q (reducedStepArcHeight U d q) ≤
        C * L ^ 4 * (reducedStepArcHeight U d q : ℝ) := by
    have hq0 := Nat.pos_of_mem_divisors hq
    have hqd := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hq)
    have hqn := hqd.trans (Nat.cast_le.mp hdN)
    obtain ⟨hPos, hSmall, hWide⟩ := reducedOfficialRadius_bounds hq0 hqd hH hWidth
    rw [Nat.cast_add, Nat.cast_one] at hWide
    exact hEnergy n q _ hn hq0 hqn hPos hSmall hWide
  calc
    _ ≤ 1024 * ∑ q ∈ d.divisors, reducedUnitArcEnergy n q (reducedStepArcHeight U d q) := by
      rw [sum_reducedPrimeCellEnergy_eq_sum_reducedUnitArcEnergy] at hStep
      exact hStep
    _ ≤ 1024 * ∑ q ∈ d.divisors, C * L ^ 4 * (reducedStepArcHeight U d q : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hEach) (by norm_num)
    _ = 1024 * (C * L ^ 4 * ∑ q ∈ d.divisors, (reducedStepArcHeight U d q : ℝ)) := by
      simp only [mul_sum]
    _ ≤ 1024 * (C * L ^ 4 * (2 * (U * L))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHeight (by positivity)) (by norm_num)
    _ = _ := by
      change _ = 256 * C * (n : ℝ) * L ^ 5 / H
      dsimp only [U]
      ring

/-- The exact type of the available per-denominator theorem in
FrontierSqrtModulusArcBand. -/
def LateStepOfficialArcEnergy : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n q h : ℕ) [NeZero q], 2 ≤ n → q ≤ n →
    0 < GoldbachGRHArcs.radius n h q → GoldbachGRHArcs.radius n h q ≤ 1 / 24 →
    1 ≤ ((n + 1 : ℕ) : ℝ) * GoldbachGRHArcs.radius n h q →
    (∑ a : ZMod q, ∫ β in (-(GoldbachGRHArcs.radius n h q))..(GoldbachGRHArcs.radius n h q),
      ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
    C * (h : ℝ) * (Real.log (n : ℝ)) ^ 4

theorem lateStep_peak_mass_of_official_arc_energy (hOfficial : LateStepOfficialArcEnergy) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D E : Set ℝ),
        (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
        E ⊆ D → MeasurableSet E → E ⊆ Set.Icc 0 1 →
        ∀ (d : ℕ) (H : ℝ), 0 < d → 6 ≤ H → 8 * H * (d : ℝ) ≤ n →
        (∀ t ∈ E, ∃ z : ℕ, z ≤ d ∧ |(d : ℝ) * t - z| ≤ 1 / (8 * H)) →
        y * volume.real E ≤ B * n * (1 + Real.log (n : ℝ)) ^ 5 / H := by
  obtain ⟨C, hC, hEnergy⟩ := hOfficial
  have hTransfer := reducedUnitArcEnergyInput_of_official_spectrum hC.le hEnergy
  have hBudget := eventually_lateStep_peak_mass_of_reducedUnitArcEnergy (by positivity) hTransfer
  refine ⟨256 * (2 * C), by positivity, hBudget⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_lateStep_peak_mass_of_reducedUnitArcEnergy
#print axioms Goldbach.PrivateResearch.lateStep_peak_mass_of_official_arc_energy
