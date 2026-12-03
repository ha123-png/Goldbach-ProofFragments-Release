import DyadicWordCellCriterion
import Conjectures.Goldbach.FrontierGrhMediumZones

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Transfer an estimate on the official residue-class spectrum to the true prime
windows. The factor two accounts for the two endpoint representatives at q=1. -/
theorem reducedUnitArcEnergyInput_of_official_spectrum {C : ℝ} (hC : 0 ≤ C)
    (hOfficial : ∀ (n q h : ℕ) [NeZero q], 2 ≤ n → q ≤ n →
      0 < GoldbachGRHArcs.radius n h q → GoldbachGRHArcs.radius n h q ≤ 1/24 →
      1 ≤ ((n+1 : ℕ) : ℝ) * GoldbachGRHArcs.radius n h q →
      (∑ a : ZMod q, ∫ β in (-(GoldbachGRHArcs.radius n h q))..(GoldbachGRHArcs.radius n h q),
        ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2) ≤
        C * (h:ℝ) * (Real.log (n:ℝ))^4) :
    ReducedUnitArcEnergyInput (2*C) := by
  intro n q h hn hq hqn R hr hsmall hwide
  let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let r := GoldbachGRHArcs.radius n h q
  let E (a : ZMod q) := ∫ β in (-r)..r,
    ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2
  have hE (a : ZMod q) : 0 ≤ E a :=
    intervalIntegral.integral_nonneg (by change -R ≤ R; linarith only [hr])
      (fun _ _ => sq_nonneg _)
  have hKernel (β : ℝ) : GoldbachGRHKernel.kernel n β = sharpUnitExpSum n β := by
    unfold GoldbachGRHKernel.kernel GoldbachWindow.poly sharpUnitExpSum GoldbachFourthMoment.phase
    simp only [one_mul]
  have hCell (a : ℕ) (ha : a ∈ (range (q+1)).filter (fun a => a.Coprime q)) :
      (∫ t in Set.Icc ((a:ℝ)/q - R) ((a:ℝ)/q + R),
        ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a:ℝ)/q)‖^2) = E (a:ZMod q) := by
    let G (β : ℝ) := ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff (a:ZMod q)) β‖^2
    have hUnit := (ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2
    have hPt (t : ℝ) : G (t - (a:ℝ)/q) =
        ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a:ℝ)/q)‖^2 := by
      have hc : (a:ℝ)/q + (t - (a:ℝ)/q) = t := by ring
      unfold G
      rw [GoldbachGRHAnalytic.shifted_error_eq, GoldbachGRHWindow.additiveModel_eq_moebius _ hUnit,
        hKernel, hc]
      rfl
    have h := GoldbachGRHArcTransport.arc_integral n h (q,a) G
    rw [GoldbachGRHArcs.arc_eq_Icc] at h
    change (∫ t in Set.Icc ((a:ℝ)/q - R) ((a:ℝ)/q + R), G (t-(a:ℝ)/q)) = E (a:ZMod q) at h
    simpa only [hPt] using h
  have hSum := GoldbachGRHArcs.sum_numerators_le_real q E hE
  have hBound := hOfficial n q h hn hqn hr hsmall (by
    rw [Nat.cast_add, Nat.cast_one]
    exact hwide)
  have hLog : (Real.log (n:ℝ))^4 ≤ (1 + Real.log (n:ℝ))^4 :=
    pow_le_pow_left₀ (Real.log_natCast_nonneg n) (by linarith) _
  calc
    reducedUnitArcEnergy n q h = ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), E (a:ZMod q) :=
      sum_congr rfl hCell
    _ ≤ 2 * (∑ a : ZMod q, E a) := hSum
    _ ≤ 2 * (C * (h:ℝ) * (Real.log (n:ℝ))^4) := mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ ≤ 2 * (C * (h:ℝ) * (1 + Real.log (n:ℝ))^4) := by gcongr
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.reducedUnitArcEnergyInput_of_official_spectrum
