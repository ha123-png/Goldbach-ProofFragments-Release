import ThinFareyPeakBudget
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

/-- Transport the full reduced numerator row to its residue classes. At modulus
one the two endpoints may map to the same class, so the row costs at most twice
the official residue energy. -/
theorem frozenOrbitResidueError_per_denominator {C : ℝ}
    (hEnergy : ThinFareyResidueEnergyInput C) (n q : ℕ) [NeZero q]
    (hn : 2 ≤ n) (hqn : q ≤ n) (r : ℝ) (hr : 0 ≤ r) (hr48 : r ≤ 1 / 48) :
    (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      ∫ t in Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r),
        ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) ≤
      (2 * C * r * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) * (q : ℝ) := by
  let energy (a : ZMod q) := ∫ β in (-r)..r,
    ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
  have hNonneg (a : ZMod q) : 0 ≤ energy a :=
    intervalIntegral.integral_nonneg (by linarith only [hr]) (fun _ _ => sq_nonneg _)
  calc
    _ = ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), energy (a : ZMod q) :=
      sum_congr rfl (fun a ha =>
        thinFarey_reduced_prime_window_eq n q a (mem_filter.mp ha).2 r hr)
    _ ≤ 2 * (∑ a : ZMod q, energy a) :=
      GoldbachGRHArcs.sum_numerators_le_real q energy hNonneg
    _ ≤ 2 * (C * r * (q : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_left (hEnergy n q hn hqn r hr hr48) (by norm_num)
    _ = _ := by ring

/-- The true full-prime model error over all reduced centers of denominator at
most `P`, with a common real half-width `r`. This includes widths below `1/n`. -/
theorem frozenOrbitResidueError_of_GRH (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ) (r : ℝ),
      2 ≤ n → P ≤ n → 0 ≤ r → r ≤ 1 / 48 →
      (∑ q ∈ Icc 1 P, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r),
          ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) ≤
        2 * C * r * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 * (P : ℝ) ^ 2 := by
  obtain ⟨C, hC, hEnergy⟩ := allRadius_prime_residue_energy hGRH
  refine ⟨C, hC, ?_⟩
  intro n P r hn hPn hr hr48
  let budget := 2 * C * r * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4
  have hBudget : 0 ≤ budget := by dsimp only [budget]; positivity
  have hEach (q : ℕ) (hq : q ∈ Icc 1 P) :
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r),
          ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) ≤
        budget * (P : ℝ) := by
    obtain ⟨hqPos, hqP⟩ := mem_Icc.mp hq
    let _ : NeZero q := ⟨Nat.ne_of_gt hqPos⟩
    exact (frozenOrbitResidueError_per_denominator hEnergy n q hn (hqP.trans hPn) r hr hr48).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqP) hBudget)
  change _ ≤ budget * (P : ℝ) ^ 2
  calc
    _ ≤ ∑ _q ∈ Icc 1 P, budget * (P : ℝ) := sum_le_sum hEach
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenOrbitResidueError_of_GRH
