module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory

namespace Goldbach.PrivateResearch

/-- Integrating the conductor-weighted estimate over each standard arc
cancels the denominator, even if all reduced numerators are retained. -/
theorem integrated_low_conductor_energy (Q : Finset ℕ) {H L C : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hq : ∀ q ∈ Q, 0 < q) (hCard : (Q.card : ℝ) ≤ H)
    (E : ℕ → ℝ → ℝ)
    (hI : ∀ q ∈ Q, IntervalIntegrable (E q) volume (-(1 / ((q : ℝ) * H))) (1 / ((q : ℝ) * H)))
    (hProj : ∀ q ∈ Q, ∀ β ∈ Set.Icc (-(1 / ((q : ℝ) * H))) (1 / ((q : ℝ) * H)),
      E q β ≤ ((q : ℝ) / L^24) * (C * H * L^10)^2) :
    (∑ q ∈ Q, ∫ β in -(1 / ((q : ℝ) * H))..(1 / ((q : ℝ) * H)), E q β)
      ≤ 2 * C^2 * H^2 / L^4 := by
  have hEach (q : ℕ) (hqQ : q ∈ Q) :
      (∫ β in -(1 / ((q : ℝ) * H))..(1 / ((q : ℝ) * H)), E q β)
        ≤ 2 * C^2 * H / L^4 := by
    have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr (hq q hqQ)
    have hWidth : 0 ≤ 1 / ((q : ℝ) * H) := by positivity
    calc
      _ ≤ ∫ _ in -(1 / ((q : ℝ) * H))..(1 / ((q : ℝ) * H)),
          ((q : ℝ) / L^24) * (C * H * L^10)^2 :=
        intervalIntegral.integral_mono_on (by linarith only [hWidth])
          (hI q hqQ) intervalIntegrable_const (hProj q hqQ)
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hqr.ne', hH.ne', hL.ne']
        ring
  calc
    _ ≤ ∑ _q ∈ Q, 2 * C^2 * H / L^4 := Finset.sum_le_sum hEach
    _ = (Q.card : ℝ) * (2 * C^2 * H / L^4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ H * (2 * C^2 * H / L^4) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by ring

theorem standard_denominator_card (Q : Finset ℕ) (n : ℕ)
    (hQ : Q ⊆ Finset.Icc 1 n.sqrt) : (Q.card : ℝ) ≤ Real.sqrt n := by
  have hc := Finset.card_le_card hQ
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans Real.nat_sqrt_le_real_sqrt

/-- For H = sqrt(n) the integrated energy pays any fixed fraction of
the n / log² n budget as soon as the displayed log-size condition holds. -/
theorem low_conductor_log_budget {n : ℕ} {L C ε : ℝ} (hL : 0 < L)
    (hsize : 2 * C^2 ≤ ε * L^2) :
    2 * C^2 * (Real.sqrt n)^2 / L^4 ≤ ε * n / L^2 := by
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hsize (show 0 ≤ (n : ℝ) * L^2 by positivity)
  nlinarith only [h]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integrated_low_conductor_energy
#print axioms Goldbach.PrivateResearch.standard_denominator_card
#print axioms Goldbach.PrivateResearch.low_conductor_log_budget
