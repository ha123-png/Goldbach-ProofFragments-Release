module

public import NearRootVaughanTypeI
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Finset

namespace Goldbach.PrivateResearch

/-- A lag covered by several windows is paid at most once in the selected sum. -/
theorem short_window_cover_mass (A S : Finset ℤ) (radius : ℤ) (mass : ℤ → ℝ)
    (budget : ℝ) (h0 : ∀ h, 0 ≤ mass h)
    (hLocal : ∀ (a : ℤ) (T : Finset ℤ),
      (∀ h ∈ T, a ≤ h ∧ h < a + radius) → (∑ h ∈ T, mass h) ≤ budget)
    (hCover : ∀ h ∈ S, ∃ a ∈ A, a ≤ h ∧ h < a + radius) :
    (∑ h ∈ S, mass h) ≤ (A.card : ℝ) * budget := by
  classical
  let inside (a h : ℤ) := a ≤ h ∧ h < a + radius
  have hCharge : ∑ h ∈ S, mass h ≤
      ∑ a ∈ A, ∑ h ∈ S.filter (inside a), mass h := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨a, ha, hin⟩ := hCover h hh
    have hOne := Finset.single_le_sum (f := fun b => if inside b h then mass h else 0)
      (s := A) (fun b _ => by split <;> first | exact h0 h | exact le_rfl) ha
    simpa only [ite_eq_left (show inside a h from hin)] using hOne
  apply hCharge.trans
  calc
    _ ≤ ∑ _a ∈ A, budget := sum_le_sum fun a _ => hLocal a _ (fun _ hh => (mem_filter.mp hh).2)
    _ = _ := by simp

/-- A power saving for a window absorbs four logarithms and the number of
windows so long as the growth exponent of that number is below 1/2000. -/
theorem eventually_short_window_log_budget {α ε : ℝ} (hα : α < 1 / 2000) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℝ, k ≤ (n : ℝ)^α →
      (((n : ℝ) + 1) * (1 + Real.log n)^2) * (k * (2 * (n : ℝ)^(-(1 / 2000) : ℝ))) ≤
        ε * n / (1 + Real.log n)^2 := by
  let b : ℝ := (1 / 2000 - α) / 4
  let a : ℝ := min 1 (ε / 4)
  have hb : 0 < b := by dsimp [b]; linarith
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haε : a ≤ ε / 4 := min_le_right _ _
  have ha4 : 4 * a^4 ≤ ε := by
    have hpow : a^4 ≤ a := by
      calc
        a^4 = a * a * a * a := by ring
        _ ≤ a * 1 * 1 * 1 := by gcongr
        _ = a := by ring
    linarith
  filter_upwards [eventually_logScale_le_rpow hb ha, eventually_ge_atTop (1 : ℕ)] with n hLog hn
  intro k hk
  let L := 1 + Real.log (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_nonneg hn1]
  have hFactor : ((n : ℝ)^α * (n : ℝ)^(-(1 / 2000) : ℝ)) * L^4 ≤ a^4 := by
    calc
      _ ≤ ((n : ℝ)^α * (n : ℝ)^(-(1 / 2000) : ℝ)) * (a * (n : ℝ)^b)^4 := by
        gcongr
      _ = a^4 * (((n : ℝ)^α * (n : ℝ)^(-(1 / 2000) : ℝ)) * ((n : ℝ)^b)^4) := by ring
      _ = a^4 := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
        have he : α + -(1 / 2000 : ℝ) + b * (↑(4 : ℕ) : ℝ) = 0 := by dsimp [b]; ring
        rw [he, Real.rpow_zero, mul_one]
  change _ ≤ ε * (n : ℝ) / L^2
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ ((((n : ℝ) + 1) * L^2) * ((n : ℝ)^α * (2 * (n : ℝ)^(-(1 / 2000) : ℝ)))) * L^2 := by
      gcongr
    _ ≤ ((2 * (n : ℝ) * L^2) * ((n : ℝ)^α * (2 * (n : ℝ)^(-(1 / 2000) : ℝ)))) * L^2 := by
      gcongr
      linarith
    _ = (4 * (n : ℝ)) * (((n : ℝ)^α * (n : ℝ)^(-(1 / 2000) : ℝ)) * L^4) := by ring
    _ ≤ (4 * (n : ℝ)) * a^4 := mul_le_mul_of_nonneg_left hFactor (by positivity)
    _ ≤ ε * (n : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right ha4 hp.le]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.short_window_cover_mass
#print axioms Goldbach.PrivateResearch.eventually_short_window_log_budget
