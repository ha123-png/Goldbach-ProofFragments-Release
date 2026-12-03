module

public import NearRootUnitPrimeDifference
public import MiddleLevelFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Real Finset MeasureTheory

namespace Goldbach.PrivateResearch

theorem eventually_nearRoot_error_slack : ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
    (n : ℝ)^(1+2601/20000 : ℝ) ≤ y →
    32 * ((n : ℝ)^(14/25 : ℝ) + (n : ℝ)^(281/500 : ℝ) + (n : ℝ)^(53/100 : ℝ)) ≤ sqrt y := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg := ((tendsto_rpow_atTop (show (0 : ℝ) < 121/40000 by norm_num)).comp hNat).eventually_ge_atTop 96
  filter_upwards [eventually_ge_atTop (1 : ℕ), hg] with n hn hGrow
  intro y hy
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le h₁
  have hₐ := Real.rpow_le_rpow_of_exponent_le h₁ (show (14/25 : ℝ) ≤ 281/500 by norm_num)
  have hᵦ := Real.rpow_le_rpow_of_exponent_le h₁ (show (53/100 : ℝ) ≤ 281/500 by norm_num)
  calc
    _ ≤ (n : ℝ)^(281/500 : ℝ) * 96 := by linarith only [hₐ,hᵦ]
    _ ≤ (n : ℝ)^(281/500 : ℝ) * (n : ℝ)^(121/40000 : ℝ) :=
      mul_le_mul_of_nonneg_left hGrow (Real.rpow_nonneg hn₀.le _)
    _ = sqrt ((n : ℝ)^(1+2601/20000 : ℝ)) := by
      rw [← Real.rpow_add hn₀, Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀.le]; norm_num
    _ ≤ _ := Real.sqrt_le_sqrt hy

/-- On a middle band the residual can be large only if its prime-only unit
polynomial is large or the common integrable error is large. -/
theorem eventually_nearRoot_middle_unit_prime_spike {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let U := ⌊(n : ℝ)^(1/40 : ℝ)⌋₊
      let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
      ∃ E : ℝ → ℝ, Continuous E ∧ (∀ t, 0 ≤ E t) ∧
        (∫ t in (0 : ℝ)..1, E t) ≤ ε * n/(1+Real.log n)^2 ∧
        ∀ (a q : ℕ) (t y : ℝ) (Z : ℂ), 0 < q → q ≤ n → a.Coprime q →
          Real.sqrt n/(1+Real.log n)^8 ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt n →
          |t - (a : ℝ)/q| ≤ 1/((q : ℝ)*Real.sqrt n) →
          (n : ℝ)^(1+2601/20000 : ℝ) ≤ y → ‖Z‖ ≤ (n : ℝ)^(53/100 : ℝ) →
          y/64 < ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t - Z‖^2 →
            y/1024 < E t ∨ y/256 < ‖residualPolynomial ((range (n+1)).filter (fun k => k.Coprime q))
              (fun k => (typeIILongCoeff U V k primeOnlyLog : ℂ)) t‖^2 := by
  filter_upwards [eventually_nearRoot_unit_prime_difference hε, eventually_nearRoot_error_slack]
    with n hE hSlack
  let U := ⌊(n : ℝ)^(1/40 : ℝ)⌋₊
  let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
  obtain ⟨E,hEC,hEp,hEi,hEd⟩ := hE
  refine ⟨E,hEC,hEp,hEi,?_⟩
  intro a q t y Z hq hqn ha hLo hHi hArc hy hZ hPeak
  let A := residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t
  let P := residualPolynomial ((range (n+1)).filter (fun k => k.Coprime q))
    (fun k => (typeIILongCoeff U V k primeOnlyLog : ℂ)) t
  by_contra! h
  have hy₀ : 0 ≤ y := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hy
  have he : sqrt (E t) ≤ sqrt y/32 := by
    have hh := sqrt_le_sqrt h.1
    rw [sqrt_div hy₀] at hh
    rw [show sqrt 1024 = (32 : ℝ) from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at hh
    exact hh
  have hp : ‖P‖ ≤ sqrt y/16 := by
    have hh := le_sqrt_of_sq_le h.2
    rw [sqrt_div hy₀] at hh
    rw [show sqrt 256 = (16 : ℝ) from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at hh
    exact hh
  have h₁ : ‖A - P‖ ≤ _ := hEd a q t hq hqn ha hLo hHi hArc
  have h₂ : ‖A-Z‖ ≤ ‖A-P‖ + ‖P‖ + ‖Z‖ := calc
    _ ≤ ‖A‖ + ‖Z‖ := norm_sub_le _ _
    _ ≤ (‖A-P‖ + ‖P‖) + ‖Z‖ := add_le_add (by simpa using norm_add_le (A-P) P) le_rfl
  have hBound : ‖A-Z‖ ≤ sqrt y/8 := by linarith only [h₁,h₂,hSlack y hy,hZ,he,hp]
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hBound 2
  rw [div_pow,Real.sq_sqrt hy₀] at hSq
  norm_num at hSq
  exact (not_lt_of_ge hSq) hPeak

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_middle_unit_prime_spike
