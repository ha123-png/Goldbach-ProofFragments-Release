module

public import MiddleUnitPrimeSpike
public import NearRootRationalModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- On a fixed height band the same exceptional set works for every standard
near-root rational, including rationals chosen separately at each point. -/
theorem eventually_nearRoot_prime_spike_transfer {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, (n : ℝ)^(1+2601/20000 : ℝ) ≤ y →
      ∃ B : Set ℝ, IsOpen B ∧
        y * (∫ t in (0 : ℝ)..1, B.indicator (fun _ => (1 : ℝ)) t) ≤ ε * n/(1+Real.log n)^2 ∧
        ∀ (a q : ℕ) (t : ℝ), t ∉ B → 0 < q → q ≤ n → a.Coprime q →
          Real.sqrt n/(1+Real.log n)^8 ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt n →
          |t - (a : ℝ)/q| ≤ 1/((q : ℝ)*Real.sqrt n) →
          y/64 < ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
            nearRootRationalModel n q (t-(a : ℝ)/q)‖^2 →
          y/256 < ‖residualPolynomial ((range (n+1)).filter (fun k => k.Coprime q))
            (fun k => (typeIILongCoeff ⌊(n : ℝ)^(1/40 : ℝ)⌋₊ ⌊(n : ℝ)^(21/40 : ℝ)⌋₊ k primeOnlyLog : ℂ)) t‖^2 := by
  filter_upwards [eventually_nearRoot_middle_unit_prime_spike (div_pos hε (show (0 : ℝ) < 1024 by norm_num)),
    eventually_nearRootRationalModel_le] with n hE hModel
  obtain ⟨E,hEC,hEp,hEi,hEd⟩ := hE
  intro y hy
  let B := {t | y/1024 < E t}
  have hB : IsOpen B := isOpen_lt continuous_const hEC
  have hi : IntervalIntegrable (B.indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    ⟨intervalIntegrable_const.1.indicator hB.measurableSet, intervalIntegrable_const.2.indicator hB.measurableSet⟩
  refine ⟨B,hB,?_,?_⟩
  · have hInt := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hi.const_mul y)
        ((hEC.intervalIntegrable (μ := volume) (0 : ℝ) 1).const_mul 1024) (fun t _ => by
          by_cases ht : t ∈ B
          · rw [Set.indicator_of_mem ht,mul_one]
            exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1024)).mp ht |>.le.trans_eq (mul_comm _ _)
          · rw [Set.indicator_of_notMem ht,mul_zero]
            exact mul_nonneg (by norm_num) (hEp t))
    simp only [intervalIntegral.integral_const_mul] at hInt
    calc
      _ ≤ _ := hInt
      _ ≤ 1024 * _ := mul_le_mul_of_nonneg_left hEi (by norm_num)
      _ = _ := by ring
  · intro a q t ht hq hqn ha hLo hHi hArc hPeak
    exact (hEd a q t y _ hq hqn ha hLo hHi hArc hy (hModel q hLo hHi _) hPeak).resolve_left ht

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_prime_spike_transfer
