import NearRootCompositePrimeSpectrum
import NearRootRationalModel
import MiddleUnitPrimeSpike
import CommonSpikeEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- A single exceptional set per band suffices for all choices of the extra
modulus. Each surviving coefficient is the negative logarithm of one prime. -/
theorem eventually_nearRoot_composite_prime_spike {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, (n : ℝ)^(1+2601/20000 : ℝ) ≤ y →
      ∃ B : Set ℝ, IsOpen B ∧
        y * (∫ t in (0 : ℝ)..1, B.indicator (fun _ => (1 : ℝ)) t) ≤ ε * n/(1+Real.log n)^2 ∧
        ∀ (a q W : ℕ) (t : ℝ), t ∉ B → 0 < q → 0 < W → (W : ℝ) ≤ (n : ℝ)^(1/1000 : ℝ) →
          Real.sqrt n/(1+Real.log n)^8 ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt n → a.Coprime q →
          |t - (a : ℝ)/q| ≤ 1/((q : ℝ)*Real.sqrt n) →
          y/64 < ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
            nearRootRationalModel n q (t-(a : ℝ)/q)‖^2 →
          ∀ Q : ℕ, Q = q*W ∨ Q = W → y/256 < ‖compositePrimeSpectrum n Q t‖^2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nearRoot_error_slack,
    eventually_nearRootRationalModel_le, eventually_nearRoot_composite_prime_difference
      (div_pos hε (show (0 : ℝ) < 1024 by norm_num))] with n hn hSlack hModel hDiff
  obtain ⟨E,hEC,hEp,hEi,hEd⟩ := hDiff
  intro y hy
  let B := {t | y/1024 < E t}
  obtain ⟨hOpen,hMeasure⟩ := common_spike_exception E y hEC hEp
  refine ⟨B,hOpen,?_,?_⟩
  · calc
      _ ≤ _ := hMeasure
      _ ≤ 1024 * _ := mul_le_mul_of_nonneg_left hEi (by norm_num)
      _ = _ := by ring
  · intro a q W t ht hq hW hWn hLo hHi ha hArc hPeak Q hChoice
    have hNorm := hModel q hLo hHi (t-(a : ℝ)/q)
    have hExp := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn)
      (show (139/250 : ℝ) ≤ 14/25 by norm_num)
    have hPos := Real.rpow_nonneg (Nat.cast_nonneg n) (281/500 : ℝ)
    exact spike_of_close_outside_envelope (hEd a q W t hq hW hWn hLo hHi ha hArc Q hChoice)
      (by linarith only [hSlack y hy,hNorm,hExp,hPos]) (le_of_not_gt ht) hPeak

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_composite_prime_spike
