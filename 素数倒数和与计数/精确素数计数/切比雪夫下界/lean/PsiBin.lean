import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MertensPsiBin

open Finset

-- Each integer allocation covers the prime and any positive powers below the cut.
theorem prefix_mass (cut scale : ℕ) (weight : ℕ → ℕ)
    (hw : ∀ p ∈ Nat.primesLE cut, (weight p : ℝ) ≤
      (scale : ℝ) * ((Nat.log p cut : ℝ) * Real.log (p : ℝ))) :
    ((∑ p ∈ Nat.primesLE cut, weight p : ℕ) : ℝ) ≤
      (scale : ℝ) * Chebyshev.psi (cut : ℝ) := by
  rw [Chebyshev.psi_eq_sum_mul_log_prime, Finset.mul_sum, Nat.cast_sum]
  exact Finset.sum_le_sum hw

-- The endpoints are inclusive. The executable supplies cut = a-1 and hi = b-1.
theorem cell_lower (cut lo hi root scale mass n : ℕ) (hscale : 0 < scale)
    (hcut : cut ≤ lo) (hlo : lo ≤ n) (hhi : n ≤ hi) (hsquare : root ^ 2 ≤ lo)
    (hprefix : (mass : ℝ) ≤ (scale : ℝ) * Chebyshev.psi (cut : ℝ))
    (hcheck : 100 * scale * hi ≤ 100 * mass + 94 * scale * root) :
    -(0.94 * Real.sqrt (n : ℝ)) ≤ Chebyshev.psi (n : ℝ) - (n : ℝ) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast hscale
  have hcn : (cut : ℝ) ≤ n := by exact_mod_cast hcut.trans hlo
  have hnh : (n : ℝ) ≤ hi := by exact_mod_cast hhi
  have hr : (root : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hsquare.trans hlo)
  have hnum : (100 : ℝ) * scale * hi ≤ 100 * mass + 94 * scale * root := by
    exact_mod_cast hcheck
  have hab : (scale : ℝ) * (hi - (0.94 : ℝ) * root) ≤
      (scale : ℝ) * Chebyshev.psi (cut : ℝ) := by linarith only [hnum, hprefix]
  have h := (mul_le_mul_iff_right₀ hs).mp hab
  linarith only [h, Chebyshev.psi_mono hcn, hnh, hr]

end MertensPsiBin
