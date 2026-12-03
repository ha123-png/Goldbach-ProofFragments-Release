import Conjectures.Goldbach.RamanujanCoprimeMoebius

open scoped BigOperators ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

theorem coprime_ramanujan_eval (q h : ℕ) (hq : 0 < q) (hh : h.Coprime q) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      Complex.exp (((2 * Real.pi * (h : ℝ) * a / q : ℝ) : ℂ) * Complex.I)) = (μ q : ℂ) := by
  simpa only [mul_assoc, mul_div_assoc] using
    Conjectures.Goldbach.RamanujanCoprimeMoebius q h (Nat.succ_le_of_lt hq) hh

end Goldbach.PrivateResearch
