import QuadraticPrimeFejer
import Conjectures.QuadraticPrimes.QuadraticMangoldtExactSupport

open Finset GoldbachCircleToolkit
open scoped BigOperators ComplexConjugate

namespace QuadraticPrimeFejer

noncomputable def mangoldtCoefficient (x : ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ioc x (2 * x) then
    (ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℂ) * phase ((↑(n ^ 2 + 1 : ℕ) : ℝ) * θ)
  else 0

theorem mangoldtCoefficient_eq_coefficient (x : ℕ) (θ : ℝ) (n : ℕ) :
    mangoldtCoefficient x θ n = coefficient x θ n := by
  by_cases hn : n ∈ Ioc x (2 * x)
  · have hpos : 0 < n := (Nat.zero_le x).trans_lt (mem_Ioc.mp hn).1
    have hΛ := Conjectures.QuadraticPrimes.QuadraticMangoldtExactSupport n hpos
    by_cases hp : Nat.Prime (n ^ 2 + 1) <;>
      simp [mangoldtCoefficient, coefficient, primeIndices, weightedPhase, hn, hp, hΛ]
  · simp [mangoldtCoefficient, coefficient, primeIndices, hn]

theorem mangoldt_exponential_sum_eq (x : ℕ) (θ : ℝ) :
    (∑ n ∈ Ioc x (2 * x),
      (ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℂ) * phase ((↑(n ^ 2 + 1 : ℕ) : ℝ) * θ)) =
      primeExponentialSum x θ := by
  rw [primeExponentialSum, primeIndices, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hpos : 0 < n := (Nat.zero_le x).trans_lt (mem_Ioc.mp hn).1
  rw [Conjectures.QuadraticPrimes.QuadraticMangoldtExactSupport n hpos]
  by_cases hp : Nat.Prime (n ^ 2 + 1) <;> simp [weightedPhase, hp]

theorem mangoldt_scaled_norm_sq_le_gram (x : ℕ) {R : ℕ} (hR : 0 < R) (θ : ℝ) :
    (R : ℝ) / ((↑(2 * x : ℕ) : ℝ) + R) *
      ‖∑ n ∈ Ioc x (2 * x),
        (ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℂ) * phase ((↑(n ^ 2 + 1 : ℕ) : ℝ) * θ)‖ ^ 2 ≤
      fejerGram (2 * x) R
        (fun k l => (mangoldtCoefficient x θ k * conj (mangoldtCoefficient x θ l)).re) := by
  simpa only [mangoldt_exponential_sum_eq, mangoldtCoefficient_eq_coefficient] using
    scaled_norm_sq_le_gram x hR θ

end QuadraticPrimeFejer

#print axioms QuadraticPrimeFejer.mangoldtCoefficient_eq_coefficient
#print axioms QuadraticPrimeFejer.mangoldt_scaled_norm_sq_le_gram
