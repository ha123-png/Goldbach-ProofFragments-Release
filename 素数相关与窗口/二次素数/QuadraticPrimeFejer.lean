import TeamFiniteFejerWindows

open Finset GoldbachCircleToolkit
open scoped BigOperators ComplexConjugate

namespace QuadraticPrimeFejer

/-- Indices in the dyadic block for which the quadratic value is prime. -/
def primeIndices (x : ℕ) : Finset ℕ :=
  (Ioc x (2 * x)).filter (fun n => Nat.Prime (n ^ 2 + 1))

noncomputable def weightedPhase (θ : ℝ) (n : ℕ) : ℂ :=
  (Real.log (↑(n ^ 2 + 1 : ℕ) : ℝ) : ℂ) * phase ((↑(n ^ 2 + 1 : ℕ) : ℝ) * θ)

/-- The true prime coefficient, extended by zero off its support. -/
noncomputable def coefficient (x : ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  if n ∈ primeIndices x then weightedPhase θ n else 0

noncomputable def primeExponentialSum (x : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ primeIndices x, weightedPhase θ n

theorem sum_coefficient_eq_primeExponentialSum (x : ℕ) (θ : ℝ) :
    (∑ n ∈ range (2 * x + 1), coefficient x θ n) = primeExponentialSum x θ := by
  have hs : (range (2 * x + 1)).filter (fun n => n ∈ primeIndices x) = primeIndices x := by
    ext n
    simp only [mem_filter, mem_range]
    constructor
    · exact fun h => h.2
    · intro hn
      have hblock : n ∈ Ioc x (2 * x) := (mem_filter.mp hn).1
      exact ⟨Nat.lt_succ_of_le (mem_Ioc.mp hblock).2, hn⟩
  calc
    _ = ∑ n ∈ (range (2 * x + 1)).filter (fun n => n ∈ primeIndices x), weightedPhase θ n := by
      simp only [Finset.sum_filter, coefficient]
    _ = _ := by rw [hs, primeExponentialSum]

/-- Center the finite-window sums of the actual quadratic prime exponential coefficients. -/
theorem centered_window_identity (x : ℕ) {R : ℕ} (hR : 0 < R) (θ : ℝ) :
    let S := primeExponentialSum x θ
    let α := (R : ℝ) / ((↑(2 * x : ℕ) : ℝ) + R)
    fejerGram (2 * x) R (fun k l => (coefficient x θ k * conj (coefficient x θ l)).re) -
      α * ‖S‖ ^ 2 =
        (∑ b ∈ fejerWindowStarts (2 * x) R,
          ‖(∑ k ∈ fejerWindowIndices (2 * x) R b, coefficient x θ k) - (α : ℂ) * S‖ ^ 2) / R := by
  simpa only [sum_coefficient_eq_primeExponentialSum] using
    fejerGram_sub_mean_norm_sq (n := 2 * x) hR (coefficient x θ)

theorem scaled_norm_sq_le_gram (x : ℕ) {R : ℕ} (hR : 0 < R) (θ : ℝ) :
    (R : ℝ) / ((↑(2 * x : ℕ) : ℝ) + R) * ‖primeExponentialSum x θ‖ ^ 2 ≤
      fejerGram (2 * x) R (fun k l => (coefficient x θ k * conj (coefficient x θ l)).re) := by
  simpa only [sum_coefficient_eq_primeExponentialSum] using
    fejerGram_ge_scaled_norm_sq (n := 2 * x) hR (coefficient x θ)

end QuadraticPrimeFejer

#print axioms QuadraticPrimeFejer.centered_window_identity
#print axioms QuadraticPrimeFejer.scaled_norm_sq_le_gram
