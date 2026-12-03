module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Finset

namespace Goldbach.PrivateResearch

/-- The Cauchy factor from adding the gcd pieces is the divisor count of q.
The reciprocal common divisor still saves the entire cutoff G on averaging. -/
theorem large_gcd_energy_sum {H : ℕ} {G C : ℝ} (hG : 0 < G) (hC : 0 ≤ C)
    (E : ℕ → ℕ → ℝ)
    (hEach : ∀ q ∈ Ioc 0 H, ∀ g ∈ q.divisors, G ≤ (g : ℝ) →
      E q g ≤ C * (g.divisors.card : ℝ)^2 / g)
    (hMoment : (∑ q ∈ Ioc 0 H, (q.divisors.card : ℝ)^4) ≤
      (H : ℝ) * (harmonic H : ℝ)^15) :
    (∑ q ∈ Ioc 0 H, (q.divisors.card : ℝ) *
      ∑ g ∈ q.divisors.filter (fun g : ℕ => G ≤ (g : ℝ)), E q g) ≤
        (C / G) * (H : ℝ) * (harmonic H : ℝ)^15 := by
  have hqBound (q : ℕ) (hq : q ∈ Ioc 0 H) :
      (∑ g ∈ q.divisors.filter (fun g : ℕ => G ≤ (g : ℝ)), E q g) ≤
          (q.divisors.card : ℝ) * ((C / G) * (q.divisors.card : ℝ)^2) := by
    let F := q.divisors.filter (fun g : ℕ => G ≤ (g : ℝ))
    have hc : (F.card : ℝ) ≤ (q.divisors.card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (filter_subset ..))
    calc
      _ ≤ ∑ _g ∈ F, (C / G) * (q.divisors.card : ℝ)^2 := by
        apply sum_le_sum
        intro g hg
        obtain ⟨hd, hge⟩ := mem_filter.mp hg
        have hdvd := Nat.divisors_subset_of_dvd (mem_Ioc.mp hq).1.ne' (Nat.mem_divisors.mp hd).1
        have hcount : (g.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := Nat.cast_le.mpr (card_le_card hdvd)
        refine (hEach q hq g hd hge).trans ?_
        calc
          _ ≤ C * (g.divisors.card : ℝ)^2 / G :=
            div_le_div_of_nonneg_left (by positivity) hG hge
          _ = (C / G) * (g.divisors.card : ℝ)^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 2) (by positivity)
      _ = (F.card : ℝ) * ((C / G) * (q.divisors.card : ℝ)^2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  calc
    _ ≤ ∑ q ∈ Ioc 0 H, (C / G) * (q.divisors.card : ℝ)^4 := by
      refine sum_le_sum fun q hq => ?_
      exact (mul_le_mul_of_nonneg_left (hqBound q hq) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = (C / G) * (∑ q ∈ Ioc 0 H, (q.divisors.card : ℝ)^4) := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMoment (by positivity : 0 ≤ C / G)).trans_eq (by ring)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.large_gcd_energy_sum
