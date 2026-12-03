module

public import NearRootConductorBound

public section

open Filter MeasureTheory
open scoped BigOperators Classical

namespace Goldbach.PrivateResearch.NearRootConductor

/-- The near-root low-conductor contribution pays any positive fraction of the
`n / (1 + log n)^2` budget, uniformly in the selected denominators. The two
hypotheses have the forms of `GoldbachGRHPrimeError.twisted_prime_interval`
and `PacketGaussBound.norm_dirichlet_gauss_standard`. -/
theorem eventually_near_root_low_conductor
    (hTwist : ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (n a b : ℕ),
        2 ≤ n → q ≤ n → b ≤ n →
        ‖(∑ k ∈ Finset.Icc a b, (primeWeight k : ℂ) * χ (k : ZMod q)) -
          (if χ = 1 then ((Finset.Icc a b).card : ℂ) else 0)‖ ≤
          C * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2)
    (hGauss : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ≤ Real.sqrt χ.conductor)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset ℕ), Q ⊆ Finset.Icc 1 n.sqrt →
      (∀ q ∈ Q, Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ)) →
      (∑ q ∈ Q, ∫ β in -(1 / ((q : ℝ) * Real.sqrt n))..(1 / ((q : ℝ) * Real.sqrt n)),
        energy n q (1 + Real.log (n : ℝ)) β) ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hInterval⟩ := hTwist
  let D : ℝ := (1 + 2 * Real.pi) * C
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2 * D ^ 2 / ε)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLog] with n hn hLarge
  intro Q hQ hNear
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hlog : Real.log (n : ℝ) ≤ L := le_add_of_nonneg_left zero_le_one
  have hSquare : L ≤ L ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (zero_le_one.trans hL) hL
  have hSize : 2 * D ^ 2 ≤ ε * L ^ 2 := by
    change 2 * D ^ 2 / ε ≤ Real.log (n : ℝ) at hLarge
    have hAbsorb := (div_le_iff₀ hε).mp hLarge
    rw [mul_comm (Real.log (n : ℝ)) ε] at hAbsorb
    exact hAbsorb.trans (mul_le_mul_of_nonneg_left (hlog.trans hSquare) hε.le)
  have hEnergy := near_root_low_conductor (zero_lt_two.trans_le hn) Q hQ
    hL hlog hC.le hNear (by
      intro q hq _ χ m hm
      have hqn := (Finset.mem_Icc.mp (hQ hq)).2.trans (Nat.sqrt_le_self n)
      exact hInterval q χ n 0 m hn hqn hm) (by
      intro q _ _ χ
      have hg := hGauss χ⁻¹
      rw [DirichletCharacter.conductor_inv] at hg
      exact (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq
        (Real.sq_sqrt (Nat.cast_nonneg _)))
  refine hEnergy.trans ?_
  simpa only [Real.sq_sqrt (Nat.cast_nonneg n)] using
    low_conductor_log_budget (n := n) (zero_lt_one.trans_le hL) hSize

end Goldbach.PrivateResearch.NearRootConductor

#print axioms Goldbach.PrivateResearch.NearRootConductor.eventually_near_root_low_conductor
