import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import SparseNearRootVaughanTransport

open Filter Finset

namespace Goldbach.PrivateResearch

private theorem fullMangoldtSeries_eq_verified_vaughan_sum (n : ℕ) (t : ℝ) :
    fullMangoldtSeries n t =
      OAI.Problem337.Vaughan.weightedSum (Ioc 0 n)
        (fun k => OAI.Problem337.VaughanBilinear.phase (t * (k : ℝ)))
        ArithmeticFunction.vonMangoldt := by
  have hIndex : range (n + 1) = insert 0 (Ioc 0 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  unfold fullMangoldtSeries OAI.Problem337.Vaughan.weightedSum
  rw [hIndex, sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
  apply sum_congr rfl
  intro k _
  rw [primeSeriesPhase, OAI.Problem337.VaughanBilinear.phase, Real.fourierChar_apply,
    mul_comm t (k : ℝ)]

/-- Use the registered sharp Vaughan estimate with the exact local cutoff and
the same positive additive phase. -/
theorem sparseNearRootMangoldtVaughanInput_verified : SparseNearRootMangoldtVaughanInput := by
  filter_upwards [OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound]
    with n hV
  intro t a q hq hcop hApprox hqn
  have hCoprime : IsCoprime (a : ℤ) (q : ℤ) := hcop.isCoprime
  have h := hV t (a : ℤ) q hq hCoprime
    (by simpa only [Int.cast_natCast] using hApprox) hqn
  rw [fullMangoldtSeries_eq_verified_vaughan_sum]
  simpa only [OAI.Problem337.Vaughan.approximationEnvelope] using h

theorem eventually_sparseNearRoot_frozen_pointwise_unconditional :
    ∀ᶠ n : ℕ in atTop, ∀ (q a : ℕ) (t : ℝ),
      (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt (n : ℝ) →
      a.Coprime q → |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) →
      ‖frozenPrimeSpectrum n t‖ ≤
        48603 * (n : ℝ) ^ (4 / 5 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 :=
  eventually_sparseNearRoot_frozen_pointwise sparseNearRootMangoldtVaughanInput_verified

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sparseNearRootMangoldtVaughanInput_verified
#print axioms Goldbach.PrivateResearch.eventually_sparseNearRoot_frozen_pointwise_unconditional
