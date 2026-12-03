import FejerMangoldtCorrelationTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Cauchy

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch

private theorem cauchySeq_smallDenominatorMangoldtCorrelation {h : ℤ} (hh : h ≠ 0) :
    CauchySeq (fun Q => smallDenominatorMangoldtCorrelation Q h) := by
  obtain ⟨C, _, hTail⟩ := norm_smallDenominatorMangoldtCorrelation_sub_le
  have hCast : Tendsto (fun Q : ℕ => (Q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 49 / 50)).comp hCast
  have hZero : Tendsto (fun Q : ℕ => C * (h.natAbs : ℝ) * (Q : ℝ) ^ (-(49 / 50) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := C * (h.natAbs : ℝ))).mul hPow
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hZero.eventually (gt_mem_nhds hε))
  refine ⟨max N 1, fun Q hQ => ?_⟩
  rw [dist_eq_norm]
  exact (hTail (max N 1) Q h (zero_lt_one.trans_le (le_max_right _ _)) hQ hh).trans_lt
    (hN _ (le_max_left _ _))

/-- The limit of the sharp denominator cutoffs at a nonzero integer shift. -/
noncomputable def infiniteMangoldtCorrelation (h : ℤ) : ℂ :=
  limUnder atTop (fun Q : ℕ => smallDenominatorMangoldtCorrelation Q h)

theorem tendsto_smallDenominatorMangoldtCorrelation {h : ℤ} (hh : h ≠ 0) :
    Tendsto (fun Q : ℕ => smallDenominatorMangoldtCorrelation Q h) atTop
      (𝓝 (infiniteMangoldtCorrelation h)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_smallDenominatorMangoldtCorrelation hh))

/-- The finite-cutoff bound on the Fejér bandwidth passes to the limit with the same constant. -/
theorem norm_smallDenominatorMangoldtCorrelation_infinite_sub_at_n_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℤ), 0 < n → h ≠ 0 →
      (h.natAbs : ℝ) ≤ (n : ℝ) ^ (13 / 25 : ℝ) →
      ‖infiniteMangoldtCorrelation h - smallDenominatorMangoldtCorrelation n h‖ ≤
        C * (n : ℝ) ^ (-(23 / 50) : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := norm_smallDenominatorMangoldtCorrelation_sub_at_n_le
  refine ⟨C, hC, fun n h hn hh hBand => ?_⟩
  apply le_of_tendsto (((tendsto_smallDenominatorMangoldtCorrelation hh).sub tendsto_const_nhds).norm)
  filter_upwards [eventually_ge_atTop n] with Q hQ
  exact hTail n Q h hn hQ hh hBand

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.tendsto_smallDenominatorMangoldtCorrelation
#print axioms Goldbach.PrivateResearch.norm_smallDenominatorMangoldtCorrelation_infinite_sub_at_n_le
