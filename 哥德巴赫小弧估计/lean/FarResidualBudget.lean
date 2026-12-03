import Conjectures.Cuts.Taske09c851025b79efb44eed763
import ResidualModelEnergy

open Finset Set Filter MeasureTheory GoldbachResonantMajorArc
open scoped Topology

namespace Goldbach.PrivateResearch

/-- On levels well above the actual Mangoldt sum, the model energy already
estimated in the community proof pays for the remaining exceptional set. -/
theorem far_residual_cost {n : ℕ} (hn : 0 < n) (y : ℝ)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ lateFarRegion n → 256 * ‖lateMangoldt n t‖^2 ≤ y) :
    y * (∫ t in (0 : ℝ)..1, (lateFarPrimeResidualBand n y).indicator (fun _ => (1 : ℝ)) t) ≤
      256 * farModelEnergy n := by
  apply residual_cost_from_cover (Finset.Icc 1 n.sqrt) (farModelNumerators n)
    (lateFarPrimeResidualBand n y) (fun q a => lateFarRegion n ∩ farModelArc n q a)
    (lateMangoldt n) (lateRationalModel n)
  · exact fun q _ a _ => farModelTerm_integrable n q a
  · exact fun t ht hr => hM t ht hr.1
  · intro t ht hr
    obtain ⟨q, hq, a, ha, hArc⟩ := farModelArc_exists_on_region hn ht hr.1
    refine ⟨q, hq, a, ha, ⟨hr.1, hArc⟩, lt_of_not_ge ?_⟩
    intro hSmall
    apply hr.2
    simp only [Set.mem_iUnion]
    exact ⟨q, hq, a, ha, hArc, Or.inl hSmall⟩

theorem eventually_high_residual_budget :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ lateFarRegion n → 256 * ‖lateMangoldt n t‖^2 ≤ y) →
      y * (∫ t in (0 : ℝ)..1, (lateFarPrimeResidualBand n y).indicator (fun _ => (1 : ℝ)) t) ≤
        lateBudgetUnit n / 4 := by
  filter_upwards [eventually_ge_atTop 1,
    farModelEnergy_eventually_small (ε := 1 / 1638400000) (by norm_num)] with n hn hE
  intro y hM
  refine (far_residual_cost hn y hM).trans ?_
  calc
    256 * farModelEnergy n ≤
        256 * ((1 / 1638400000) * (n : ℝ) / (1 + Real.log n)^2) :=
      mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = lateBudgetUnit n / 4 := by
      unfold lateBudgetUnit
      have hlog : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
      field_simp [hlog.ne'] <;> ring

end Goldbach.PrivateResearch
