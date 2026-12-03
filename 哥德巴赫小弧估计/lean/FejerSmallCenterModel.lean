import FejerMiddleLagRange
import FejerSmallRationalLeakage
import FejerSpectrumCover
import FejerTriangularModelBudget
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The squared rational-center coefficient for a Mangoldt correlation. -/
noncomputable def smallDenominatorMangoldtCenterCoeff (i : ℕ × ℕ) : ℂ :=
  ((ArithmeticFunction.moebius i.1 : ℂ) / (i.1.totient : ℂ)) ^ 2

/-- The finite singular-series model with all reduced fractions of denominator at most `Q`. -/
noncomputable def smallDenominatorMangoldtCorrelation (Q : ℕ) (h : ℤ) : ℂ :=
  finiteRationalPhaseModel (smallDenominatorModelCenters Q) smallDenominatorModelPoint
    smallDenominatorMangoldtCenterCoeff h

private theorem smallDenominatorModelCenter_bounds {Q : ℕ} {i : ℕ × ℕ}
    (hi : i ∈ smallDenominatorModelCenters Q) : 0 < i.1 ∧ i.1 ≤ Q := by
  have h := mem_Icc.mp (mem_product.mp (mem_filter.mp hi).1).1
  exact ⟨h.1, h.2⟩

theorem norm_smallDenominatorMangoldtCenterCoeff_le {i : ℕ × ℕ} (hi : 0 < i.1) :
    ‖smallDenominatorMangoldtCenterCoeff i‖ ≤ 1 := by
  have hμ : ‖(ArithmeticFunction.moebius i.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := i.1))
  have hφ : (1 : ℝ) ≤ i.1.totient := by
    exact_mod_cast (Nat.totient_pos.mpr hi : 1 ≤ i.1.totient)
  rw [smallDenominatorMangoldtCenterCoeff, norm_pow, norm_div, Complex.norm_natCast]
  exact pow_le_one₀ (by positivity) ((div_le_one (zero_lt_one.trans_le hφ)).mpr (hμ.trans hφ))

/-- Any grid selected by the near-root geometric cover gives the same budget for
all bounded coefficients and all small-denominator cutoffs. -/
theorem eventually_nearRoot_smallDenominator_triangularFejerModelPair_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range (packetFejerMesh n) →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
        |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      ∀ (Q : ℕ) (α : ℕ × ℕ → ℂ), (Q : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) →
        (∀ i ∈ smallDenominatorModelCenters Q, ‖α i‖ ≤ 1) →
        ‖triangularFejerModelPair n (packetFejerMesh n) J (smallDenominatorModelCenters Q)
          smallDenominatorModelPoint α‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_packetFejer_bandwidth_le_rpow,
    eventually_nearRoot_fejerPow64_small_rational_le,
    eventually_smallDenominator_triangularFejerModelPair_le hε] with n hn hB hLeak hBudget
  intro H J hJ hNear hBack hMean Q α hQ hα
  apply hBudget (packetFejerMesh n) Q J α (packetFejerMesh_pos n) hQ hB hMean hα
  intro i hi
  obtain ⟨hi₀, hiQ⟩ := smallDenominatorModelCenter_bounds hi
  have hDen : (i.1 : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) := (Nat.cast_le.mpr hiQ).trans hQ
  have hCenter : |smallDenominatorModelPoint i - ((i.2 : ℤ) : ℝ) / i.1| ≤
      1 / (4 * (i.1 : ℝ) * Real.sqrt n) := by
    simp only [smallDenominatorModelPoint, Int.cast_natCast, sub_self, abs_zero]
    positivity
  exact (hLeak H J hJ hNear hBack i.1 (i.2 : ℤ) (smallDenominatorModelPoint i)
    hi₀ hDen hCenter).trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))

/-- The centered Mangoldt main term, including its exact triangular lag factor,
fits any prescribed logarithmic budget on the selected near-root grid. -/
theorem eventually_nearRoot_smallDenominatorMangoldtCorrelation_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range (packetFejerMesh n) →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
        |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      ∀ Q : ℕ, (Q : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) →
        let B : ℤ := 64 * ((packetFejerMesh n : ℤ) - 1)
        ‖∑ h ∈ Icc (-B) B, ((n : ℂ) - (↑|h| : ℂ)) *
          (intervalWeightFourierMoment (shiftedFejerPowerSum (packetFejerMesh n) J 64) h *
            smallDenominatorMangoldtCorrelation Q h)‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_nearRoot_smallDenominator_triangularFejerModelPair_le hε] with n hBudget
  intro H J hJ hNear hBack hMean Q hQ
  exact hBudget H J hJ hNear hBack hMean Q smallDenominatorMangoldtCenterCoeff hQ
    (fun _ hi => norm_smallDenominatorMangoldtCenterCoeff_le (smallDenominatorModelCenter_bounds hi).1)

/-- One grid simultaneously majorizes the near-root packet subset and gives
the Mangoldt-center budget for every small-denominator cutoff. -/
theorem eventually_exists_fejer_cover_smallDenominatorMangoldt_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Set ℝ, MeasurableSet H → H ⊆ Set.Icc (0 : ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      let M := packetFejerMesh n
      ∃ J : Finset ℕ, J ⊆ range M ∧
        (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
          |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) ∧
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) ∧
        (∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
          (1 / 4 : ℝ) ^ 64 * (∫ t in H, f t) ≤
            ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * f t) ∧
        ∀ Q : ℕ, (Q : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) →
          ‖triangularFejerModelPair n M J (smallDenominatorModelCenters Q)
            smallDenominatorModelPoint smallDenominatorMangoldtCenterCoeff‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_packetFejerMesh_scale, eventually_relaxedHalfPacket_measure_le,
    eventually_nearRoot_smallDenominatorMangoldtCorrelation_budget hε] with n hScale hVol hBudget
  intro H hH hUnit hPacket hNear M
  obtain ⟨J, hJ, hBack, hMean, hCover⟩ :=
    exists_fejer_weight_cover _ M (packetFejerMesh_pos n) hScale.1 H hH hUnit hPacket
  have hMean' := hMean.trans (mul_le_mul_of_nonneg_left hVol (by norm_num))
  exact ⟨J, hJ, hBack, hMean', hCover, hBudget H J hJ hNear hBack hMean'⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_smallDenominator_triangularFejerModelPair_le
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_smallDenominatorMangoldtCorrelation_budget
#print axioms Goldbach.PrivateResearch.eventually_exists_fejer_cover_smallDenominatorMangoldt_budget
