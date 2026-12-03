import FejerCellLower
import CardinalFejerGrid
import FejerPacketCells
import FejerFiniteSpectrum
import Mathlib.Tactic.FunProp

open Finset MeasureTheory OAI.Problem337

namespace Goldbach.PrivateResearch

theorem fejer_weight_continuous (M : ℕ) (J : Finset ℕ) :
    Continuous (shiftedFejerPowerSum M J 64) := by
  unfold shiftedFejerPowerSum normalizedFejer RealPhase.phase
  fun_prop

theorem fejer_weight_between_zero_and_grid {M : ℕ} (hM : 0 < M) (J : Finset ℕ) (t : ℝ) :
    0 ≤ shiftedFejerPowerSum M J 64 t ∧
    shiftedFejerPowerSum M J 64 t ≤ ∑ j ∈ J, normalizedFejer M (t-(j:ℝ)/M) := by
  refine ⟨sum_nonneg (fun j _ => pow_nonneg (normalizedFejer_nonneg M _) _),?_⟩
  apply sum_le_sum
  intro j _
  exact pow_le_of_le_one (normalizedFejer_nonneg M _) (normalizedFejer_le_one hM _) (by decide)

theorem fejer_weight_mean_le {M : ℕ} (hM : 0 < M) (J : Finset ℕ) :
    (∫ t in (0:ℝ)..1, shiftedFejerPowerSum M J 64 t) ≤ (J.card:ℝ)/M := by
  rw [← integral_normalizedFejer_grid_partial hM J]
  apply intervalIntegral.integral_mono_on zero_le_one ((fejer_weight_continuous M J).intervalIntegrable ..)
  · apply Continuous.intervalIntegrable
    unfold normalizedFejer RealPhase.phase
    fun_prop
  · exact fun t _ => (fejer_weight_between_zero_and_grid hM J t).2

theorem fejer_weight_majorizes_at_near_grid_point {M : ℕ} (hM : 0 < M) (J : Finset ℕ)
    {t : ℝ} {j : ℕ} (hj : j ∈ J) {z : ℤ} (ht : |t-((j:ℝ)/M+(z:ℝ))| ≤ 1/(2*(M:ℝ))) :
    (1/4 : ℝ)^64 ≤ shiftedFejerPowerSum M J 64 t := by
  rw [← sub_sub] at ht
  have h := normalizedFejer_ge_quarter_of_near_integer hM z ht
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) h 64).trans
    (single_le_sum (f := fun i : ℕ => (normalizedFejer M (t-(i:ℝ)/M))^64)
      (fun i _ => pow_nonneg (normalizedFejer_nonneg M _) _) hj)

/-- A single finite nonnegative Fourier weight majorizes every nonnegative
integrand on this particular packet subset. Its mean is bounded by the
measure of a relaxed packet and each selected point is tied to the subset. -/
theorem exists_fejer_weight_cover (m M : ℕ) (hM : 0 < M) (hScale : 16*(2:ℝ)^m ≤ M)
    (H : Set ℝ) (hH : MeasurableSet H) (hSub : H ⊆ Set.Icc (0:ℝ) 1)
    (hPacket : ∀ t ∈ H, (m:ℝ)/2 < ImprovedPacketTail.packet m t) :
    ∃ J : Finset ℕ, J ⊆ range M ∧
      (∀ j ∈ J, ∃ t ∈ H, ∃ z : ℤ, |t-((j:ℝ)/M+(z:ℝ))| ≤ 1/(M:ℝ)) ∧
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum M J 64 t) ≤
        2 * volume.real (relaxedHalfPacketWindow m 1) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
        (1/4:ℝ)^64 * (∫ t in H, f t) ≤ ∫ t in (0:ℝ)..1, shiftedFejerPowerSum M J 64 t * f t := by
  obtain ⟨J,hJ,hCover,hBack,hCard⟩ := exists_fejer_packet_cells_of_scale m M hM hScale H hSub hPacket
  refine ⟨J,hJ,hBack,(fejer_weight_mean_le hM J).trans hCard,?_⟩
  intro f hf hf₀
  have hI : IntervalIntegrable (H.indicator f) volume 0 1 :=
    ⟨(hf.intervalIntegrable ..).1.indicator hH,(hf.intervalIntegrable ..).2.indicator hH⟩
  have hi : (∫ t in (0:ℝ)..1, H.indicator f t) = ∫ t in H, f t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      integral_indicator hH, Measure.restrict_restrict hH, Set.inter_eq_left.mpr hSub]
  rw [← hi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (hI.const_mul _)
    (((fejer_weight_continuous M J).mul hf).intervalIntegrable ..)
  intro t _
  by_cases ht : t ∈ H
  · obtain ⟨j,hj,z,hz⟩ := hCover t ht
    rw [Set.indicator_of_mem ht]
    exact mul_le_mul_of_nonneg_right (fejer_weight_majorizes_at_near_grid_point hM J hj hz) (hf₀ t)
  · rw [Set.indicator_of_notMem ht,mul_zero]
    exact mul_nonneg (fejer_weight_between_zero_and_grid hM J t).1 (hf₀ t)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.exists_fejer_weight_cover
