import FrozenSparseRationalArcs
import DyadicPrimeEnergyProjection

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- A bound on the covered set alone pays for its energy in terms of the sum
of arc lengths. The chosen numerator sets may already be restricted by a mask. -/
theorem integral_covered_rational_rows_le_uniform_energy {D : Set ℝ}
    (hD : MeasurableSet D) (hI : D ⊆ Set.Icc 0 1)
    (Q : Finset ℕ) (A : ℕ → Finset ℕ) (r : ℕ → ℝ) (F : ℝ → ℝ)
    (hF : Continuous F) (hF₀ : ∀ t, 0 ≤ F t)
    {Y : ℝ} (hY : 0 ≤ Y) (hr : ∀ q ∈ Q, 0 ≤ r q)
    (hCover : ∀ t ∈ D, ∃ q ∈ Q, ∃ a ∈ A q, t ∈ orbitArc q a (r q))
    (hPoint : ∀ t ∈ D, F t ≤ Y) :
    (∫ t in D, F t) ≤ 2 * Y * ∑ q ∈ Q, r q * ((A q).card : ℝ) := by
  have hRows := integral_covered_rational_arc_sum hD hD (Set.Subset.rfl : D ⊆ D) hI
    Q A r F hF hF₀ hCover
  have hMask : ∀ t, D.indicator F t ≤ Y := by
    intro t
    by_cases ht : t ∈ D
    · rw [Set.indicator_of_mem ht]
      exact hPoint t ht
    · rwa [Set.indicator_of_notMem ht]
  have hArc (q : ℕ) (hq : q ∈ Q) (a : ℕ) :
      (∫ t in orbitArc q a (r q), D.indicator F t) ≤ 2 * Y * r q := by
    let c : ℝ := (a : ℝ) / q
    change (∫ t in Set.Icc (c - r q) (c + r q), D.indicator F t) ≤ _
    have hInt : IntegrableOn (D.indicator F) (Set.Icc (c - r q) (c + r q)) :=
      hF.continuousOn.integrableOn_Icc.indicator hD
    have hYInt : IntegrableOn (fun _ : ℝ => Y) (Set.Icc (c - r q) (c + r q)) :=
      continuous_const.continuousOn.integrableOn_Icc
    calc
      _ ≤ ∫ _t in Set.Icc (c - r q) (c + r q), Y :=
        setIntegral_mono_on hInt hYInt measurableSet_Icc (fun t _ => hMask t)
      _ = _ := by
        have hLR : c - r q ≤ c + r q := by linarith only [hr q hq]
        rw [setIntegral_const, Real.volume_real_Icc_of_le hLR, smul_eq_mul]
        ring
  calc
    _ ≤ ∑ q ∈ Q, ∑ a ∈ A q, ∫ t in orbitArc q a (r q), D.indicator F t := hRows
    _ ≤ ∑ q ∈ Q, ∑ _a ∈ A q, 2 * Y * r q :=
      sum_le_sum (fun q hq => sum_le_sum (fun a _ => hArc q hq a))
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      rw [sum_const, nsmul_eq_mul]
      ring

/-- The true frozen spectrum version, retaining the weight of each denominator. -/
theorem frozenPrimeEnergy_farey_rows_le {n : ℕ} {D : Set ℝ}
    (hD : MeasurableSet D) (hI : D ⊆ Set.Icc 0 1)
    (Q : Finset ℕ) (A : ℕ → Finset ℕ) (r : ℕ → ℝ)
    {Y : ℝ} (hY : 0 ≤ Y) (hr : ∀ q ∈ Q, 0 ≤ r q)
    (hCover : ∀ t ∈ D, ∃ q ∈ Q, ∃ a ∈ A q, t ∈ orbitArc q a (r q))
    (hPoint : ∀ t ∈ D, ‖frozenPrimeSpectrum n t‖^2 ≤ Y) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
      2 * Y * ∑ q ∈ Q, r q * ((A q).card : ℝ) := by
  let W (t : ℝ) := ‖frozenPrimeSpectrum n t‖^2
  have hW : Continuous W := by
    dsimp [W]
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  exact integral_covered_rational_rows_le_uniform_energy hD hI Q A r W hW
    (fun _ => sq_nonneg _) hY hr hCover hPoint

/-- A dyadic shell specialization when only the total number of chosen
centers and the maximum radius are needed. -/
theorem frozenPrimeEnergy_farey_shell_le {n H : ℕ} {D : Set ℝ}
    (hD : MeasurableSet D) (hI : D ⊆ Set.Icc 0 1)
    (A : ℕ → Finset ℕ) (r : ℕ → ℝ)
    {R C Y : ℝ} (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (hr : ∀ q ∈ Ico H (2 * H), 0 ≤ r q ∧ r q ≤ R)
    (hCount : (∑ q ∈ Ico H (2 * H), ((A q).card : ℝ)) ≤ C)
    (hCover : ∀ t ∈ D, ∃ q ∈ Ico H (2 * H), ∃ a ∈ A q, t ∈ orbitArc q a (r q))
    (hPoint : ∀ t ∈ D, ‖frozenPrimeSpectrum n t‖^2 ≤ Y) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ 2 * R * C * Y := by
  have hWeights : (∑ q ∈ Ico H (2 * H), r q * ((A q).card : ℝ)) ≤ R * C := calc
    _ ≤ ∑ q ∈ Ico H (2 * H), R * ((A q).card : ℝ) :=
      sum_le_sum (fun q hq => mul_le_mul_of_nonneg_right (hr q hq).2 (Nat.cast_nonneg _))
    _ = R * ∑ q ∈ Ico H (2 * H), ((A q).card : ℝ) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hCount hR
  calc
    _ ≤ 2 * Y * ∑ q ∈ Ico H (2 * H), r q * ((A q).card : ℝ) :=
      frozenPrimeEnergy_farey_rows_le hD hI (Ico H (2 * H)) A r hY
        (fun q hq => (hr q hq).1) hCover hPoint
    _ ≤ (2 * Y) * (R * C) := mul_le_mul_of_nonneg_left hWeights (by positivity)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenPrimeEnergy_farey_rows_le
#print axioms Goldbach.PrivateResearch.frozenPrimeEnergy_farey_shell_le

