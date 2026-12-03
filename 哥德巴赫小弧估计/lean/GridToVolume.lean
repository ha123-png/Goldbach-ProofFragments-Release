import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set

namespace Goldbach.PrivateResearch

/-- If each point of `A` in `[0, 1)` belongs to a grid cell indexed by `s`, then
the volume of this intersection is at most the total length of those cells. -/
theorem volume_inter_unit_le_grid_count (A : Set ℝ) (M : ℕ) (s : Finset ℕ)
    (hM : 0 < M)
    (hindex : ∀ t ∈ A ∩ Ico (0 : ℝ) 1, ⌊(M : ℝ) * t⌋₊ ∈ s) :
    volume (A ∩ Ico (0 : ℝ) 1) ≤ ENNReal.ofReal ((s.card : ℝ) / (M : ℝ)) := by
  have hMreal : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let cell (i : ℕ) : Set ℝ := Ico ((i : ℝ) / M) (((i : ℝ) + 1) / M)
  have hcover : A ∩ Ico (0 : ℝ) 1 ⊆ ⋃ i ∈ s, cell i := by
    intro t ht
    let i := ⌊(M : ℝ) * t⌋₊
    have hcell : t ∈ cell i := by
      have hleft := Nat.floor_le (mul_nonneg hMreal.le ht.2.1)
      have hright := Nat.lt_floor_add_one ((M : ℝ) * t)
      exact ⟨(div_le_iff₀ hMreal).mpr (by simpa [i, mul_comm] using hleft),
        (lt_div_iff₀ hMreal).mpr (by simpa [i, mul_comm] using hright)⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hindex t ht, hcell⟩⟩
  have hcellVolume (i : ℕ) : volume (cell i) = ENNReal.ofReal ((M : ℝ)⁻¹) := by
    change volume (Ico ((i : ℝ) / M) (((i : ℝ) + 1) / M)) = _
    rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div]
  calc
    volume (A ∩ Ico (0 : ℝ) 1) ≤ volume (⋃ i ∈ s, cell i) := measure_mono hcover
    _ ≤ ∑ i ∈ s, volume (cell i) := measure_biUnion_finset_le s cell
    _ = ENNReal.ofReal ((s.card : ℝ) / (M : ℝ)) := by
      simp only [hcellVolume, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The same count bounds the integral of the indicator on `0..1`. The
endpoint convention changes the domain only on a null set. -/
theorem intervalIntegral_indicator_le_grid_count (A : Set ℝ) (hA : MeasurableSet A)
    (M : ℕ) (s : Finset ℕ) (hM : 0 < M)
    (hindex : ∀ t ∈ A ∩ Ico (0 : ℝ) 1, ⌊(M : ℝ) * t⌋₊ ∈ s) :
    intervalIntegral (A.indicator fun _ => (1 : ℝ)) 0 1 volume ≤ (s.card : ℝ) / (M : ℝ) := by
  have hvolume := volume_inter_unit_le_grid_count A M s hM hindex
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume)).symm,
    setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm, measureReal_def]
  have hnonneg : 0 ≤ (s.card : ℝ) / (M : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simpa only [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolume

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.volume_inter_unit_le_grid_count
#print axioms Goldbach.PrivateResearch.intervalIntegral_indicator_le_grid_count
