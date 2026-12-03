module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Goldbach.PrivateResearch

/-- The real mesh cell includes its right endpoint and excludes its left. -/
noncomputable def periodCell (p i : ℕ) : Set ℝ :=
  Set.Ioc ((i : ℝ) / (p : ℝ)) (((i + 1 : ℕ) : ℝ) / (p : ℝ))

noncomputable def periodCellUnion (p : ℕ) (S : Finset ℕ) : Set ℝ :=
  ⋃ i ∈ S, periodCell p i

private theorem periodCell_right (p i : ℕ) :
    ((i + 1 : ℕ) : ℝ) / (p : ℝ) = (i : ℝ) / p + 1 / p := by
  rw [Nat.cast_add, Nat.cast_one, add_div]

private theorem periodCell_subset_unit {p i : ℕ} (hp : 0 < p) (hi : i < p) :
    periodCell p i ⊆ Set.Ioc (0 : ℝ) 1 := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  apply Set.Ioc_subset_Ioc
  · exact div_nonneg (Nat.cast_nonneg _) hpR.le
  · exact (div_le_iff₀ hpR).mpr (by simpa only [one_mul] using
      (Nat.cast_le.mpr (Nat.succ_le_of_lt hi) : ((i + 1 : ℕ) : ℝ) ≤ p))

private theorem periodCell_pairwise_disjoint {p : ℕ} (hp : 0 < p) (S : Finset ℕ) :
    (↑S : Set ℕ).PairwiseDisjoint (periodCell p) := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  change (i : ℝ) / p < t ∧ t ≤ ((i + 1 : ℕ) : ℝ) / p at hti
  change (j : ℝ) / p < t ∧ t ≤ ((j + 1 : ℕ) : ℝ) / p at htj
  rcases lt_or_gt_of_ne hij with hij | hji
  · have h := (div_le_div_iff_of_pos_right hpR).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hij))
    exact (not_lt_of_ge (hti.2.trans h)) htj.1
  · have h := (div_le_div_iff_of_pos_right hpR).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hji))
    exact (not_lt_of_ge (htj.2.trans h)) hti.1

/-- A single mesh cell carries exactly one `p`-th of the full integral. -/
theorem periodic_cell_integral_eq {p : ℕ} (hp : 0 < p) {F : ℝ → ℝ}
    (hFc : Continuous F) (hPer : Function.Periodic F (1 / (p : ℝ))) (i : ℕ) :
    (∫ t in periodCell p i, F t) = (1 / (p : ℝ)) * (∫ t in (0 : ℝ)..1, F t) := by
  let T : ℝ := 1 / (p : ℝ)
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hT : 0 < T := one_div_pos.mpr hpR
  have hInt (u v : ℝ) : IntervalIntegrable F volume u v := hFc.intervalIntegrable u v
  have hScale : (p : ℝ) * T = 1 := by
    change (p : ℝ) * (1 / (p : ℝ)) = 1
    rw [← mul_div_assoc, mul_one, div_self hpR.ne']
  have hUnit : (∫ t in (0 : ℝ)..1, F t) = (p : ℝ) * (∫ t in (0 : ℝ)..T, F t) := by
    have h := hPer.intervalIntegral_add_zsmul_eq (p : ℤ) 0 hInt
    simpa only [T, zero_add, zsmul_eq_mul, Int.cast_natCast,
      show (p : ℝ) * (1 / (p : ℝ)) = 1 by exact hScale] using h
  have hCell : (∫ t in periodCell p i, F t) = ∫ t in (0 : ℝ)..T, F t := by
    rw [periodCell, periodCell_right, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hT.le)]
    simpa only [T, zero_add] using hPer.intervalIntegral_add_eq ((i : ℝ) / p) 0
  rw [hCell, hUnit, ← mul_assoc, mul_comm (1 / (p : ℝ)), hScale, one_mul]

/-- On a union of full cells, the periodic integral is its measure times the
integral over the full unit interval. -/
theorem periodic_cellUnion_integral_eq {p : ℕ} (hp : 0 < p) {F : ℝ → ℝ}
    (hFc : Continuous F) (hPer : Function.Periodic F (1 / (p : ℝ))) (S : Finset ℕ) :
    (∫ t in periodCellUnion p S, F t) =
      volume.real (periodCellUnion p S) * (∫ t in (0 : ℝ)..1, F t) := by
  have hDis := periodCell_pairwise_disjoint hp S
  have hCellInt (i : ℕ) : IntegrableOn F (periodCell p i) := (hFc.intervalIntegrable _ _).1
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hCellVol (i : ℕ) : volume.real (periodCell p i) = 1 / (p : ℝ) := by
    rw [periodCell, periodCell_right, Real.volume_real_Ioc_of_le
      (le_add_of_nonneg_right (one_div_nonneg.mpr hpR.le)), add_sub_cancel_left]
  unfold periodCellUnion
  rw [integral_biUnion_finset S (s := periodCell p) (fun _ _ => measurableSet_Ioc) hDis
      (fun i _ => hCellInt i),
    measureReal_biUnion_finset (f := periodCell p) hDis (fun _ _ => measurableSet_Ioc)
      (fun _ _ => measure_Ioc_lt_top.ne),
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by rw [periodic_cell_integral_eq hp hFc hPer, hCellVol])

/-- If every mesh cell meeting `H` is contained in `E`, the integral on `H`
is bounded by the measure of `E` times the full integral. -/
theorem periodic_occupied_integral_le {p : ℕ} (hp : 0 < p) {F : ℝ → ℝ}
    (hFc : Continuous F) (hFn : ∀ t, 0 ≤ F t) (hPer : Function.Periodic F (1 / (p : ℝ)))
    {H E : Set ℝ} (hH : H ⊆ Set.Ioc (0 : ℝ) 1) (hE : E ⊆ Set.Ioc (0 : ℝ) 1)
    (hCover : ∀ i < p, (∃ t ∈ periodCell p i, t ∈ H) → periodCell p i ⊆ E) :
    (∫ t in H, F t) ≤ volume.real E * (∫ t in (0 : ℝ)..1, F t) := by
  classical
  let S := (Finset.range p).filter (fun i => ∃ t ∈ periodCell p i, t ∈ H)
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hGrid : Set.Ioc (0 : ℝ) 1 ⊆ periodCellUnion p (Finset.range p) := by
    simpa only [periodCellUnion, periodCell, Nat.cast_zero, zero_div, div_self hpR.ne'] using
      Ioc_subset_biUnion_Ioc p (fun i : ℕ => (i : ℝ) / (p : ℝ))
  have hHS : H ⊆ periodCellUnion p S := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hGrid (hH ht))
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, t, hti, ht⟩, hti⟩
  have hSE : periodCellUnion p S ⊆ E := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨hi, hOcc⟩ := Finset.mem_filter.mp hi
    exact hCover i (Finset.mem_range.mp hi) hOcc hti
  have hSInt : IntegrableOn F (periodCellUnion p S) :=
    (hFc.intervalIntegrable (μ := volume) 0 1).1.mono_set (hSE.trans hE)
  have hEFinite : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE) measure_Ioc_lt_top).ne
  have hUnit : 0 ≤ (∫ t in (0 : ℝ)..1, F t) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => hFn t)
  calc
    _ ≤ ∫ t in periodCellUnion p S, F t :=
      setIntegral_mono_set hSInt (ae_of_all _ hFn) (ae_of_all _ (fun _ ht => hHS ht))
    _ = _ := periodic_cellUnion_integral_eq hp hFc hPer S
    _ ≤ _ := mul_le_mul_of_nonneg_right (measureReal_mono hSE hEFinite) hUnit

/-- Oscillation over one mesh cell controls the threshold relaxation needed
in the periodic integral bound. -/
theorem periodic_superlevel_integral_le_of_oscillation {p : ℕ} (hp : 0 < p) {F : ℝ → ℝ}
    (hFc : Continuous F) (hFn : ∀ t, 0 ≤ F t) (hPer : Function.Periodic F (1 / (p : ℝ)))
    {G : ℝ → ℝ} {c Δ : ℝ} (hOsc : ∀ s t, |s - t| ≤ 1 / (p : ℝ) → G s - G t ≤ Δ) :
    (∫ t in Set.Ioc (0 : ℝ) 1 ∩ {t | c < G t}, F t) ≤
      volume.real (Set.Ioc (0 : ℝ) 1 ∩ {t | c - Δ < G t}) * (∫ t in (0 : ℝ)..1, F t) := by
  apply periodic_occupied_integral_le hp hFc hFn hPer Set.inter_subset_left Set.inter_subset_left
  intro i hi hOcc t ht
  obtain ⟨s, hs, hsLevel⟩ := hOcc
  refine ⟨periodCell_subset_unit hp hi ht, ?_⟩
  have hsHi : s ≤ (i : ℝ) / p + 1 / p := hs.2.trans_eq (periodCell_right p i)
  have htHi : t ≤ (i : ℝ) / p + 1 / p := ht.2.trans_eq (periodCell_right p i)
  have hsLo : (i : ℝ) / p < s := hs.1
  have htLo : (i : ℝ) / p < t := ht.1
  have hDist : |s - t| ≤ 1 / (p : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hLevel : c < G s := hsLevel.2
  change c - Δ < G t
  linarith only [hOsc s t hDist, hLevel]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.periodic_cell_integral_eq
#print axioms Goldbach.PrivateResearch.periodic_occupied_integral_le
#print axioms Goldbach.PrivateResearch.periodic_superlevel_integral_le_of_oscillation
