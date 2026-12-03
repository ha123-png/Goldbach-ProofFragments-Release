import PacketCellScale
import PeriodicCellOccupancy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem mesh_cell_length (M i : ℕ) :
    ((i + 1 : ℕ) : ℝ) / (M : ℝ) - (i : ℝ) / M = 1 / (M : ℝ) := by
  rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]

private theorem mesh_cell_subset_unit {M i : ℕ} (hM : 0 < M) (hi : i < M) :
    periodCell M i ⊆ Set.Ioc (0 : ℝ) 1 := by
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  apply Set.Ioc_subset_Ioc
  · exact div_nonneg (Nat.cast_nonneg _) hMR.le
  · exact (div_le_iff₀ hMR).mpr (by simpa only [one_mul] using
      (Nat.cast_le.mpr (Nat.succ_le_of_lt hi) : ((i + 1 : ℕ) : ℝ) ≤ M))

private theorem mesh_cellUnion_volume_real {M : ℕ} (hM : 0 < M) (S : Finset ℕ) :
    volume.real (periodCellUnion M S) = (S.card : ℝ) / (M : ℝ) := by
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hDis : (↑S : Set ℕ).PairwiseDisjoint (periodCell M) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro t hti htj
    change (i : ℝ) / M < t ∧ t ≤ ((i + 1 : ℕ) : ℝ) / M at hti
    change (j : ℝ) / M < t ∧ t ≤ ((j + 1 : ℕ) : ℝ) / M at htj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have h := (div_le_div_iff_of_pos_right hMR).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hij))
      exact (not_lt_of_ge (hti.2.trans h)) htj.1
    · have h := (div_le_div_iff_of_pos_right hMR).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hji))
      exact (not_lt_of_ge (htj.2.trans h)) hti.1
  have hVol (i : ℕ) : volume.real (periodCell M i) = 1 / (M : ℝ) := by
    rw [periodCell, Real.volume_real_Ioc_of_le, mesh_cell_length]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hMR.le
  unfold periodCellUnion
  rw [measureReal_biUnion_finset (f := periodCell M) hDis (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_Ioc_lt_top.ne)]
  simp only [hVol, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- The two endpoint representatives of each occupied cell give a periodic
mesh covering, including points represented by either endpoint of `[0,1]`.
Counting cells with `Ioc` avoids charging a shared endpoint twice in the measure. -/
theorem exists_fejer_packet_cells (m M : ℕ) (hM : 0 < M)
    (H : Set ℝ) (hUnit : H ⊆ Set.Icc (0 : ℝ) 1)
    (hPacket : ∀ t ∈ H, (m : ℝ) / 2 < ImprovedPacketTail.packet m t)
    (hOsc : ∀ x y : ℝ, |x - y| ≤ 1 / (M : ℝ) →
      ImprovedPacketTail.packet m x - ImprovedPacketTail.packet m y ≤ 1) :
    ∃ J : Finset ℕ, J ⊆ range M ∧
      (∀ t ∈ H, ∃ j ∈ J, ∃ z : ℤ, |t - ((j : ℝ) / M + (z : ℝ))| ≤ 1 / (2 * (M : ℝ))) ∧
      (∀ j ∈ J, ∃ t ∈ H, ∃ z : ℤ, |t - ((j : ℝ) / M + (z : ℝ))| ≤ 1 / (M : ℝ)) ∧
      (J.card : ℝ) / M ≤ 2 * volume.real (relaxedHalfPacketWindow m 1) := by
  classical
  let left (i : ℕ) : ℝ := (i : ℝ) / (M : ℝ)
  let right (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) / (M : ℝ)
  let closedCell (i : ℕ) := Set.Icc (left i) (right i)
  let S := (range M).filter (fun i => ∃ t ∈ H, t ∈ closedCell i)
  let next (i : ℕ) : ℕ := (i + 1) % M
  let J := S ∪ S.image next
  let E := relaxedHalfPacketWindow m 1
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hGrid : Set.Ioc (0 : ℝ) 1 ⊆ periodCellUnion M (range M) := by
    simpa only [periodCellUnion, periodCell, Nat.cast_zero, zero_div, div_self hMR.ne'] using
      Ioc_subset_biUnion_Ioc M (fun i : ℕ => (i : ℝ) / (M : ℝ))
  have hHalf : 1 / (M : ℝ) = 2 * (1 / (2 * (M : ℝ))) := by
    field_simp [hMR.ne']
  have hShift (i : ℕ) : (next i : ℝ) / M + (((i + 1) / M : ℕ) : ℝ) = right i := by
    have hQuot : ((i + 1 : ℕ) : ℝ) = (((i + 1) / M : ℕ) : ℝ) * M + (next i : ℝ) := by
      exact_mod_cast (Nat.div_add_mod' (i + 1) M).symm
    change (next i : ℝ) / M + (((i + 1) / M : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) / M
    rw [hQuot, add_div, mul_div_cancel_right₀ _ hMR.ne', add_comm]
  have hCover : ∀ t ∈ H, ∃ i ∈ S, t ∈ closedCell i := by
    intro t ht
    have hCell : ∃ i ∈ range M, t ∈ closedCell i := by
      by_cases hZero : t = 0
      · subst t
        refine ⟨0, Finset.mem_range.mpr hM, ?_⟩
        have hLo : left 0 = 0 := by simp [left]
        exact Set.mem_Icc.mpr ⟨hLo.le, div_nonneg (Nat.cast_nonneg _) hMR.le⟩
      · have hPos : 0 < t := lt_of_le_of_ne (hUnit ht).1 (Ne.symm hZero)
        obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hGrid ⟨hPos, (hUnit ht).2⟩)
        exact ⟨i, hi, hti.1.le, hti.2⟩
    obtain ⟨i, hi, hti⟩ := hCell
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, t, ht, hti⟩, hti⟩
  have hUnion : periodCellUnion M S ⊆ E := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨hiRange, x, hx, hxi⟩ := Finset.mem_filter.mp hi
    have hxLo : left i ≤ x := hxi.1
    have hxHi : x ≤ right i := hxi.2
    have htLo : left i < t := hti.1
    have htHi : t ≤ right i := hti.2
    have hLen : right i - left i = 1 / (M : ℝ) := mesh_cell_length M i
    have hDist : |x - t| ≤ 1 / (M : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨mesh_cell_subset_unit hM (Finset.mem_range.mp hiRange) hti, ?_⟩
    change (m : ℝ) / 2 - 1 < ImprovedPacketTail.packet m t
    linarith only [hPacket x hx, hOsc x t hDist]
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hS | hNext
    · exact (Finset.mem_filter.mp hS).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hNext
      exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  · intro t ht
    obtain ⟨i, hi, hti⟩ := hCover t ht
    have hLo : left i ≤ t := hti.1
    have hHi : t ≤ right i := hti.2
    have hLen : right i - left i = 1 / (M : ℝ) := mesh_cell_length M i
    by_cases hLeft : t - left i ≤ 1 / (2 * (M : ℝ))
    · refine ⟨i, Finset.mem_union_left _ hi, 0, ?_⟩
      simpa only [left, Int.cast_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hLo)] using hLeft
    · have hRight : |t - right i| ≤ 1 / (2 * (M : ℝ)) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hHi)]
        linarith only [hLen, hHalf, lt_of_not_ge hLeft]
      refine ⟨next i, Finset.mem_union_right _ (Finset.mem_image_of_mem next hi), ((i + 1) / M : ℕ), ?_⟩
      simpa only [Int.cast_natCast, hShift i] using hRight
  · intro j hj
    rcases Finset.mem_union.mp hj with hS | hNext
    · obtain ⟨_, t, ht, hti⟩ := Finset.mem_filter.mp hS
      refine ⟨t, ht, 0, ?_⟩
      simp only [Int.cast_zero, add_zero]
      change |t - left j| ≤ 1 / (M : ℝ)
      rw [abs_of_nonneg (sub_nonneg.mpr hti.1)]
      have hLen : right j - left j = 1 / (M : ℝ) := mesh_cell_length M j
      linarith only [hti.2, hLen]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hNext
      obtain ⟨_, t, ht, hti⟩ := Finset.mem_filter.mp hi
      refine ⟨t, ht, ((i + 1) / M : ℕ), ?_⟩
      rw [Int.cast_natCast, hShift i, abs_of_nonpos (sub_nonpos.mpr hti.2)]
      have hLen : right i - left i = 1 / (M : ℝ) := mesh_cell_length M i
      linarith only [hti.1, hLen]
  · have hCard : J.card ≤ 2 * S.card := by
      have h := Finset.card_union_le S (S.image next)
      have hImage : (S.image next).card ≤ S.card := Finset.card_image_le
      change J.card ≤ S.card + (S.image next).card at h
      omega
    have hEsub : E ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
    have hE : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hEsub) measure_Ioc_lt_top).ne
    calc
      _ ≤ (2 * (S.card : ℝ)) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hCard) hMR.le
      _ = 2 * volume.real (periodCellUnion M S) := by rw [mesh_cellUnion_volume_real hM, mul_div_assoc]
      _ ≤ 2 * volume.real E := mul_le_mul_of_nonneg_left (measureReal_mono hUnion hE) (by norm_num)

/-- The raw packet Lipschitz bound gives the oscillation hypothesis as soon as
the periodic mesh is at least `16 * 2 ^ m`. -/
theorem exists_fejer_packet_cells_of_scale (m M : ℕ) (hM : 0 < M)
    (hScale : 16 * (2 : ℝ) ^ m ≤ (M : ℝ))
    (H : Set ℝ) (hUnit : H ⊆ Set.Icc (0 : ℝ) 1)
    (hPacket : ∀ t ∈ H, (m : ℝ) / 2 < ImprovedPacketTail.packet m t) :
    ∃ J : Finset ℕ, J ⊆ range M ∧
      (∀ t ∈ H, ∃ j ∈ J, ∃ z : ℤ, |t - ((j : ℝ) / M + (z : ℝ))| ≤ 1 / (2 * (M : ℝ))) ∧
      (∀ j ∈ J, ∃ t ∈ H, ∃ z : ℤ, |t - ((j : ℝ) / M + (z : ℝ))| ≤ 1 / (M : ℝ)) ∧
      (J.card : ℝ) / M ≤ 2 * volume.real (relaxedHalfPacketWindow m 1) := by
  apply exists_fejer_packet_cells m M hM H hUnit hPacket
  intro x y hxy
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  calc
    _ ≤ |ImprovedPacketTail.packet m x - ImprovedPacketTail.packet m y| := le_abs_self _
    _ ≤ (16 * (2 : ℝ) ^ m) * |x - y| := packet_abs_sub_le m x y
    _ ≤ (M : ℝ) * (1 / (M : ℝ)) := mul_le_mul hScale hxy (abs_nonneg _) hMR.le
    _ = 1 := by rw [← mul_div_assoc, mul_one, div_self hMR.ne']

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.exists_fejer_packet_cells
#print axioms Goldbach.PrivateResearch.exists_fejer_packet_cells_of_scale
