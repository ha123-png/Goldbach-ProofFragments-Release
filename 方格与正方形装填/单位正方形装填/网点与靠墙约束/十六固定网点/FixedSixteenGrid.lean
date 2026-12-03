import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
The sixteen fixed probes and the constants below come from the coordinating
window. Task2b5416a7b7e92f08c026f92a excludes the low-tilt case using the midpoint
of two centers in the same cell. Guzhou0806 R071 C028 uses a related fixed
four-by-four grid at a different container side and tilt threshold.
-/

namespace FixedSixteenGrid

noncomputable def side : ℝ := 4661 / 1000

noncomputable def width (a b : ℝ) : ℝ := |a| + |b|

noncomputable def gridPoint (j : Fin 4) : ℝ :=
  999 / 1000 + ((j : ℕ) : ℝ) * (2663 / 3000)

def Fits (x y a b : ℝ) : Prop :=
  a ^ 2 + b ^ 2 = 1 ∧ width a b ≤ 2 * x ∧ width a b ≤ 2 * (side - x) ∧
    width a b ≤ 2 * y ∧ width a b ≤ 2 * (side - y)

def Inside (x y a b X Y : ℝ) : Prop :=
  |a * (X - x) + b * (Y - y)| < 1 / 2 ∧
    |-b * (X - x) + a * (Y - y)| < 1 / 2

def AvoidsGrid (x y a b : ℝ) : Prop :=
  ∀ j k : Fin 4, ¬ Inside x y a b (gridPoint j) (gridPoint k)

def PairwiseInteriorDisjoint (x y a b : Fin 17 → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ X Y,
    Inside (x i) (y i) (a i) (b i) X Y → ¬ Inside (x j) (y j) (a j) (b j) X Y

private theorem gridPoint_zero : gridPoint 0 = 999 / 1000 := by norm_num [gridPoint]

private theorem gridPoint_one : gridPoint 1 = 566 / 300 := by norm_num [gridPoint]

private theorem gridPoint_two : gridPoint 2 = 8323 / 3000 := by norm_num [gridPoint]

private theorem gridPoint_three : gridPoint 3 = 3662 / 1000 := by norm_num [gridPoint]

private theorem nearest_gridPoint {x : ℝ} (hlo : 9 / 16 ≤ x) (hhi : x ≤ side - 9 / 16) :
    ∃ j : Fin 4, |gridPoint j - x| ≤ 2663 / 6000 := by
  by_cases h₁ : x ≤ 8657 / 6000
  · refine ⟨0, ?_⟩
    rw [gridPoint_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases h₂ : x ≤ 4661 / 2000
  · refine ⟨1, ?_⟩
    rw [gridPoint_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases h₃ : x ≤ 19309 / 6000
  · refine ⟨2, ?_⟩
    rw [gridPoint_two]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨3, ?_⟩
    rw [gridPoint_three]
    unfold side at hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem width_pos {a b : ℝ} (hunit : a ^ 2 + b ^ 2 = 1) : 0 < width a b := by
  unfold width
  by_contra h
  have hnonpos := le_of_not_gt h
  have ha : |a| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
  have hb : |b| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
  have ha2 := sq_abs a
  have hb2 := sq_abs b
  rw [ha] at ha2
  rw [hb] at hb2
  nlinarith only [ha2, hb2, hunit]

private theorem weighted_distance_to_gridPoint {x w : ℝ} (hw : 0 < w) (hwmax : w ≤ 9 / 8)
    (hlo : w ≤ 2 * x) (hhi : w ≤ 2 * (side - x)) :
    ∃ j : Fin 4, w * |gridPoint j - x| < 1 / 2 := by
  have hedge : w * (999 / 1000 - w / 2) < 1 / 2 := by
    nlinarith [sq_nonneg (w - 1)]
  by_cases hleft : x ≤ 999 / 1000
  · refine ⟨0, ?_⟩
    rw [gridPoint_zero, abs_of_nonneg (sub_nonneg.mpr hleft)]
    exact (mul_le_mul_of_nonneg_left (by linarith) hw.le).trans_lt hedge
  by_cases hright : 3662 / 1000 ≤ x
  · refine ⟨3, ?_⟩
    rw [gridPoint_three, abs_of_nonpos (sub_nonpos.mpr hright), neg_sub]
    unfold side at hhi
    exact (mul_le_mul_of_nonneg_left (by linarith) hw.le).trans_lt hedge
  · have hsegmentLo : 9 / 16 ≤ x := by linarith
    have hsegmentHi : x ≤ side - 9 / 16 := by unfold side; linarith
    obtain ⟨j, hj⟩ := nearest_gridPoint hsegmentLo hsegmentHi
    refine ⟨j, ?_⟩
    calc
      w * |gridPoint j - x| ≤ w * (2663 / 6000) := mul_le_mul_of_nonneg_left hj hw.le
      _ ≤ (9 / 8 : ℝ) * (2663 / 6000) := mul_le_mul_of_nonneg_right hwmax (by norm_num)
      _ < 1 / 2 := by norm_num

private theorem projection_lt_half (a b u v : ℝ)
    (hu : width a b * |u| < 1 / 2) (hv : width a b * |v| < 1 / 2) :
    |a * u + b * v| < 1 / 2 := by
  calc
    |a * u + b * v| ≤ |a| * |u| + |b| * |v| := by
      simpa only [abs_mul] using abs_add_le (a * u) (b * v)
    _ < 1 / 2 := by
      rcases le_total |u| |v| with hu_le | hv_le
      · calc
          |a| * |u| + |b| * |v| ≤ |a| * |v| + |b| * |v| :=
            add_le_add (mul_le_mul_of_nonneg_left hu_le (abs_nonneg a)) le_rfl
          _ = width a b * |v| := by unfold width; ring
          _ < 1 / 2 := hv
      · calc
          |a| * |u| + |b| * |v| ≤ |a| * |u| + |b| * |u| :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hv_le (abs_nonneg b))
          _ = width a b * |u| := by unfold width; ring
          _ < 1 / 2 := hu

private theorem inside_of_weighted_distance {x y a b X Y : ℝ}
    (hx : width a b * |X - x| < 1 / 2) (hy : width a b * |Y - y| < 1 / 2) :
    Inside x y a b X Y := by
  have hw : width (-b) a = width a b := by simp [width, add_comm]
  exact ⟨projection_lt_half a b _ _ hx hy,
    projection_lt_half (-b) a _ _ (hw.symm ▸ hx) (hw.symm ▸ hy)⟩

theorem hits_grid_of_width_le {x y a b : ℝ} (hfit : Fits x y a b)
    (hwidth : width a b ≤ 9 / 8) :
    ∃ j k : Fin 4, Inside x y a b (gridPoint j) (gridPoint k) := by
  obtain ⟨hunit, hxl, hxh, hyl, hyh⟩ := hfit
  obtain ⟨j, hj⟩ := weighted_distance_to_gridPoint (width_pos hunit) hwidth hxl hxh
  obtain ⟨k, hk⟩ := weighted_distance_to_gridPoint (width_pos hunit) hwidth hyl hyh
  exact ⟨j, k, inside_of_weighted_distance hj hk⟩

theorem avoids_grid_width_gt {x y a b : ℝ} (hfit : Fits x y a b)
    (havoid : AvoidsGrid x y a b) : 9 / 8 < width a b := by
  by_contra h
  obtain ⟨j, k, hjk⟩ := hits_grid_of_width_le hfit (le_of_not_gt h)
  exact havoid j k hjk

theorem packing_has_grid_avoider (x y a b : Fin 17 → ℝ)
    (hfit : ∀ i, Fits (x i) (y i) (a i) (b i))
    (hdis : PairwiseInteriorDisjoint x y a b) :
    ∃ i, 9 / 8 < width (a i) (b i) ∧ AvoidsGrid (x i) (y i) (a i) (b i) := by
  classical
  suffices h : ∃ i, AvoidsGrid (x i) (y i) (a i) (b i) by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, avoids_grid_width_gt (hfit i) hi, hi⟩
  by_contra hnone
  have everyHits (i : Fin 17) : ∃ p : Fin 4 × Fin 4,
      Inside (x i) (y i) (a i) (b i) (gridPoint p.1) (gridPoint p.2) := by
    by_contra hi
    exact hnone ⟨i, fun j k h => hi ⟨(j, k), h⟩⟩
  choose probes hits using everyHits
  have hinj : Function.Injective probes := by
    intro i j heq
    by_contra hne
    apply hdis i j hne _ _ (hits i)
    simpa only [heq] using hits j
  have hcard := Fintype.card_le_of_injective probes hinj
  norm_num at hcard

private theorem inside_of_distance_sq {x y a b X Y : ℝ} (hunit : a ^ 2 + b ^ 2 = 1)
    (hclose : (X - x) ^ 2 + (Y - y) ^ 2 < 1 / 4) : Inside x y a b X Y := by
  let u := a * (X - x) + b * (Y - y)
  let v := -b * (X - x) + a * (Y - y)
  have huv : u ^ 2 + v ^ 2 = (X - x) ^ 2 + (Y - y) ^ 2 := by
    calc
      u ^ 2 + v ^ 2 = (a ^ 2 + b ^ 2) * ((X - x) ^ 2 + (Y - y) ^ 2) := by
        dsimp [u, v]
        ring
      _ = _ := by rw [hunit, one_mul]
  have hu : u ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [huv, hclose, sq_nonneg v]
  have hv : v ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [huv, hclose, sq_nonneg u]
  change |u| < 1 / 2 ∧ |v| < 1 / 2
  simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    And.intro (sq_lt_sq.mp hu) (sq_lt_sq.mp hv)

private theorem sum_distance_sq_lt_quarter {u v : ℝ}
    (hu : |u| ≤ 23 / 100) (hv : |v| ≤ 2663 / 6000) : u ^ 2 + v ^ 2 < 1 / 4 := by
  have hu' : u ^ 2 ≤ (23 / 100 : ℝ) ^ 2 := sq_le_sq.mpr (by
    simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 100)] using hu)
  have hv' : v ^ 2 ≤ (2663 / 6000 : ℝ) ^ 2 := sq_le_sq.mpr (by
    simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2663 / 6000)] using hv)
  nlinarith only [hu', hv']

theorem grid_avoider_axis_separation {x y a b : ℝ} (hfit : Fits x y a b)
    (havoid : AvoidsGrid x y a b) :
    (∀ j : Fin 4, 23 / 100 < |gridPoint j - x|) ∧
      (∀ k : Fin 4, 23 / 100 < |gridPoint k - y|) := by
  have hw := avoids_grid_width_gt hfit havoid
  obtain ⟨hunit, hxl, hxh, hyl, hyh⟩ := hfit
  obtain ⟨j, hj⟩ := nearest_gridPoint (x := x)
    (by linarith only [hw, hxl]) (by linarith only [hw, hxh])
  obtain ⟨k, hk⟩ := nearest_gridPoint (x := y)
    (by linarith only [hw, hyl]) (by linarith only [hw, hyh])
  constructor
  · intro i
    by_contra hi
    exact havoid i k (inside_of_distance_sq hunit (sum_distance_sq_lt_quarter (le_of_not_gt hi) hk))
  · intro i
    by_contra hi
    have hc := sum_distance_sq_lt_quarter (le_of_not_gt hi) hj
    rw [add_comm] at hc
    exact havoid j i (inside_of_distance_sq hunit hc)

theorem left_grid_avoider_center_lt {x y a b : ℝ} (hfit : Fits x y a b)
    (havoid : AvoidsGrid x y a b) (hleft : x ≤ 1) : x < 769 / 1000 := by
  have hx := (grid_avoider_axis_separation hfit havoid).1 0
  rw [gridPoint_zero] at hx
  rcases lt_abs.mp hx with h | h <;> linarith

theorem southwest_anchor_hits {a b : ℝ} (hfit : Fits (546 / 1000) (546 / 1000) a b) :
    Inside (546 / 1000) (546 / 1000) a b (gridPoint 0) (gridPoint 0) := by
  have hwidth := hfit.2.1
  have hdist : |gridPoint 0 - (546 / 1000 : ℝ)| = 453 / 1000 := by
    rw [gridPoint_zero]
    norm_num
  have h : width a b * |gridPoint 0 - (546 / 1000 : ℝ)| < 1 / 2 := by
    rw [hdist]
    exact (mul_le_mul_of_nonneg_right hwidth (by norm_num)).trans_lt (by norm_num)
  exact inside_of_weighted_distance h h

theorem explicit_southwest_anchor :
    Fits (546 / 1000) (546 / 1000) (220 / 221) (21 / 221) ∧
      109 / 100 < width (220 / 221) (21 / 221) ∧
      Inside (546 / 1000) (546 / 1000) (220 / 221) (21 / 221) (gridPoint 0) (gridPoint 0) := by
  have hfit : Fits (546 / 1000) (546 / 1000) (220 / 221) (21 / 221) := by
    norm_num [Fits, width, side]
  exact ⟨hfit, by norm_num [width], southwest_anchor_hits hfit⟩

end FixedSixteenGrid

#print axioms FixedSixteenGrid.hits_grid_of_width_le
#print axioms FixedSixteenGrid.packing_has_grid_avoider
#print axioms FixedSixteenGrid.grid_avoider_axis_separation
#print axioms FixedSixteenGrid.left_grid_avoider_center_lt
#print axioms FixedSixteenGrid.explicit_southwest_anchor
