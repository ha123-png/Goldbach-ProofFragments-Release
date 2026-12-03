import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Strict interior as in the second hypothesis of Cut7e60403524d6032f2d2f9b93.
The witness is from rows 8 and 11 (zero based) of incircle_obstruction.json,
using the point and radius checked in overlap_boxes.json.
-/

namespace SquarePacking.OverlapBoxes

def inside (x y a b X Y : ℝ) : Prop :=
  |a * (X - x) + b * (Y - y)| < 1 / 2 ∧
    |-b * (X - x) + a * (Y - y)| < 1 / 2

noncomputable def halfA (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
noncomputable def halfB (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

theorem half_angle_unit (t : ℝ) : halfA t ^ 2 + halfB t ^ 2 = 1 := by
  have ht : 1 + t ^ 2 ≠ 0 := by linarith [sq_nonneg t]
  unfold halfA halfB
  field_simp [ht]
  ring

private theorem direction_sum (t : ℝ) : |halfA t| + |halfB t| ≤ 3 / 2 := by
  have hsq : (|halfA t| + |halfB t|) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    nlinarith [half_angle_unit t, sq_abs (halfA t), sq_abs (halfB t),
      sq_nonneg (|halfA t| - |halfB t|)]
  exact (sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).mp hsq

theorem half_angle_move (s t : ℝ) :
    |halfA s - halfA t| ≤ 2 * |s - t| ∧ |halfB s - halfB t| ≤ 2 * |s - t| := by
  have hs : 1 ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
  have ht : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
  have heq : (halfA s - halfA t) ^ 2 + (halfB s - halfB t) ^ 2 =
      4 * (s - t) ^ 2 / ((1 + s ^ 2) * (1 + t ^ 2)) := by
    have hs0 : 1 + s ^ 2 ≠ 0 := by linarith
    have ht0 : 1 + t ^ 2 ≠ 0 := by linarith
    unfold halfA halfB
    field_simp [hs0, ht0]
    ring
  have hden : 1 ≤ (1 + s ^ 2) * (1 + t ^ 2) :=
    one_le_mul_of_one_le_of_one_le hs ht
  have hle : (halfA s - halfA t) ^ 2 + (halfB s - halfB t) ^ 2 ≤
      (2 * |s - t|) ^ 2 := by
    rw [heq]
    calc
      _ ≤ 4 * (s - t) ^ 2 := div_le_self (by positivity) hden
      _ = _ := by rw [mul_pow, sq_abs]; norm_num
  have hnonneg : 0 ≤ 2 * |s - t| := by positivity
  constructor
  · apply abs_le_of_sq_le_sq _ hnonneg
    linarith [sq_nonneg (halfB s - halfB t)]
  · apply abs_le_of_sq_le_sq _ hnonneg
    linarith [sq_nonneg (halfA s - halfA t)]

private theorem projection_bound {a b a' b' x y x' y' X Y hc ht : ℝ}
    (hsize : |a'| + |b'| ≤ 3 / 2)
    (hcx : |x' - x| ≤ hc) (hcy : |y' - y| ≤ hc)
    (ha : |a' - a| ≤ 2 * ht) (hb : |b' - b| ≤ 2 * ht) :
    |a' * (X - x') + b' * (Y - y')| ≤
      |a * (X - x) + b * (Y - y)| + (3 / 2) * hc +
        2 * (|X - x| + |Y - y|) * ht := by
  have hc0 : 0 ≤ hc := (abs_nonneg _).trans hcx
  have hcTerm : |a' * (x' - x) + b' * (y' - y)| ≤ (3 / 2) * hc := by
    calc
      _ ≤ |a'| * |x' - x| + |b'| * |y' - y| := by
        simpa only [abs_mul] using abs_add_le (a' * (x' - x)) (b' * (y' - y))
      _ ≤ |a'| * hc + |b'| * hc :=
        add_le_add (mul_le_mul_of_nonneg_left hcx (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hcy (abs_nonneg _))
      _ = (|a'| + |b'|) * hc := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize hc0
  have htTerm : |(a' - a) * (X - x) + (b' - b) * (Y - y)| ≤
      2 * (|X - x| + |Y - y|) * ht := by
    calc
      _ ≤ |a' - a| * |X - x| + |b' - b| * |Y - y| := by
        simpa only [abs_mul] using abs_add_le ((a' - a) * (X - x)) ((b' - b) * (Y - y))
      _ ≤ (2 * ht) * |X - x| + (2 * ht) * |Y - y| :=
        add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      _ = _ := by ring
  have hdecomp : a' * (X - x') + b' * (Y - y') =
      (a * (X - x) + b * (Y - y) + ((a' - a) * (X - x) + (b' - b) * (Y - y))) -
        (a' * (x' - x) + b' * (y' - y)) := by ring
  let base := a * (X - x) + b * (Y - y)
  let angle := (a' - a) * (X - x) + (b' - b) * (Y - y)
  let shift := a' * (x' - x) + b' * (y' - y)
  rw [hdecomp]
  change |base + angle - shift| ≤ |base| + (3 / 2) * hc + 2 * (|X - x| + |Y - y|) * ht
  calc
    _ ≤ |base + angle| + |shift| := abs_sub _ _
    _ ≤ (|base| + |angle|) + |shift| := add_le_add (abs_add_le base angle) le_rfl
    _ ≤ (|base| + 2 * (|X - x| + |Y - y|) * ht) + (3 / 2) * hc :=
      add_le_add (add_le_add le_rfl htTerm) hcTerm
    _ = _ := add_right_comm _ _ _

theorem stays_inside_box {x y x' y' t t' X Y hc ht : ℝ}
    (hcx : |x' - x| ≤ hc) (hcy : |y' - y| ≤ hc) (hct : |t' - t| ≤ ht)
    (hu : |halfA t * (X - x) + halfB t * (Y - y)| + (3 / 2) * hc +
      2 * (|X - x| + |Y - y|) * ht < 1 / 2)
    (hv : |-halfB t * (X - x) + halfA t * (Y - y)| + (3 / 2) * hc +
      2 * (|X - x| + |Y - y|) * ht < 1 / 2) :
    inside x' y' (halfA t') (halfB t') X Y := by
  obtain ⟨ha, hb⟩ := half_angle_move t' t
  have hA := ha.trans (mul_le_mul_of_nonneg_left hct (by norm_num))
  have hB := hb.trans (mul_le_mul_of_nonneg_left hct (by norm_num))
  have hdir := direction_sum t'
  have hdir' : |-halfB t'| + |halfA t'| ≤ 3 / 2 := by simpa [add_comm] using hdir
  have hB' : |-halfB t' - -halfB t| ≤ 2 * ht := by
    rw [show -halfB t' - -halfB t = -(halfB t' - halfB t) by ring, abs_neg]
    exact hB
  exact ⟨(projection_bound hdir hcx hcy hA hB).trans_lt hu,
    (projection_bound hdir' hcx hcy hB' hA).trans_lt hv⟩

/-- Rows 8 and 11 remain overlapping under all six independent closed-box perturbations. -/
theorem overlap_8_11 {x₈ y₈ t₈ x₁₁ y₁₁ t₁₁ : ℝ}
    (hx₈ : |x₈ - 1002651 / 500000| ≤ 12191 / 500000)
    (hy₈ : |y₈ - 2468081 / 1000000| ≤ 12191 / 500000)
    (ht₈ : |t₈ - (-419 / 1366)| ≤ 12191 / 500000)
    (hx₁₁ : |x₁₁ - 1383827 / 500000| ≤ 12191 / 500000)
    (hy₁₁ : |y₁₁ - 790017 / 250000| ≤ 12191 / 500000)
    (ht₁₁ : |t₁₁ - 479 / 1864| ≤ 12191 / 500000) :
    ∃ X Y : ℝ, inside x₈ y₈ (halfA t₈) (halfB t₈) X Y ∧
      inside x₁₁ y₁₁ (halfA t₁₁) (halfB t₁₁) X Y := by
  let X : ℝ := 11520835709679318397 / 4434038835559500000
  let Y : ℝ := 22899264338835794863 / 8868077671119000000
  refine ⟨X, Y, stays_inside_box hx₈ hy₈ ht₈ ?_ ?_, stays_inside_box hx₁₁ hy₁₁ ht₁₁ ?_ ?_⟩ <;>
    norm_num [X, Y, halfA, halfB]

end SquarePacking.OverlapBoxes

#print axioms SquarePacking.OverlapBoxes.overlap_8_11
