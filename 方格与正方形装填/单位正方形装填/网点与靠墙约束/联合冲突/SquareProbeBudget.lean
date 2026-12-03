import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SquareProbeBudget

noncomputable def probeCharge {P : Type*} (probes : Finset P) (weight : P → ℕ)
    (inside : P → Prop) : ℕ := by
  classical
  exact ∑ p ∈ probes, if inside p then weight p else 0

/-- A probe may be charged by at most one tile. -/
theorem card_mul_le_total_weight {I P : Type*} (tiles : Finset I) (probes : Finset P)
    (weight : P → ℕ) (inside : I → P → Prop) (D : ℕ)
    (hdisjoint : ∀ i ∈ tiles, ∀ j ∈ tiles, i ≠ j →
      ∀ p ∈ probes, inside i p → ¬ inside j p)
    (hcharge : ∀ i ∈ tiles, D ≤ probeCharge probes weight (inside i)) :
    tiles.card * D ≤ ∑ p ∈ probes, weight p := by
  classical
  have hsingle (p : P) (hp : p ∈ probes) :
      (∑ i ∈ tiles, if inside i p then weight p else 0) ≤ weight p := by
    by_cases hex : ∃ i ∈ tiles, inside i p
    · obtain ⟨i, hi, hpi⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [hpi]
      · intro j hj hji
        have hpj := hdisjoint i hi j hj hji.symm p hp hpi
        simp [hpj]
      · exact fun h => (h hi).elim
    · have hnone (i : I) (hi : i ∈ tiles) : ¬ inside i p :=
        fun h => hex ⟨i, hi, h⟩
      have hzero : (∑ i ∈ tiles, if inside i p then weight p else 0) =
          ∑ _i ∈ tiles, (0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [hnone i hi]
      simp [hzero]
  calc
    tiles.card * D = ∑ _i ∈ tiles, D := by simp
    _ ≤ ∑ i ∈ tiles, probeCharge probes weight (inside i) := Finset.sum_le_sum hcharge
    _ = ∑ p ∈ probes, ∑ i ∈ tiles, if inside i p then weight p else 0 := by
      unfold probeCharge
      exact Finset.sum_comm
    _ ≤ ∑ p ∈ probes, weight p := Finset.sum_le_sum hsingle

/-- Strict interior of a unit square when `(a,b)` is its unit direction. -/
def Inside (X Y a b u v : ℝ) : Prop :=
  |a * (u - X) + b * (v - Y)| < 1 / 2 ∧
  |-b * (u - X) + a * (v - Y)| < 1 / 2

private theorem twoTermAbs (a b u v : ℝ) :
    |a * u + b * v| ≤ |a| * |u| + |b| * |v| := by
  simpa only [abs_mul] using abs_add_le (a * u) (b * v)

private theorem projection_abs_le {X Y a b X₀ Y₀ a₀ b₀ u v δ η : ℝ}
    (hX : |X - X₀| ≤ δ) (hY : |Y - Y₀| ≤ δ)
    (ha : |a - a₀| ≤ η) (hb : |b - b₀| ≤ η) :
    |a * (u - X) + b * (v - Y)| ≤
      |a₀ * (u - X₀) + b₀ * (v - Y₀)| +
        η * (|u - X₀| + |v - Y₀|) + δ * (|a₀| + |b₀| + 2 * η) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hX
  have absTwist {t t₀ : ℝ} (h : |t - t₀| ≤ η) : |t| ≤ |t₀| + η := by
    calc
      |t| = |t₀ + (t - t₀)| := by rw [show t₀ + (t - t₀) = t by ring]
      _ ≤ |t₀| + |t - t₀| := abs_add_le _ _
      _ ≤ |t₀| + η := add_le_add (le_refl _) h
  have turnBound : |(a - a₀) * (u - X₀) + (b - b₀) * (v - Y₀)| ≤
      η * (|u - X₀| + |v - Y₀|) := by
    calc
      _ ≤ |a - a₀| * |u - X₀| + |b - b₀| * |v - Y₀| := twoTermAbs _ _ _ _
      _ ≤ η * |u - X₀| + η * |v - Y₀| :=
        add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      _ = _ := by rw [mul_add]
  have shiftBound : |a * (X - X₀) + b * (Y - Y₀)| ≤ δ * (|a₀| + |b₀| + 2 * η) := by
    calc
      _ ≤ |a| * |X - X₀| + |b| * |Y - Y₀| := twoTermAbs _ _ _ _
      _ ≤ (|a₀| + η) * δ + (|b₀| + η) * δ :=
        add_le_add
          ((mul_le_mul_of_nonneg_left hX (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (absTwist ha) hδ))
          ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (absTwist hb) hδ))
      _ = _ := by ring
  have hdecompose : a * (u - X) + b * (v - Y) =
      (a₀ * (u - X₀) + b₀ * (v - Y₀) +
        ((a - a₀) * (u - X₀) + (b - b₀) * (v - Y₀))) -
          (a * (X - X₀) + b * (Y - Y₀)) := by ring
  rw [hdecompose]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (le_refl _) turnBound)) shiftBound

/-- A margin on both nominal projections certifies containment throughout a pose box. -/
theorem inside_of_perturbation {X Y a b X₀ Y₀ a₀ b₀ u v δ η : ℝ}
    (hX : |X - X₀| ≤ δ) (hY : |Y - Y₀| ≤ δ)
    (ha : |a - a₀| ≤ η) (hb : |b - b₀| ≤ η)
    (hfirst : |a₀ * (u - X₀) + b₀ * (v - Y₀)| +
      η * (|u - X₀| + |v - Y₀|) + δ * (|a₀| + |b₀| + 2 * η) < 1 / 2)
    (hsecond : |-b₀ * (u - X₀) + a₀ * (v - Y₀)| +
      η * (|u - X₀| + |v - Y₀|) + δ * (|a₀| + |b₀| + 2 * η) < 1 / 2) :
    Inside X Y a b u v := by
  have hneg : |-b - -b₀| ≤ η := by
    rw [show -b - -b₀ = -(b - b₀) by ring, abs_neg]
    exact hb
  have horth := projection_abs_le (u := u) (v := v) hX hY hneg ha
  rw [abs_neg, add_comm |b₀| |a₀|] at horth
  exact ⟨(projection_abs_le hX hY ha hb).trans_lt hfirst, horth.trans_lt hsecond⟩

end SquareProbeBudget

#print axioms SquareProbeBudget.card_mul_le_total_weight
#print axioms SquareProbeBudget.inside_of_perturbation
