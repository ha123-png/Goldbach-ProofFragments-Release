import TeamFiniteFejerWindows

open Finset GoldbachCircleToolkit
open scoped BigOperators

namespace ResultTransfer

/-- Sum of squared window sums, including each window that meets [0,N]. -/
noncomputable def windowSquare (N R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ b ∈ fejerWindowStarts N R, (∑ k ∈ fejerWindowIndices N R b, f k) ^ 2

private theorem square_as_sum (N R : ℕ) (hR : 0 < R) (f : ℕ → ℝ) :
    windowSquare N R f =
      ∑ k ∈ range (N+1), ∑ l ∈ range (N+1),
        max 0 ((R : ℝ) - (|(k : ℤ) - l| : ℝ)) * (f k * f l) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have h := fejerGram_eq_windowAverage (n := N) hR (fun k l => f k * f l)
  have hw : windowSquare N R f = (R : ℝ) * fejerGram N R (fun k l => f k * f l) := by
    rw [h, mul_div_cancel₀ _ hr.ne']
    simp only [windowSquare, pow_two]
    apply sum_congr rfl
    intro b hb
    rw [sum_mul]
    simp_rw [mul_sum]
  rw [hw, fejerGram, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [← mul_assoc, fejerWeight, mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_one]
  rw [mul_div_cancel₀ _ hr.ne']
  push_cast <;> rfl

private theorem triangle_difference (t : ℕ) (d : ℤ) :
    max 0 ((t : ℝ) + 3 - (|d| : ℝ)) - 2 * max 0 ((t : ℝ) + 2 - (|d| : ℝ)) +
      max 0 ((t : ℝ) + 1 - (|d| : ℝ)) =
        if |d| = (t : ℤ) + 2 then 1 else 0 := by
  by_cases h : |d| ≤ (t : ℤ) + 1
  · have hr : (|d| : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast h
    rw [ite_eq_right (by omega), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · by_cases he : |d| = (t : ℤ) + 2
    · have hr : (|d| : ℝ) = (t : ℝ) + 2 := by exact_mod_cast he
      rw [ite_eq_left he, hr, max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith)]
      ring
    · have hd : (t : ℤ) + 3 ≤ |d| := by omega
      have hr : (t : ℝ) + 3 ≤ (|d| : ℝ) := by exact_mod_cast hd
      rw [ite_eq_right he, max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring

/-- The second difference in the window width isolates a single positive lag. -/
theorem window_secondDifference (N t : ℕ) (f : ℕ → ℝ) :
    windowSquare N (t+3) f - 2 * windowSquare N (t+2) f + windowSquare N (t+1) f =
      2 * ∑ k ∈ range (N+1), (if k+(t+2) ≤ N then f k * f (k+(t+2)) else 0) := by
  let dir := fun k l : ℕ => if l = k+(t+2) then f k * f l else 0
  have hpair (k l : ℕ) :
      (if |(k : ℤ) - l| = (t : ℤ)+2 then (1 : ℝ) else 0) * (f k * f l) =
        dir k l + dir l k := by
    dsimp only [dir]
    by_cases hkl : (k : ℤ) ≤ (l : ℤ)
    · rw [abs_of_nonpos (by omega), ite_eq_right (show k ≠ l+(t+2) by omega)]
      by_cases he : l = k+(t+2)
      · rw [ite_eq_left he, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right he, ite_eq_right (by omega)]; ring
    · rw [abs_of_nonneg (by omega), ite_eq_right (show l ≠ k+(t+2) by omega)]
      by_cases he : k = l+(t+2)
      · rw [ite_eq_left he, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right he, ite_eq_right (by omega)]; ring
  have hone (k : ℕ) : ∑ l ∈ range (N+1), dir k l =
      if k+(t+2) ≤ N then f k * f (k+(t+2)) else 0 := by
    simp [dir, sum_ite_eq']
  rw [square_as_sum N (t+3) (by omega), square_as_sum N (t+2) (by omega),
    square_as_sum N (t+1) (by omega)]
  trans ∑ k ∈ range (N+1), ∑ l ∈ range (N+1), (dir k l + dir l k)
  ·
    push_cast
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro l hl
    have ht := triangle_difference t ((k : ℤ) - l)
    push_cast at ht
    rw [← hpair, ← ht]
    ring
  · simp only [sum_add_distrib]
    rw [sum_comm (f := fun k l => dir l k)]
    simp_rw [hone]
    rw [two_mul]

end ResultTransfer
