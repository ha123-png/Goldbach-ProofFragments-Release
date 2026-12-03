import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import WindowLagTransfer

namespace ResultTransfer

open scoped BigOperators

noncomputable def dyadicMangoldt (X n : ℕ) : ℝ :=
  if X < n then ArithmeticFunction.vonMangoldt n else 0

noncomputable def dyadicMangoldtMass (X h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X),
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)

theorem dyadicMangoldtMass_eq_range (X h : ℕ) :
    dyadicMangoldtMass X h =
      ∑ n ∈ Finset.range (2 * X + h + 1),
        (if n + h ≤ 2 * X + h then dyadicMangoldt X n * dyadicMangoldt X (n + h) else 0) := by
  let summand (n : ℕ) : ℝ :=
    if n + h ≤ 2 * X + h then dyadicMangoldt X n * dyadicMangoldt X (n + h) else 0
  calc
    dyadicMangoldtMass X h = ∑ n ∈ Finset.Ioc X (2 * X), summand n := by
      unfold dyadicMangoldtMass
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
      have hshift : X < n + h := by omega
      have hfit : n + h ≤ 2 * X + h := by omega
      simp only [summand, ite_eq_left hfit, dyadicMangoldt, ite_eq_left hlo, ite_eq_left hshift]
    _ = ∑ n ∈ Finset.range (2 * X + h + 1), summand n := by
      apply Finset.sum_subset
      · intro n hn
        have hhi := (Finset.mem_Ioc.mp hn).2
        exact Finset.mem_range.mpr (by omega)
      · intro n _ hn
        by_cases hfit : n + h ≤ 2 * X + h
        · have hlo : ¬ X < n := by
            intro hlt
            exact hn (Finset.mem_Ioc.mpr ⟨hlt, by omega⟩)
          simp only [summand, ite_eq_left hfit, dyadicMangoldt, ite_eq_right hlo, zero_mul]
        · simp only [summand, ite_eq_right hfit]

theorem dyadic_window_secondDifference (X t : ℕ) :
    windowSquare (2 * X + (t + 2)) (t + 3) (dyadicMangoldt X) -
        2 * windowSquare (2 * X + (t + 2)) (t + 2) (dyadicMangoldt X) +
        windowSquare (2 * X + (t + 2)) (t + 1) (dyadicMangoldt X) =
      2 * dyadicMangoldtMass X (t + 2) := by
  rw [window_secondDifference, dyadicMangoldtMass_eq_range]

theorem dyadic_gap_two_four_window (X : ℕ) :
    (∑ n ∈ Finset.Ioc X (2 * X),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) +
      (∑ n ∈ Finset.Ioc X (2 * X),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 4)) =
      ((windowSquare (2 * X + 2) 3 (dyadicMangoldt X) -
        2 * windowSquare (2 * X + 2) 2 (dyadicMangoldt X) +
        windowSquare (2 * X + 2) 1 (dyadicMangoldt X)) +
      (windowSquare (2 * X + 4) 5 (dyadicMangoldt X) -
        2 * windowSquare (2 * X + 4) 4 (dyadicMangoldt X) +
        windowSquare (2 * X + 4) 3 (dyadicMangoldt X))) / 2 := by
  change dyadicMangoldtMass X 2 + dyadicMangoldtMass X 4 = _
  have htwo := dyadic_window_secondDifference X 0
  have hfour := dyadic_window_secondDifference X 2
  norm_num at htwo hfour
  linarith

/-- The window expression whose growth is required by the research desk. -/
noncomputable def windowMass (X : ℕ) : ℝ :=
  ((windowSquare (2 * X + 2) 3 (dyadicMangoldt X) -
    2 * windowSquare (2 * X + 2) 2 (dyadicMangoldt X) +
    windowSquare (2 * X + 2) 1 (dyadicMangoldt X)) +
  (windowSquare (2 * X + 4) 5 (dyadicMangoldt X) -
    2 * windowSquare (2 * X + 4) 4 (dyadicMangoldt X) +
    windowSquare (2 * X + 4) 3 (dyadicMangoldt X))) / 2

theorem gap_mass_iff_window_growth :
    (∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧ c * X <
      (∑ n ∈ Finset.Ioc X (2 * X),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) +
      (∑ n ∈ Finset.Ioc X (2 * X),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 4))) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧ c * X < windowMass X) := by
  simp only [windowMass, dyadic_gap_two_four_window]

end ResultTransfer
