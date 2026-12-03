import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import WindowLagTransfer

open Finset GoldbachCircleToolkit
open scoped BigOperators

namespace ResultTransfer

noncomputable def backwardWindowSum (f : ℕ → ℝ) (R t : ℕ) : ℝ :=
  ∑ j ∈ range R, if j ≤ t then f (t - j) else 0

noncomputable def backwardWindowEnergy (N R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range (N + R + 1), (backwardWindowSum f R t) ^ 2

/-- Reindex one backward window by its actual coefficient indices. -/
theorem backwardWindowSum_eq_fejerWindowSum (N R t : ℕ) (f : ℕ → ℝ)
    (hzero : ∀ k, N < k → f k = 0) :
    backwardWindowSum f R t =
      ∑ k ∈ fejerWindowIndices N R ((t : ℤ) + 1 - (R : ℤ)), f k := by
  calc
    backwardWindowSum f R t = ∑ j ∈ (range R).filter (fun j => j ≤ t), f (t - j) := by
      rw [backwardWindowSum, sum_filter]
    _ = ∑ j ∈ (range R).filter (fun j => j ≤ t ∧ t - j ≤ N), f (t - j) := by
      symm
      apply sum_subset
      · intro j hj
        obtain ⟨hjR, hjt, _⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hjR, hjt⟩
      · intro j hj hnot
        obtain ⟨hjR, hjt⟩ := mem_filter.mp hj
        apply hzero
        by_contra! hcap
        exact hnot (mem_filter.mpr ⟨hjR, hjt, hcap⟩)
    _ = _ := by
      unfold fejerWindowIndices
      apply sum_bij (fun j _ => t - j)
      · intro j hj
        obtain ⟨hjR, hjt, hcap⟩ := mem_filter.mp hj
        have hjlt := mem_range.mp hjR
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by constructor <;> omega⟩
      · intro j hj l hl heq
        have hjt := (mem_filter.mp hj).2.1
        have hlt := (mem_filter.mp hl).2.1
        omega
      · intro k hk
        obtain ⟨hkN, hleft, hright⟩ := mem_filter.mp hk
        have hklt := mem_range.mp hkN
        refine ⟨t - k, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
        constructor <;> omega
      · intro j _
        rfl

/-- The frozen backward-window convention includes one extra zero window at the
right endpoint. The remaining end indices give exactly the integer Fejer starts. -/
theorem backwardWindowEnergy_eq_windowSquare (N R : ℕ) (f : ℕ → ℝ)
    (hzero : ∀ k, N < k → f k = 0) :
    backwardWindowEnergy N R f = windowSquare N R f := by
  have hlast : backwardWindowSum f R (N + R) = 0 := by
    unfold backwardWindowSum
    apply sum_eq_zero
    intro j hj
    have hjlt := mem_range.mp hj
    have hfit : j ≤ N + R := by omega
    rw [if_pos hfit, hzero (N + R - j) (by omega)]
  calc
    backwardWindowEnergy N R f =
        ∑ t ∈ range (N + R), (backwardWindowSum f R t) ^ 2 := by
      rw [backwardWindowEnergy, sum_range_succ, hlast]
      simp
    _ = windowSquare N R f := by
      unfold windowSquare fejerWindowStarts
      apply sum_bij (fun (t : ℕ) _ => (t : ℤ) + 1 - (R : ℤ))
      · intro t ht
        have htlt := mem_range.mp ht
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t _ u _ heq
        omega
      · intro b hb
        obtain ⟨hbmin, hbmax⟩ := mem_Icc.mp hb
        have hnonneg : 0 ≤ b + (R : ℤ) - 1 := by omega
        have hcast : ((b + (R : ℤ) - 1).toNat : ℤ) = b + (R : ℤ) - 1 :=
          Int.toNat_of_nonneg hnonneg
        exact ⟨(b + (R : ℤ) - 1).toNat, mem_range.mpr (by omega), by omega⟩
      · intro t _
        rw [backwardWindowSum_eq_fejerWindowSum N R t f hzero]

/-- Change only the coordinates and remove the redundant support guard in the
existing Fejer-width second difference. Any real sequence supported on [0,N] works. -/
theorem backwardWindowSecondDifference (N t : ℕ) (f : ℕ → ℝ)
    (hzero : ∀ k, N < k → f k = 0) :
    backwardWindowEnergy N (t + 3) f - 2 * backwardWindowEnergy N (t + 2) f +
        backwardWindowEnergy N (t + 1) f =
      2 * ∑ n ∈ range (N + 1), f n * f (n + (t + 2)) := by
  rw [backwardWindowEnergy_eq_windowSquare N (t + 3) f hzero,
    backwardWindowEnergy_eq_windowSquare N (t + 2) f hzero,
    backwardWindowEnergy_eq_windowSquare N (t + 1) f hzero, window_secondDifference]
  congr 1
  apply sum_congr rfl
  intro n _
  by_cases hn : n + (t + 2) ≤ N
  · rw [if_pos hn]
  · rw [if_neg hn, hzero (n + (t + 2)) (by omega), mul_zero]

/-- The exact statement of L-twin-primes-second-difference in the published task
JSON. This proof uses WindowLagTransfer and the toolkit's finite windows. -/
theorem secondDifferenceFrozen :
    let v := fun (X n : ℕ) => if n ≤ X then ArithmeticFunction.vonMangoldt n else 0;
    let F := fun (X H : ℕ) => (Finset.range (X+H+1)).sum (fun t => ((Finset.range H).sum (fun j => if j ≤ t then v X (t-j) else 0))^2);
    let C := fun (X h : ℕ) => (Finset.range (X+1)).sum (fun n => v X n * v X (n+h));
    ∀ X : ℕ, F X 3-2*F X 2+F X 1 = 2*C X 2 := by
  intro v F C X
  have hv : ∀ k, X < k → v X k = 0 := by
    intro k hk
    exact if_neg (Nat.not_le_of_lt hk)
  simpa only [F, C, backwardWindowEnergy, backwardWindowSum, Nat.zero_add] using
    backwardWindowSecondDifference X 0 (v X) hv

end ResultTransfer

#print axioms ResultTransfer.backwardWindowSecondDifference
#print axioms ResultTransfer.secondDifferenceFrozen
