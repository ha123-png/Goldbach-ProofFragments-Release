import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
The cost definitions below come from
`../ThreeRowCounterexample.lean` and match
`Conjectures.Cuts.Cutb133016e37024c43ec3bc669`'s second hypothesis.
That file uses private definitions, so this module reproduces them and
also replays its exact computation at side length four.
-/

open Finset

namespace ThreeRowTemplates

/-- The first three rows of the grid of side length `n`. -/
def rows (n : ℕ) : Finset (ℕ × ℕ) := range n ×ˢ range 3

theorem rows_in_grid {n : ℕ} (hn : 3 ≤ n) :
    ∀ p ∈ rows n, p.1 < n ∧ p.2 < n := by
  intro p hp
  obtain ⟨hcol, hrow⟩ := Finset.mem_product.mp hp
  exact ⟨Finset.mem_range.mp hcol, (Finset.mem_range.mp hrow).trans_le hn⟩

theorem three_in_column {n j : ℕ} (hj : j < n) :
    ((rows n).filter (fun p => p.1 = j)).card = 3 := by
  rw [rows, Finset.filter_product_left (fun col : ℕ => col = j), Finset.filter_eq']
  simp [hj]

private def tripleWeight (n : ℕ) (a b c : ℕ × ℕ) : ℕ :=
  let d : ℤ := ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) -
    ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
  ((if d = 0 then n - (c.1 - a.1) else 0) +
    (if d = -(n : ℤ) * ((b.2 : ℤ) - a.2) then c.1 - b.1 else 0)) +
    (if d = (n : ℤ) * ((c.2 : ℤ) - b.2) then b.1 - a.1 else 0)

private def before (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private instance (a b : ℕ × ℕ) : Decidable (before a b) := by
  unfold before
  infer_instance

private abbrev PointTriple := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private def countedTriples (U : Finset (ℕ × ℕ)) : Finset PointTriple :=
  let T := ((U ×ˢ U) ×ˢ U).filter (fun t => before t.1.1 t.1.2 ∧ before t.1.2 t.2)
  T.filter (fun t => ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1))

/-- The sum of the three horizontal-shift weights in the public split. -/
def cost (n : ℕ) (U : Finset (ℕ × ℕ)) : ℕ :=
  ∑ t ∈ countedTriples U, tripleWeight n t.1.1 t.1.2 t.2

private def adjacentEmbedding : (ℕ × ℕ) ↪ PointTriple where
  toFun p := (((p.1, p.2), (p.1 + 1, p.2)), (p.1 + 2, p.2))
  inj' _ _ h := congrArg (fun t : PointTriple => t.1.1) h

private theorem adjacent_weight (n i r : ℕ) (hn : 2 ≤ n) :
    tripleWeight n (i, r) (i + 1, r) (i + 2, r) = n := by
  simp only [tripleWeight, sub_self, mul_zero, zero_mul, ite_true]
  omega

/-- The `3(n-2)` distinct adjacent horizontal triples contribute `n` each. -/
theorem adjacent_triples_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    3 * n * (n - 2) ≤ cost n (rows n) := by
  let adjacent := (range (n - 2) ×ˢ range 3).map adjacentEmbedding
  have hsubset : adjacent ⊆ countedTriples (rows n) := by
    intro t ht
    rcases Finset.mem_map.mp ht with ⟨p, hp, rfl⟩
    obtain ⟨hcol, hrow⟩ := Finset.mem_product.mp hp
    have hi := Finset.mem_range.mp hcol
    have hi₀ : p.1 < n := by omega
    have hi₁ : p.1 + 1 < n := by omega
    have hi₂ : p.1 + 2 < n := by omega
    have hstep₁ : p.1 < p.1 + 1 := by omega
    have hstep₂ : p.1 + 1 < p.1 + 2 := by omega
    have inRows {j : ℕ} (hj : j < n) : (j, p.2) ∈ rows n :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, hrow⟩
    unfold countedTriples
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ⟨Or.inl hstep₁, Or.inl hstep₂⟩⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨inRows hi₀, inRows hi₁⟩, inRows hi₂⟩
    · exact fun h => (ne_of_lt hstep₁) h.1
  have hweight : ∀ t ∈ adjacent, tripleWeight n t.1.1 t.1.2 t.2 = n := by
    intro t ht
    rcases Finset.mem_map.mp ht with ⟨p, _, rfl⟩
    exact adjacent_weight n p.1 p.2 hn
  unfold cost
  calc
    3 * n * (n - 2) = ∑ t ∈ adjacent, tripleWeight n t.1.1 t.1.2 t.2 := by
      rw [Finset.sum_const_nat hweight]
      simp only [adjacent, Finset.card_map, Finset.card_product, Finset.card_range]
      ac_rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)

theorem four_grid_weight : cost 4 (rows 4) = 64 := by decide +kernel

/-- Starting at side length four, the three rows violate the bound even at zero margin. -/
theorem rows_weight_gt {n : ℕ} (hn : 4 ≤ n) :
    (27 / 16 : ℝ) * (n : ℝ) * n < (cost n (rows n) : ℝ) := by
  by_cases hfour : n = 4
  · subst n
    norm_num [four_grid_weight]
  have htwo : 2 ≤ n := by omega
  have hfive : 5 ≤ n := by omega
  have hreal : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfive
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlinear : (27 / 16 : ℝ) * n < 3 * ((n : ℝ) - 2) := by linarith
  have hsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    norm_num [Nat.cast_sub htwo]
  have hlower : ((3 * n * (n - 2) : ℕ) : ℝ) ≤ (cost n (rows n) : ℝ) := by
    exact_mod_cast adjacent_triples_lower_bound htwo
  calc
    (27 / 16 : ℝ) * (n : ℝ) * n < (3 * ((n : ℝ) - 2)) * n :=
      mul_lt_mul_of_pos_right hlinear hpos
    _ = 3 * (n : ℝ) * ((n : ℝ) - 2) := by ac_rfl
    _ ≤ _ := by simpa only [Nat.cast_mul, Nat.cast_ofNat, hsub] using hlower

theorem rows_violate_bound {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (27 / 16 - ε) * (n : ℝ) * n < (cost n (rows n) : ℝ) := by
  have hn₀ : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self _ hε) hn₀) hn₀)
    (rows_weight_gt hn)

/-- Even imposing an arbitrary lower cutoff on the side length leaves legal counterexamples. -/
theorem arbitrarily_large_violations (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ n > N, ∃ U : Finset (ℕ × ℕ),
      (∀ p ∈ U, p.1 < n ∧ p.2 < n) ∧
      (∀ j < n, (U.filter (fun p => p.1 = j)).card = 3) ∧
      (27 / 16 - ε) * (n : ℝ) * n < (cost n U : ℝ) := by
  let n := max (N + 1) 4
  have hfour : 4 ≤ n := le_max_right _ _
  have hlarge : N < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  exact ⟨n, hlarge, rows n, rows_in_grid (by omega), fun _ hj => three_in_column hj,
    rows_violate_bound hfour hε⟩

end ThreeRowTemplates

#print axioms ThreeRowTemplates.adjacent_triples_lower_bound
#print axioms ThreeRowTemplates.four_grid_weight
#print axioms ThreeRowTemplates.arbitrarily_large_violations
