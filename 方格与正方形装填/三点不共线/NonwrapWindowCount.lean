import TeamFiniteFejerWindows

open Finset GoldbachCircleToolkit
open scoped BigOperators

namespace NoThreeInLineWindowTransfer

/-- For columns `u ≤ v < n`, the common window starts are the integers
from `v + 1 - n` through `u`. The window width is `n` and the support ends at `n - 1`. -/
private theorem card_windows_containing_endpoints {n u v : ℕ} (huv : u ≤ v) (hv : v < n) :
    ((fejerWindowStarts (n - 1) n).filter (fun b =>
      u ∈ fejerWindowIndices (n - 1) n b ∧ v ∈ fejerWindowIndices (n - 1) n b)).card =
        n - (v - u) := by
  have hu' : u < n - 1 + 1 := by omega
  have hv' : v < n - 1 + 1 := by omega
  have hstarts :
      (fejerWindowStarts (n - 1) n).filter (fun b =>
        u ∈ fejerWindowIndices (n - 1) n b ∧ v ∈ fejerWindowIndices (n - 1) n b) =
        Icc ((v : ℤ) + 1 - (n : ℤ)) (u : ℤ) := by
    ext b
    simp only [fejerWindowStarts, fejerWindowIndices, mem_filter, mem_Icc, mem_range,
      hu', hv', true_and]
    omega
  rw [hstarts, Int.card_Icc]
  omega

/-- Double-count the members of a finite family and the windows containing both
of their ordered endpoint columns. The equality uses unnormalized weights. -/
theorem endpoint_weight_eq_window_count {α : Type*} (n : ℕ) (T : Finset α)
    (left right : α → ℕ) (horder : ∀ t ∈ T, left t ≤ right t)
    (hbound : ∀ t ∈ T, right t < n) :
    (∑ t ∈ T, (n - (right t - left t))) =
      ∑ b ∈ fejerWindowStarts (n - 1) n,
        (T.filter (fun t => left t ∈ fejerWindowIndices (n - 1) n b ∧
          right t ∈ fejerWindowIndices (n - 1) n b)).card := by
  calc
    _ = ∑ t ∈ T, ((fejerWindowStarts (n - 1) n).filter (fun b =>
        left t ∈ fejerWindowIndices (n - 1) n b ∧
          right t ∈ fejerWindowIndices (n - 1) n b)).card := by
      refine sum_congr rfl (fun t ht => ?_)
      exact (card_windows_containing_endpoints (horder t ht) (hbound t ht)).symm
    _ = _ := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm

abbrev GridPoint := ℕ × ℕ
abbrev GridTriple := (GridPoint × GridPoint) × GridPoint

/-- The signed determinant of the two differences from the first grid point. -/
def gridDet (a b c : GridPoint) : ℤ :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) -
    ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))

/-- The research desk's strict lexicographic filter on `((S ×ˢ S) ×ˢ S)`.
In particular the first and last columns can coincide. -/
def lexTriples (S : Finset GridPoint) : Finset GridTriple :=
  ((S ×ˢ S) ×ˢ S).filter (fun t =>
    (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
      (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2))

/-- The first summand of the horizontal-shift conflict weight is exactly a
count of collinear triples over linear windows. The subfamily can also omit
vertical triples, as in the three-points-per-column reduction. -/
theorem nonwrap_collinear_weight_eq_window_count (n : ℕ) (S : Finset GridPoint)
    (T : Finset GridTriple) (hT : T ⊆ lexTriples S)
    (hgrid : ∀ p ∈ S, p.1 < n ∧ p.2 < n) :
    (∑ t ∈ T, if gridDet t.1.1 t.1.2 t.2 = 0 then n - (t.2.1 - t.1.1.1) else 0) =
      ∑ b ∈ fejerWindowStarts (n - 1) n,
        (T.filter (fun t => gridDet t.1.1 t.1.2 t.2 = 0 ∧
          t.1.1.1 ∈ fejerWindowIndices (n - 1) n b ∧
          t.2.1 ∈ fejerWindowIndices (n - 1) n b)).card := by
  let C := T.filter (fun t => gridDet t.1.1 t.1.2 t.2 = 0)
  have bounds (t : GridTriple) (ht : t ∈ C) : t.1.1.1 ≤ t.2.1 ∧ t.2.1 < n := by
    have ht' := hT (Finset.mem_filter.mp ht).1
    rw [lexTriples, Finset.mem_filter] at ht'
    obtain ⟨hprod, hab, hbc⟩ := ht'
    have hu : t.1.1.1 ≤ t.1.2.1 := hab.elim Nat.le_of_lt (fun h => le_of_eq h.1)
    have hv : t.1.2.1 ≤ t.2.1 := hbc.elim Nat.le_of_lt (fun h => le_of_eq h.1)
    exact ⟨hu.trans hv, (hgrid t.2 (Finset.mem_product.mp hprod).2).1⟩
  calc
    _ = ∑ t ∈ C, (n - (t.2.1 - t.1.1.1)) := by
      simp only [C, Finset.sum_filter]
    _ = ∑ b ∈ fejerWindowStarts (n - 1) n,
        (C.filter (fun t => t.1.1.1 ∈ fejerWindowIndices (n - 1) n b ∧
          t.2.1 ∈ fejerWindowIndices (n - 1) n b)).card :=
      endpoint_weight_eq_window_count n C (fun t => t.1.1.1) (fun t => t.2.1)
        (fun t ht => (bounds t ht).1) (fun t ht => (bounds t ht).2)
    _ = _ := by
      refine sum_congr rfl (fun b _ => ?_)
      congr 1
      ext t
      simp only [C, Finset.mem_filter]
      tauto

end NoThreeInLineWindowTransfer

#print axioms NoThreeInLineWindowTransfer.nonwrap_collinear_weight_eq_window_count
