import LmoLeaves
import LmoPairs

namespace MertensLmo

open Finset ArithmeticFunction

theorem specialChildren_interval {p y : ℕ} (hp : 0 < p) :
    specialChildren p y = (Icc (y / p + 1) y).filter fun m => Rough (p + 1) m ∧ Squarefree m := by
  ext m
  simp only [specialChildren, mem_filter, mem_frontier, mem_Icc]
  have he : y < p * m ↔ y / p < m := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm m p]
  rw [he]
  constructor
  · rintro ⟨⟨⟨hm₁, hmy⟩, hrough, hsf⟩, hy⟩
    exact ⟨⟨hy, hmy⟩, hrough, hsf⟩
  · rintro ⟨⟨hym, hmy⟩, hrough, hsf⟩
    have hm₁ : 1 ≤ m := (Nat.succ_le_succ (Nat.zero_le (y / p))).trans hym
    exact ⟨⟨⟨hm₁, hmy⟩, hrough, hsf⟩, hym⟩

theorem primeBand_eq_Ico (k y : ℕ) :
    (Ico (k + 1) (y + 1)).filter Nat.Prime = primeBand (k + 1) y := by
  ext p
  simp only [mem_filter, mem_Ico, mem_primeBand]
  constructor
  · rintro ⟨⟨hk, hy⟩, hp⟩
    exact ⟨Nat.le_of_lt_succ hy, hp, hk⟩
  · rintro ⟨hy, hp, hk⟩
    exact ⟨⟨hk, Nat.lt_succ_of_le hy⟩, hp⟩

theorem S2_sum (x y k : ℕ) : S2 x y k =
    ∑ p ∈ primeBand (k + 1) y,
      -(∑ m ∈ (Icc (y / p + 1) y).filter (Rough (p + 1)),
        moebius m * phi p (x / (p * m))) := by
  rw [S2, primeBand_eq_Ico]
  apply Finset.sum_congr rfl
  intro p hpm
  have hprime := (mem_primeBand.mp hpm).2.1
  rw [specialLeafSum, specialChildren_interval hprime.pos]
  congr 1
  apply Finset.sum_subset
  · intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.1⟩
  · intro m hm hn
    have hsf : ¬Squarefree m := fun hs => hn (mem_filter.mpr
      ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, hs⟩)
    rw [moebius_eq_zero_of_not_squarefree hsf, zero_mul]

/-- Lagarias-Miller-Odlyzko decomposition with a wheel cutoff by prime value. -/
theorem lmo_identity {x y k : ℕ} (hy : 1 ≤ y) (hyx : y ≤ x) (hcube : x < (y + 1) ^ 3)
    (hk : k ≤ y) : (Nat.primeCounting x : ℤ) = Nat.primeCounting y + S1 x y k + S2 x y k - 1 - P2 (y + 1) x := by
  have hpi := primeCounting_cube (p := y + 1) (x := x) (by omega) (by omega) hcube
  rw [phi_leaves hy hk, Nat.add_sub_cancel] at hpi
  omega

theorem lmo_lower_of_components {x y k : ℕ} {required piYlo s1lo s2lo p2hi : ℤ}
    (hy : 1 ≤ y) (hyx : y ≤ x) (hcube : x < (y + 1) ^ 3) (hk : k ≤ y)
    (hpiY : piYlo ≤ Nat.primeCounting y) (hs1 : s1lo ≤ S1 x y k) (hs2 : s2lo ≤ S2 x y k)
    (hp2 : P2 (y + 1) x ≤ p2hi) (htotal : required ≤ piYlo + s1lo + s2lo - 1 - p2hi) :
    required ≤ (Nat.primeCounting x : ℤ) := by
  rw [lmo_identity hy hyx hcube hk]
  omega

theorem real_count_of_components {k : ℕ} {piYlo s1lo s2lo p2hi : ℤ} (hk : k ≤ 8951)
    (hpiY : piYlo ≤ Nat.primeCounting 8951) (hs1 : s1lo ≤ S1 717162635263 8951 k)
    (hs2 : s2lo ≤ S2 717162635263 8951 k) (hp2 : P2 8952 717162635263 ≤ p2hi)
    (htotal : 27313037000 ≤ piYlo + s1lo + s2lo - 1 - p2hi) :
    27313037000 ≤ Nat.primeCounting 717162635263 := by
  have h : (27313037000 : ℤ) ≤ Nat.primeCounting 717162635263 :=
    lmo_lower_of_components (by decide) (by decide) (by decide) hk hpiY hs1 hs2 hp2 htotal
  exact_mod_cast h

end MertensLmo

#print axioms MertensLmo.lmo_identity
