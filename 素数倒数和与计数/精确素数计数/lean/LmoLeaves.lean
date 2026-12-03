import LmoRough
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat

namespace MertensLmo

open Finset ArithmeticFunction

def frontier (p y : ℕ) : Finset ℕ := (roughs p y).filter Squarefree

theorem mem_frontier {p y n : ℕ} :
    n ∈ frontier p y ↔ (1 ≤ n ∧ n ≤ y) ∧ Rough p n ∧ Squarefree n := by
  rw [frontier, mem_filter, mem_roughs, and_assoc]

theorem frontier_next_subset (p y : ℕ) : frontier (p + 1) y ⊆ frontier p y := by
  exact Finset.filter_subset_filter _ (roughs_next_subset p y)

def ordinaryChildren (p y : ℕ) : Finset ℕ := (frontier (p + 1) y).filter fun m => p * m ≤ y

def specialChildren (p y : ℕ) : Finset ℕ := (frontier (p + 1) y).filter fun m => y < p * m

theorem frontier_removed {p y : ℕ} (hp : p.Prime) :
    frontier p y \ frontier (p + 1) y = (ordinaryChildren p y).image (p * ·) := by
  ext n
  rw [mem_sdiff, mem_image]
  constructor
  · rintro ⟨hn, hnext⟩
    obtain ⟨⟨hn₁, hny⟩, hr, hsf⟩ := mem_frontier.mp hn
    have hdiv : p ∣ n := by
      by_contra! hd
      exact hnext (mem_frontier.mpr ⟨⟨hn₁, hny⟩, (rough_next hp).mpr ⟨hr, hd⟩, hsf⟩)
    have hm : p * (n / p) = n := Nat.mul_div_cancel' hdiv
    have hpos : 1 ≤ n / p := Nat.pos_of_ne_zero fun hz =>
      (Nat.ne_of_gt hn₁) (by simpa only [hz, mul_zero] using hm.symm)
    have hprod : Squarefree (p * (n / p)) := hm.symm ▸ hsf
    have hcop := Nat.coprime_of_squarefree_mul hprod
    have hmr := (rough_mul hp).mp (hm.symm ▸ hr)
    refine ⟨n / p, mem_filter.mpr ⟨mem_frontier.mpr ⟨⟨hpos, (Nat.div_le_self n p).trans hny⟩,
      (rough_next hp).mpr ⟨hmr, hp.coprime_iff_not_dvd.mp hcop⟩,
      ((Nat.squarefree_mul hcop).mp hprod).2⟩, hm.symm ▸ hny⟩, hm⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hm', hpy⟩ := mem_filter.mp hm
    obtain ⟨⟨hm₁, _⟩, hmr, hsf⟩ := mem_frontier.mp hm'
    obtain ⟨hmr₀, hnd⟩ := (rough_next hp).mp hmr
    have hcop := hp.coprime_iff_not_dvd.mpr hnd
    have hpos : 1 ≤ p * m := Nat.mul_pos hp.pos hm₁
    exact ⟨mem_frontier.mpr ⟨⟨hpos, hpy⟩, (rough_mul hp).mpr hmr₀,
      (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsf⟩⟩,
      fun h => ((rough_next hp).mp (mem_frontier.mp h).2.1).2 (dvd_mul_right p m)⟩

def frontierSum (p x y : ℕ) : ℤ := ∑ m ∈ frontier p y, moebius m * phi p (x / m)

def specialLeafSum (p x y : ℕ) : ℤ :=
  -(∑ m ∈ specialChildren p y, moebius m * phi p (x / (p * m)))

theorem frontier_step {p x y : ℕ} (hp : p.Prime) :
    frontierSum (p + 1) x y = frontierSum p x y + specialLeafSum p x y := by
  let f : ℕ → ℤ := fun m => moebius m * phi p (x / m)
  let g : ℕ → ℤ := fun m => moebius m * phi p (x / (p * m))
  have hf : frontierSum (p + 1) x y = (∑ m ∈ frontier (p + 1) y, f m) -
      (∑ m ∈ frontier (p + 1) y, g m) := by
    rw [frontierSum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp only [f, g, phi_step hp, mul_sub, Nat.div_div_eq_div_mul, Nat.mul_comm m p]
  have hprev := Finset.sum_sdiff (f := f) (frontier_next_subset p y)
  have hinj : Function.Injective (p * · : ℕ → ℕ) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [frontier_removed hp, Finset.sum_image (fun _ _ _ _ h => hinj h)] at hprev
  have hneg : (∑ m ∈ ordinaryChildren p y, f (p * m)) = -(∑ m ∈ ordinaryChildren p y, g m) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hrough := (mem_frontier.mp (mem_filter.mp hm).1).2.1
    have hcop := hp.coprime_iff_not_dvd.mpr ((rough_next hp).mp hrough).2
    simp only [f, g, isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp,
      neg_mul, one_mul]
  rw [hneg] at hprev
  have hpartition : (∑ m ∈ ordinaryChildren p y, g m) + (∑ m ∈ specialChildren p y, g m) =
      ∑ m ∈ frontier (p + 1) y, g m := by
    simpa only [ordinaryChildren, specialChildren, not_le] using
      (Finset.sum_filter_add_sum_filter_not (s := frontier (p + 1) y) (fun m => p * m ≤ y) g)
  rw [hf, specialLeafSum]
  change _ = (∑ m ∈ frontier p y, f m) - ∑ m ∈ specialChildren p y, g m
  omega

theorem frontier_skip {p x y : ℕ} (hp : ¬p.Prime) : frontierSum (p + 1) x y = frontierSum p x y := by
  simp only [frontierSum, frontier, roughs_skip hp, phi_skip hp]

theorem frontier_telescope {s t x y : ℕ} (hst : s ≤ t) :
    frontierSum t x y = frontierSum s x y + ∑ p ∈ (Ico s t).filter Nat.Prime, specialLeafSum p x y := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ p hsp ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico hsp, filter_insert]
    by_cases hp : p.Prime
    · have hn : p ∉ (Ico s p).filter Nat.Prime := by simp
      rw [ite_eq_left hp, sum_insert hn, frontier_step hp, ih]
      omega
    · rw [ite_eq_right hp, frontier_skip hp, ih]

def S1 (x y k : ℕ) : ℤ := frontierSum (k + 1) x y

def S2 (x y k : ℕ) : ℤ := ∑ p ∈ (Ico (k + 1) (y + 1)).filter Nat.Prime, specialLeafSum p x y

theorem S1_all (x y k : ℕ) : S1 x y k = ∑ m ∈ roughs (k + 1) y, moebius m * phi (k + 1) (x / m) := by
  rw [S1, frontierSum, frontier]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro m hm hnot
  have hns := fun hs => hnot (mem_filter.mpr ⟨hm, hs⟩)
  rw [moebius_eq_zero_of_not_squarefree hns, zero_mul]

theorem phi_leaves {x y k : ℕ} (hy : 1 ≤ y) (hk : k ≤ y) :
    phi (y + 1) x = S1 x y k + S2 x y k := by
  have hfront : frontier (y + 1) y = {1} := by
    simp [frontier, roughs_below hy (Nat.lt_succ_self y)]
  have h : frontierSum (y + 1) x y = phi (y + 1) x := by
    simp [frontierSum, hfront, moebius_apply_one]
  rw [← h]
  exact frontier_telescope (Nat.succ_le_succ hk)

end MertensLmo
