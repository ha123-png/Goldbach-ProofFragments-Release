import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Goldbach.PrivateResearch

/-- If the distance between distinct centers is at least each of their radii,
then a point away from the centers is covered by at most two closed arcs. -/
theorem separated_closed_arcs_card_le_two {ι : Type*} (s : Finset ι)
    (center radius : ι → ℝ) (t : ℝ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → radius i ≤ |center j - center i|)
    (havoid : ∀ i ∈ s, t ≠ center i) :
    (s.filter fun i => |t - center i| ≤ radius i).card ≤ 2 := by
  classical
  let covered := s.filter fun i => |t - center i| ≤ radius i
  change covered.card ≤ 2
  have hbetween {i j : ι} (hi : i ∈ covered) (hj : j ∈ covered) (hne : i ≠ j)
      (hij : center i ≤ center j) : center i ≤ t ∧ t ≤ center j := by
    obtain ⟨his, hcoveri⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs, hcoverj⟩ := Finset.mem_filter.mp hj
    have hgap := abs_of_nonneg (sub_nonneg.mpr hij)
    have hiSep := hsep i his j hjs hne
    have hjSep := hsep j hjs i his hne.symm
    rw [hgap] at hiSep
    rw [abs_sub_comm, hgap] at hjSep
    exact ⟨by linarith only [hjSep, (abs_le.mp hcoverj).1],
      by linarith only [hiSep, (abs_le.mp hcoveri).2]⟩
  have hleft : (covered.filter fun i => center i < t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hic, hil⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjc, hjl⟩ := Finset.mem_filter.mp hj
    by_contra hne
    rcases le_total (center i) (center j) with hij | hji
    · exact (not_lt_of_ge (hbetween hic hjc hne hij).2) hjl
    · exact (not_lt_of_ge (hbetween hjc hic (Ne.symm hne) hji).2) hil
  have hright : (covered.filter fun i => ¬ center i < t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hic, hir⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjc, hjr⟩ := Finset.mem_filter.mp hj
    have hi' := lt_of_le_of_ne (le_of_not_gt hir) (havoid i (Finset.mem_filter.mp hic).1)
    have hj' := lt_of_le_of_ne (le_of_not_gt hjr) (havoid j (Finset.mem_filter.mp hjc).1)
    by_contra hne
    rcases le_total (center i) (center j) with hij | hji
    · exact (not_lt_of_ge (hbetween hic hjc hne hij).1) hi'
    · exact (not_lt_of_ge (hbetween hjc hic (Ne.symm hne) hji).1) hj'
  rw [← Finset.card_filter_add_card_filter_not (s := covered) (fun i => center i < t)]
  exact Nat.add_le_add hleft hright

/-- The precise Farey spacing of two distinct reduced fractions.
The determinant argument follows `LongLag09.bd_frac_sep` in
`Conjectures.Cuts.Task09ea2a1469e2d6e1faf982d8`. -/
theorem reduced_fraction_separation {a b q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (ha : a.Coprime q) (hb : b.Coprime d) (hne : (q, a) ≠ (d, b)) :
    1 / ((q : ℝ) * d) ≤ |(a : ℝ) / q - (b : ℝ) / d| := by
  have hcross : a * d ≠ b * q := by
    intro h
    have hqd : q ∣ d := ha.symm.dvd_of_dvd_mul_left ⟨b, by rw [h, mul_comm]⟩
    have hdq : d ∣ q := hb.symm.dvd_of_dvd_mul_left ⟨a, by rw [← h, mul_comm]⟩
    have hqeq : q = d := Nat.dvd_antisymm hqd hdq
    rw [← hqeq] at h
    have haeq : a = b := Nat.eq_of_mul_eq_mul_right hq h
    exact hne (Prod.ext hqeq haeq)
  have hdet : (a : ℤ) * d - (b : ℤ) * q ≠ 0 := by
    intro h
    apply hcross
    exact_mod_cast sub_eq_zero.mp h
  have habs : (1 : ℝ) ≤ |(a : ℝ) * d - (b : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hdet
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_sub_div _ _ hqR.ne' hdR.ne', mul_comm (q : ℝ) (b : ℝ), abs_div,
    abs_of_pos (mul_pos hqR hdR)]
  exact div_le_div_of_nonneg_right habs (mul_pos hqR hdR).le

/-- The standard Dirichlet arcs of radius `1 / (q * X)`, with denominator
at most `X`, cover each noncenter point at most twice. -/
theorem dirichlet_arc_multiplicity (s : Finset (ℕ × ℕ)) {X t : ℝ}
    (hden : ∀ p ∈ s, 0 < p.1 ∧ (p.1 : ℝ) ≤ X ∧ p.2.Coprime p.1)
    (havoid : ∀ p ∈ s, t ≠ (p.2 : ℝ) / p.1) :
    (s.filter fun p => |t - (p.2 : ℝ) / p.1| ≤ 1 / ((p.1 : ℝ) * X)).card ≤ 2 := by
  apply separated_closed_arcs_card_le_two s (fun p => (p.2 : ℝ) / p.1)
    (fun p => 1 / ((p.1 : ℝ) * X)) t _ havoid
  intro i hi j hj hne
  obtain ⟨hiq, _, hic⟩ := hden i hi
  obtain ⟨hjq, hjX, hjc⟩ := hden j hj
  have hiR : (0 : ℝ) < i.1 := Nat.cast_pos.mpr hiq
  have hjR : (0 : ℝ) < j.1 := Nat.cast_pos.mpr hjq
  have hsep := reduced_fraction_separation hjq hiq hjc hic hne.symm
  refine le_trans ?_ hsep
  apply one_div_le_one_div_of_le (mul_pos hjR hiR)
  rw [mul_comm (j.1 : ℝ) (i.1 : ℝ)]
  exact mul_le_mul_of_nonneg_left hjX hiR.le

end Goldbach.PrivateResearch
