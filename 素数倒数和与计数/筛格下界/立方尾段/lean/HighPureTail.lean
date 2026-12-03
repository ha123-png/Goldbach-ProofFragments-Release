import HighSquareStage

namespace MertensRoughCensus

open MertensLmo MertensLmoPage MertensPairRank MertensHighBitmap

private theorem extraValue_eq_zero_of_cube {p q : ℕ} (hp : 0 < p) (hq : p < q)
    (hc : anchor < p^3) : extraValue p q = 0 := by
  have hdiv : anchor / (p*q) < p := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hp (hp.trans hq))).mpr
    calc
      anchor < p^3 := hc
      _ = p*(p*p) := by simp [pow_succ, Nat.mul_assoc]
      _ ≤ p*(p*q) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left p hq.le)
  simp [extraValue, hdiv]

private theorem sum_map_ones (xs : List ℕ) : (xs.map (fun _ => (1 : ℕ))).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [ih, Nat.add_comm]

theorem rowOn_eq_larger_length_of_cube (full : List ℕ) {p : ℕ} (hp : 0 < p)
    (hc : anchor < p^3) :
    rowOn full p = (full.filter (fun q => decide (p < q))).length := by
  rw [rowOn, forceNat_eq, rowLoop_score, Nat.zero_add]
  have hm : ((full.filter (fun q => decide (p < q))).map (fun q => 1 + extraValue p q)) =
      (full.filter (fun q => decide (p < q))).map (fun _ => (1 : ℕ)) := by
    apply List.map_congr_left
    intro q hq
    have hlt : p < q := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hq).2
    simp [extraValue_eq_zero_of_cube hp hlt hc]
  rw [hm, sum_map_ones]

def orderedTailPairs : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + orderedTailPairs n

private theorem ordered_filter_pairs (xs : List ℕ) (hs : xs.Pairwise (· < ·)) :
    (xs.map (fun p => (xs.filter (fun q => decide (p < q))).length)).sum = orderedTailPairs xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hf : ps.filter (fun q => decide (p < q)) = ps :=
      List.filter_eq_self.mpr (fun q hq => by simpa only [decide_eq_true_eq] using hhead q hq)
    have hrow : ((p :: ps).filter (fun q => decide (p < q))).length = ps.length := by
      simp [hf]
    have hrows : (ps.map (fun q => ((p :: ps).filter (fun r => decide (q < r))).length)) =
        ps.map (fun q => (ps.filter (fun r => decide (q < r))).length) := by
      apply List.map_congr_left
      intro q hq
      have hn : ¬ q < p := not_lt_of_ge (hhead q hq).le
      simp [hn]
    rw [List.map_cons, List.sum_cons, hrow, hrows, ih htail, List.length_cons, orderedTailPairs]

theorem sum_rowOn_of_pure_sorted_tail (prefix tail : List ℕ)
    (cut : ∀ p ∈ tail, ∀ q ∈ prefix, q ≤ p)
    (large : ∀ p ∈ tail, 0 < p ∧ anchor < p^3)
    (sorted : tail.Pairwise (· < ·)) :
    (tail.map (rowOn (prefix ++ tail))).sum = orderedTailPairs tail.length := by
  have hm : tail.map (rowOn (prefix ++ tail)) =
      tail.map (fun p => (tail.filter (fun q => decide (p < q))).length) := by
    apply List.map_congr_left
    intro p hp
    have hempty : prefix.filter (fun q => decide (p < q)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      simpa only [decide_eq_true_eq] using not_lt_of_ge (cut p hp q hq)
    rw [rowOn_eq_larger_length_of_cube _ (large p hp).1 (large p hp).2,
      List.filter_append, hempty, List.nil_append]
  rw [hm]
  exact ordered_filter_pairs tail sorted

end MertensRoughCensus
