import SparseBlockCorrelations
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

/-- Inclusion–exclusion for two selections of ordered pairs. -/
theorem sum_correlations_eq_two_near_sub_overlap_add_both_far {ι M : Type*} [AddCommGroup M]
    (S : Finset ι) (A B : ι → ι → Prop) [DecidableRel A] [DecidableRel B] (C : ι → ι → M) :
    (∑ i ∈ S, ∑ j ∈ S, C i j) =
      (∑ i ∈ S, ∑ j ∈ S.filter (A i), C i j) +
      (∑ i ∈ S, ∑ j ∈ S.filter (B i), C i j) -
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => A i j ∧ B i j), C i j) +
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => ¬ A i j ∧ ¬ B i j), C i j) := by
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : A i j <;> by_cases hb : B i j <;> simp [ha, hb]

/-- The real part of a Gram entry on the chosen measure. -/
noncomputable def realBlockGram {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℂ) : ℝ := (∫ t, f t * conj (g t) ∂μ).re

/-- The graph of edges that are near in both coordinates has product degree. -/
theorem sum_abs_product_overlap_le_of_degree {α P B : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset P) (T : Finset B) (nearP : P → P → Prop) (nearB : B → B → Prop)
    [DecidableRel nearP] [DecidableRel nearB] (dp db : ℕ) (F : P × B → α → ℂ)
    (hpOut : ∀ p ∈ S, (S.filter (nearP p)).card ≤ dp)
    (hpIn : ∀ p ∈ S, (S.filter (fun r => nearP r p)).card ≤ dp)
    (hbOut : ∀ b ∈ T, (T.filter (nearB b)).card ≤ db)
    (hbIn : ∀ b ∈ T, (T.filter (fun c => nearB c b)).card ≤ db)
    (hF : ∀ i ∈ (S ×ˢ T), Integrable (fun t => ‖F i t‖ ^ 2) μ) :
    (∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => nearP i.1 j.1 ∧ nearB i.2 j.2),
      |realBlockGram μ (F i) (F j)|) ≤
        (dp : ℝ) * (db : ℝ) * ∑ i ∈ (S ×ˢ T), ∫ t, ‖F i t‖ ^ 2 ∂μ := by
  let adj (i j : P × B) := nearP i.1 j.1 ∧ nearB i.2 j.2
  have hOut (i : P × B) (hi : i ∈ (S ×ˢ T)) : ((S ×ˢ T).filter (adj i)).card ≤ dp * db := by
    obtain ⟨hp, hb⟩ := Finset.mem_product.mp hi
    simp only [adj, Finset.filter_product, Finset.card_product]
    exact Nat.mul_le_mul (hpOut _ hp) (hbOut _ hb)
  have hIn (i : P × B) (hi : i ∈ (S ×ˢ T)) :
      ((S ×ˢ T).filter (fun j => adj j i)).card ≤ dp * db := by
    obtain ⟨hp, hb⟩ := Finset.mem_product.mp hi
    have hFilter : ((S ×ˢ T).filter (fun j => adj j i)) =
        (S.filter (fun r => nearP r i.1)) ×ˢ (T.filter (fun c => nearB c i.2)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_product, adj]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
        exact ⟨⟨h₁, h₃⟩, h₂, h₄⟩
      · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩
        exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    rw [hFilter, Finset.card_product]
    exact Nat.mul_le_mul (hpIn _ hp) (hbIn _ hb)
  simpa only [adj, realBlockGram, Nat.cast_mul] using
    sum_abs_re_integral_mul_conj_le_of_degree μ (S ×ˢ T) adj (dp * db) F hOut hIn hF

private theorem realBlockGram_sum_eq {α I J : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset I) (T : Finset J) (F : I → α → ℂ) (G : J → α → ℂ)
    (hIntegrable : ∀ i ∈ S, ∀ j ∈ T, Integrable (fun t => F i t * conj (G j t)) μ) :
    realBlockGram μ (fun t => ∑ i ∈ S, F i t) (fun t => ∑ j ∈ T, G j t) =
      ∑ i ∈ S, ∑ j ∈ T, realBlockGram μ (F i) (G j) := by
  unfold realBlockGram
  simp_rw [map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum S (fun i hi => integrable_finsetSum T (hIntegrable i hi)), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum T (hIntegrable i hi), Complex.re_sum]

private theorem sum_product_filter_first_eq {P B M : Type*} [AddCommMonoid M]
    (S : Finset P) (T : Finset B) (A : P → P → Prop) [DecidableRel A] (C : P × B → P × B → M) :
    (∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => A i.1 j.1), C i j) =
      ∑ p ∈ S, ∑ r ∈ S.filter (A p), ∑ b ∈ T, ∑ c ∈ T, C (p, b) (r, c) := by
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = ∑ b ∈ T, ∑ r ∈ S.filter (A p), ∑ c ∈ T, C (p, b) (r, c) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.filter_product_left, Finset.sum_product]
    _ = _ := Finset.sum_comm

private theorem sum_product_filter_second_eq {P B M : Type*} [AddCommMonoid M]
    (S : Finset P) (T : Finset B) (A : B → B → Prop) [DecidableRel A] (C : P × B → P × B → M) :
    (∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => A i.2 j.2), C i j) =
      ∑ b ∈ T, ∑ c ∈ T.filter (A b), ∑ p ∈ S, ∑ r ∈ S, C (p, b) (r, c) := by
  rw [Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ p ∈ S, ∑ c ∈ T.filter (A b), ∑ r ∈ S, C (p, b) (r, c) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.filter_product_right, Finset.sum_product_right]
    _ = _ := Finset.sum_comm

/-- The total energy equals the two coarse near sums, minus the overlap,
plus the signed sum of pairs that are far in both coordinates. -/
theorem product_block_gram_split {α P B : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset P) (T : Finset B)
    (nearP : P → P → Prop) (nearB : B → B → Prop) [DecidableRel nearP] [DecidableRel nearB]
    (F : P × B → α → ℂ)
    (hIntegrable : ∀ i ∈ (S ×ˢ T), ∀ j ∈ (S ×ˢ T),
      Integrable (fun t => F i t * conj (F j t)) μ) :
    (∫ t, ‖∑ i ∈ (S ×ˢ T), F i t‖ ^ 2 ∂μ) =
      (∑ p ∈ S, ∑ r ∈ S.filter (nearP p), realBlockGram μ
        (fun t => ∑ b ∈ T, F (p, b) t) (fun t => ∑ b ∈ T, F (r, b) t)) +
      (∑ b ∈ T, ∑ c ∈ T.filter (nearB b), realBlockGram μ
        (fun t => ∑ p ∈ S, F (p, b) t) (fun t => ∑ p ∈ S, F (p, c) t)) -
      (∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => nearP i.1 j.1 ∧ nearB i.2 j.2),
        realBlockGram μ (F i) (F j)) +
      (∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => ¬ nearP i.1 j.1 ∧ ¬ nearB i.2 j.2),
        realBlockGram μ (F i) (F j)) := by
  let C (i j : P × B) := realBlockGram μ (F i) (F j)
  have hAll : (∫ t, ‖∑ i ∈ (S ×ˢ T), F i t‖ ^ 2 ∂μ) = ∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T), C i j := by
    rw [← realBlockGram_sum_eq μ (S ×ˢ T) (S ×ˢ T) F F hIntegrable]
    simp only [realBlockGram, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]
  have hRows : (∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => nearP i.1 j.1), C i j) =
      ∑ p ∈ S, ∑ r ∈ S.filter (nearP p), realBlockGram μ
        (fun t => ∑ b ∈ T, F (p, b) t) (fun t => ∑ b ∈ T, F (r, b) t) := by
    rw [sum_product_filter_first_eq S T nearP C]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro r hr
    exact (realBlockGram_sum_eq μ T T (fun b => F (p, b)) (fun c => F (r, c))
      (fun b hb c hc => hIntegrable (p, b) (Finset.mem_product.mpr ⟨hp, hb⟩)
        (r, c) (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr).1, hc⟩))).symm
  have hCols : (∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => nearB i.2 j.2), C i j) =
      ∑ b ∈ T, ∑ c ∈ T.filter (nearB b), realBlockGram μ
        (fun t => ∑ p ∈ S, F (p, b) t) (fun t => ∑ p ∈ S, F (p, c) t) := by
    rw [sum_product_filter_second_eq S T nearB C]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro c hc
    exact (realBlockGram_sum_eq μ S S (fun p => F (p, b)) (fun r => F (r, c))
      (fun p hp r hr => hIntegrable (p, b) (Finset.mem_product.mpr ⟨hp, hb⟩)
        (r, c) (Finset.mem_product.mpr ⟨hr, (Finset.mem_filter.mp hc).1⟩))).symm
  rw [hAll, sum_correlations_eq_two_near_sub_overlap_add_both_far (S ×ˢ T)
    (fun i j => nearP i.1 j.1) (fun i j => nearB i.2 j.2) C, hRows, hCols]

/-- Coarse near bounds and the fine block energy pay for all pairs except
the signed contribution of those that are far in both coordinates. -/
theorem product_block_gram_le_of_near_budgets {α P B : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset P) (T : Finset B)
    (nearP : P → P → Prop) (nearB : B → B → Prop) [DecidableRel nearP] [DecidableRel nearB]
    (dp db : ℕ) (F : P × B → α → ℂ)
    (hpOut : ∀ p ∈ S, (S.filter (nearP p)).card ≤ dp)
    (hpIn : ∀ p ∈ S, (S.filter (fun r => nearP r p)).card ≤ dp)
    (hbOut : ∀ b ∈ T, (T.filter (nearB b)).card ≤ db)
    (hbIn : ∀ b ∈ T, (T.filter (fun c => nearB c b)).card ≤ db)
    (hSq : ∀ i ∈ (S ×ˢ T), Integrable (fun t => ‖F i t‖ ^ 2) μ)
    (hIntegrable : ∀ i ∈ (S ×ˢ T), ∀ j ∈ (S ×ˢ T),
      Integrable (fun t => F i t * conj (F j t)) μ)
    {A D E : ℝ}
    (hRow : (∑ p ∈ S, ∑ r ∈ S.filter (nearP p), realBlockGram μ
      (fun t => ∑ b ∈ T, F (p, b) t) (fun t => ∑ b ∈ T, F (r, b) t)) ≤ A)
    (hCol : (∑ b ∈ T, ∑ c ∈ T.filter (nearB b), realBlockGram μ
      (fun t => ∑ p ∈ S, F (p, b) t) (fun t => ∑ p ∈ S, F (p, c) t)) ≤ D)
    (hEnergy : (∑ i ∈ (S ×ˢ T), ∫ t, ‖F i t‖ ^ 2 ∂μ) ≤ E) :
    (∫ t, ‖∑ i ∈ (S ×ˢ T), F i t‖ ^ 2 ∂μ) ≤ A + D + (dp : ℝ) * (db : ℝ) * E +
      (∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => ¬ nearP i.1 j.1 ∧ ¬ nearB i.2 j.2),
        realBlockGram μ (F i) (F j)) := by
  have hOverlap := sum_abs_product_overlap_le_of_degree μ S T nearP nearB dp db F
    hpOut hpIn hbOut hbIn hSq
  have hNegOverlap :
      -(∑ i ∈ (S ×ˢ T), ∑ j ∈ (S ×ˢ T).filter (fun j => nearP i.1 j.1 ∧ nearB i.2 j.2),
        realBlockGram μ (F i) (F j)) ≤ (dp : ℝ) * (db : ℝ) * E := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => neg_le_abs _))).trans
      (hOverlap.trans (mul_le_mul_of_nonneg_left hEnergy (by positivity)))
  rw [product_block_gram_split μ S T nearP nearB F hIntegrable, sub_eq_add_neg]
  exact add_le_add (add_le_add (add_le_add hRow hCol) hNegOverlap) le_rfl

/-- Equal or adjacent natural frequency bands contribute at most three indices. -/
theorem card_adjacent_frequency_bands_le_three (T : Finset ℕ) (b : ℕ) :
    (T.filter (fun c : ℕ => |(b : ℤ) - (c : ℤ)| ≤ 1)).card ≤ 3 := by
  have hInc : T.filter (fun c : ℕ => |(b : ℤ) - (c : ℤ)| ≤ 1) ⊆ Finset.Icc (b - 1) (b + 1) := by
    intro c hc
    obtain ⟨hl, hu⟩ := abs_le.mp (Finset.mem_filter.mp hc).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hCard := Finset.card_le_card hInc
  rw [Nat.card_Icc] at hCard
  omega

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_correlations_eq_two_near_sub_overlap_add_both_far
#print axioms Goldbach.PrivateResearch.product_block_gram_split
#print axioms Goldbach.PrivateResearch.product_block_gram_le_of_near_budgets
