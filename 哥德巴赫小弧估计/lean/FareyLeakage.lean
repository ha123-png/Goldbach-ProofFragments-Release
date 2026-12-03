import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace Goldbach.PrivateResearch

private noncomputable def harmonicRange (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹

private theorem harmonicRange_pow (j : ℕ) : harmonicRange (2 ^ j) ≤ (j : ℝ) + 1 := by
  induction j with
  | zero => simp [harmonicRange]
  | succ j ih =>
    let m : ℕ := 2 ^ j
    have hm : 0 < m := by positivity
    rw [show 2 ^ (j + 1) = m + m by simp [m, pow_succ, Nat.mul_two], harmonicRange,
      sum_range_add]
    have htail :
        (∑ i ∈ range m, (((m + i : ℕ) : ℝ) + 1)⁻¹) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ range m, (m : ℝ)⁻¹ := by
          apply sum_le_sum
          intro i _
          apply inv_anti₀ (by positivity)
          push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) i]
        _ = 1 := by simp [nsmul_eq_mul, (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne']
    change harmonicRange m + _ ≤ _
    change harmonicRange m ≤ (j : ℝ) + 1 at ih
    push_cast at htail
    push_cast
    linarith only [ih, htail]

private theorem harmonicRange_le (m M : ℕ) (hm : m ≤ M) :
    harmonicRange m ≤ 2 + (Nat.log 2 (M + 1) : ℝ) := by
  let j := Nat.log 2 (M + 1)
  have hpow : m ≤ 2 ^ (j + 1) :=
    hm.trans ((Nat.le_succ M).trans (Nat.lt_pow_succ_log_self (by decide) (M + 1)).le)
  have hmono : harmonicRange m ≤ harmonicRange (2 ^ (j + 1)) := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono hpow) (fun _ _ _ => by positivity)
  have h := harmonicRange_pow (j + 1)
  push_cast at h
  change harmonicRange m ≤ 2 + (j : ℝ)
  linarith only [hmono, h]

/-- The nearest center contributes at most (1/d), and the remaining ordered
centers are bounded by a harmonic sum at spacing (\delta). -/
theorem reciprocal_right_le_harmonic (s : Finset ℝ) {x δ d : ℝ}
    (hδ : 0 < δ) (hd : 0 < d)
    (hside : ∀ c ∈ s, d ≤ c - x)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → δ ≤ b - a) :
    (∑ c ∈ s, (c - x)⁻¹) ≤ d⁻¹ +
      δ⁻¹ * (2 + (Nat.log 2 (s.card + 1) : ℝ)) := by
  generalize hcard : s.card = k
  cases k with
  | zero =>
    have hs : s = ∅ := card_eq_zero.mp hcard
    simp only [hs, sum_empty]
    positivity
  | succ m =>
    let e : Fin (m + 1) ↪o ℝ := s.orderEmbOfFin hcard
    have he (i : Fin (m + 1)) : e i ∈ s := s.orderEmbOfFin_mem hcard i
    have hindex : ∀ j : ℕ, ∀ hj : j < m + 1, d + (j : ℝ) * δ ≤ e ⟨j, hj⟩ - x := by
      intro j
      induction j with
      | zero =>
        intro hj
        simpa using hside _ (he ⟨0, hj⟩)
      | succ j ih =>
        intro hj
        have hj' : j < m + 1 := Nat.lt_of_succ_lt hj
        have hij : (⟨j, hj'⟩ : Fin (m + 1)) < ⟨j + 1, hj⟩ := Nat.lt_succ_self j
        have hgap := hsep _ (he ⟨j, hj'⟩) _ (he ⟨j + 1, hj⟩) (e.strictMono hij)
        push_cast
        linarith only [ih hj', hgap]
    have hsum : (∑ c ∈ s, (c - x)⁻¹) =
        ∑ i : Fin (m + 1), (e i - x)⁻¹ := by
      rw [← s.map_orderEmbOfFin_univ hcard, sum_map]
      rfl
    have hfirst : (e 0 - x)⁻¹ ≤ d⁻¹ :=
      inv_anti₀ hd (hside _ (he 0))
    have htail : (∑ i : Fin m, (e i.succ - x)⁻¹) ≤
        ∑ i : Fin m, δ⁻¹ * (((i : ℕ) : ℝ) + 1)⁻¹ := by
      apply sum_le_sum
      intro i _
      rw [← mul_inv]
      apply inv_anti₀ (by positivity)
      have h := hindex ((i : ℕ) + 1) i.succ.isLt
      push_cast at h
      change d + ((i : ℕ) + 1 : ℝ) * δ ≤ e i.succ - x at h
      linarith only [h, hd]
    have hharm : (∑ i : Fin m, (((i : ℕ) : ℝ) + 1)⁻¹) = harmonicRange m := by
      apply Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1)⁻¹)
    rw [hsum, Fin.sum_univ_succ]
    have hlog := harmonicRange_le m (m + 1) (Nat.le_succ m)
    calc
      _ ≤ d⁻¹ + ∑ i : Fin m, δ⁻¹ * (((i : ℕ) : ℝ) + 1)⁻¹ := add_le_add hfirst htail
      _ = d⁻¹ + δ⁻¹ * harmonicRange m := by rw [← mul_sum, hharm]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hδ.le))

/-- Splitting the centers at the evaluation point permits one nearest
center on each side. -/
theorem reciprocal_dist_add_le_harmonic (s : Finset ℝ) {x δ d ρ : ℝ}
    (hδ : 0 < δ) (hd : 0 < ρ + d)
    (hdist : ∀ c ∈ s, d ≤ |c - x|)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ ≤ |b - a|) :
    (∑ c ∈ s, (ρ + |c - x|)⁻¹) ≤
      2 * (ρ + d)⁻¹ + 2 * δ⁻¹ * (2 + (Nat.log 2 (s.card + 1) : ℝ)) := by
  let right := s.filter (fun c => x ≤ c)
  let left := s.filter (fun c => ¬ x ≤ c)
  let refl := left.image (fun c => -c)
  have hrsub : right ⊆ s := filter_subset _ _
  have hlsub : left ⊆ s := filter_subset _ _
  have hrefl : refl.card ≤ s.card := card_image_le.trans (card_le_card hlsub)
  have hrside (c : ℝ) (hc : c ∈ right) : ρ + d ≤ c - (x - ρ) := by
    have h := hdist c (hrsub hc)
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hc).2)] at h
    linarith only [h]
  have basis (t : Finset ℝ) (m : ℝ) (htcard : t.card ≤ s.card)
      (htside : ∀ c ∈ t, ρ + d ≤ c - m)
      (htsep : ∀ a ∈ t, ∀ b ∈ t, a < b → δ ≤ b - a) :
      (∑ c ∈ t, (c - m)⁻¹) ≤
        (ρ + d)⁻¹ + δ⁻¹ * (2 + (Nat.log 2 (s.card + 1) : ℝ)) := by
    have hlog : (Nat.log 2 (t.card + 1) : ℝ) ≤ (Nat.log 2 (s.card + 1) : ℝ) := by
      exact_mod_cast Nat.log_mono_right (Nat.succ_le_succ htcard)
    exact (reciprocal_right_le_harmonic t hδ hd htside htsep).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl 2) hlog)
        (inv_nonneg.mpr hδ.le)))
  have hr := basis right (x - ρ) (card_le_card hrsub) hrside
    (fun a ha b hb hab => by
      simpa only [abs_of_pos (sub_pos.mpr hab)] using hsep a (hrsub ha) b (hrsub hb) hab.ne)
  have hl := basis refl (-x - ρ) hrefl (fun c hc => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    have ha' : a < x := lt_of_not_ge (mem_filter.mp ha).2
    have h := hdist a (hlsub ha)
    rw [abs_of_neg (sub_neg.mpr ha')] at h
    linarith only [h])
    (fun a ha b hb hab => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      have hvu : v < u := by linarith only [hab]
      have h := hsep v (hlsub hv) u (hlsub hu) hvu.ne
      rw [abs_of_pos (sub_pos.mpr hvu)] at h
      linarith only [h])
  have hrEq : (∑ c ∈ right, (ρ + |c - x|)⁻¹) = ∑ c ∈ right, (c - (x - ρ))⁻¹ := by
    apply sum_congr rfl
    intro c hc
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hc).2)]
    congr 1
    linarith
  have hlEq : (∑ c ∈ left, (ρ + |c - x|)⁻¹) = ∑ c ∈ refl, (c - (-x - ρ))⁻¹ := by
    rw [show refl = left.image (fun c => -c) by rfl, sum_image (fun a _ b _ h => neg_injective h)]
    apply sum_congr rfl
    intro c hc
    have hcx : c < x := lt_of_not_ge (mem_filter.mp hc).2
    rw [abs_of_neg (sub_neg.mpr hcx)]
    congr 1
    linarith
  have hsplit :
      (∑ c ∈ right, (ρ + |c - x|)⁻¹) + (∑ c ∈ left, (ρ + |c - x|)⁻¹) =
        ∑ c ∈ s, (ρ + |c - x|)⁻¹ :=
    sum_filter_add_sum_filter_not s (fun c => x ≤ c) _
  rw [← hsplit, hrEq, hlEq]
  linarith only [hr, hl]

noncomputable def unitCircleDist (a b : ℝ) : ℝ := min |a - b| (1 - |a - b|)

private noncomputable def centerLift (x c : ℝ) : ℝ :=
  if x + 1 / 2 < c then c - 1 else if c < x - 1 / 2 then c + 1 else c

private theorem centerLift_integer (x c : ℝ) :
    ∃ j : ℤ, centerLift x c = c + (j : ℝ) := by
  by_cases h₁ : x + 1 / 2 < c
  · exact ⟨-1, by simp [centerLift, h₁, sub_eq_add_neg]⟩
  · by_cases h₂ : c < x - 1 / 2
    · exact ⟨1, by simp [centerLift, h₁, h₂]⟩
    · exact ⟨0, by simp [centerLift, h₁, h₂]⟩

private theorem abs_centerLift_sub {x c : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |centerLift x c - x| = unitCircleDist c x := by
  by_cases h₁ : x + 1 / 2 < c
  · rw [show centerLift x c = c - 1 by simp [centerLift, h₁], unitCircleDist,
      abs_of_nonpos (by linarith [hc.2, hx.1] : c - 1 - x ≤ 0),
      abs_of_nonneg (by linarith only [h₁] : 0 ≤ c - x),
      min_eq_right (by linarith only [h₁])]
    linarith
  · by_cases h₂ : c < x - 1 / 2
    · rw [show centerLift x c = c + 1 by simp [centerLift, h₁, h₂], unitCircleDist,
        abs_of_nonneg (by linarith [hc.1, hx.2] : 0 ≤ c + 1 - x),
        abs_of_nonpos (by linarith only [h₂] : c - x ≤ 0),
        min_eq_right (by linarith only [h₂])]
      linarith
    · rw [show centerLift x c = c by simp [centerLift, h₁, h₂], unitCircleDist]
      have hhalf : |c - x| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith only [le_of_not_gt h₂], by linarith only [le_of_not_gt h₁]⟩
      exact (min_eq_left (by linarith only [hhalf])).symm

private theorem unitCircleDist_le_abs_add_int (a b : ℝ) (j : ℤ) :
    unitCircleDist a b ≤ |a - b + (j : ℝ)| := by
  by_cases hj : j = 0
  · simpa [hj, unitCircleDist] using (min_le_left |a - b| (1 - |a - b|))
  · have hbigZ : (1 : ℤ) ≤ |j| := by
      have hpos : (0 : ℤ) < |j| := abs_pos.mpr hj
      omega
    have hbig : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hbigZ
    have htri := abs_add_le (a - b + (j : ℝ)) (-(a - b))
    rw [show a - b + (j : ℝ) + -(a - b) = j by linarith, abs_neg] at htri
    exact (min_le_right _ _).trans (by linarith only [hbig, htri])

/-- Farey-style reciprocal-distance bound on real representatives of the unit circle. -/
theorem reciprocal_unitCircleDist_add_le_harmonic (s : Finset ℝ) {x δ d ρ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ c ∈ s, c ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 < δ) (hd : 0 < ρ + d)
    (hdist : ∀ c ∈ s, d ≤ unitCircleDist c x)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ ≤ unitCircleDist b a) :
    (∑ c ∈ s, (ρ + unitCircleDist c x)⁻¹) ≤
      2 * (ρ + d)⁻¹ + 2 * δ⁻¹ * (2 + (Nat.log 2 (s.card + 1) : ℝ)) := by
  classical
  let t := s.image (centerLift x)
  have hgap (a b : ℝ) (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
      δ ≤ |centerLift x b - centerLift x a| := by
    obtain ⟨j, hj⟩ := centerLift_integer x a
    obtain ⟨k, hk⟩ := centerLift_integer x b
    calc
      _ ≤ unitCircleDist b a := hsep a ha b hb hne
      _ ≤ |b - a + ((k - j : ℤ) : ℝ)| := unitCircleDist_le_abs_add_int b a (k - j)
      _ = |centerLift x b - centerLift x a| := by
        rw [hj, hk]
        congr 1
        push_cast
        linarith
  have hinj : Set.InjOn (centerLift x) (s : Set ℝ) := by
    intro a ha b hb heq
    by_contra hne
    have h := hgap a b ha hb hne
    rw [heq, sub_self, abs_zero] at h
    exact hδ.not_ge h
  have htdist (c : ℝ) (hc : c ∈ t) : d ≤ |c - x| := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    rw [abs_centerLift_sub hx (hs a ha)]
    exact hdist a ha
  have htsep (a : ℝ) (ha : a ∈ t) (b : ℝ) (hb : b ∈ t) (hne : a ≠ b) :
      δ ≤ |b - a| := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    exact hgap u v hu hv (fun h => hne (congrArg (centerLift x) h))
  have hcard : t.card = s.card := card_image_of_injOn hinj
  have hsum : (∑ c ∈ t, (ρ + |c - x|)⁻¹) = ∑ c ∈ s, (ρ + unitCircleDist c x)⁻¹ := by
    change (∑ c ∈ s.image (centerLift x), (ρ + |c - x|)⁻¹) = _
    rw [sum_image (fun a ha b hb heq => hinj ha hb heq)]
    exact sum_congr rfl fun c hc => by rw [abs_centerLift_sub hx (hs c hc)]
  simpa only [hsum, hcard] using reciprocal_dist_add_le_harmonic t hδ hd htdist htsep

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.reciprocal_dist_add_le_harmonic
#print axioms Goldbach.PrivateResearch.reciprocal_unitCircleDist_add_le_harmonic
