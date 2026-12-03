import WideApproximation
import Mathlib.Data.Finset.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Denominator first, numerator second. The endpoint 1/1 is included. -/
noncomputable def dirichletArcCandidates (M : ℕ) (t : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 1 M) ×ˢ (range (M+1))).filter (fun z =>
    z.2 ≤ z.1 ∧ z.2.Coprime z.1 ∧
      |t-(z.2:ℝ)/z.1| ≤ 1/(((M:ℝ)+1)*z.1))

theorem mem_dirichletArcCandidates {M q a : ℕ} {t : ℝ} :
    (q,a) ∈ dirichletArcCandidates M t ↔ 0 < q ∧ q ≤ M ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ 1/(((M:ℝ)+1)*q) := by
  classical
  simp only [dirichletArcCandidates, mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨hq,hqM⟩,_⟩,ha,hc,ht⟩
    exact ⟨hq,hqM,ha,hc,ht⟩
  · rintro ⟨hq,hqM,ha,hc,ht⟩
    exact ⟨⟨⟨hq,hqM⟩,by omega⟩,ha,hc,ht⟩

private theorem oriented_error_bound {M q : ℕ} (_hq : 0 < q) (hqM : q ≤ M) {v : ℝ}
    (hv : 0 ≤ v) (h : v ≤ 1/((M:ℝ)+1)) : 0 ≤ (q:ℝ)*v ∧ (q:ℝ)*v < 1 := by
  have hM : 0 < (M:ℝ)+1 := by positivity
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hv, ?_⟩
  calc
    _ ≤ (q:ℝ)*(1/((M:ℝ)+1)) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = (q:ℝ)/((M:ℝ)+1) := by ring
    _ < 1 := (div_lt_one hM).mpr (by exact_mod_cast Nat.lt_succ_of_le hqM)

/-- At the exact Dirichlet radius, two reduced approximants on the same
side of a point coincide. Positivity and the strict gain M/(M+1) also
handle equality at either endpoint of a closed arc. -/
theorem dirichletArc_same_side_unique {M q a s b : ℕ} {t : ℝ}
    (hqa : (q,a) ∈ dirichletArcCandidates M t) (hsb : (s,b) ∈ dirichletArcCandidates M t)
    (hside : ((a:ℝ)/q ≤ t ∧ (b:ℝ)/s ≤ t) ∨ (t ≤ (a:ℝ)/q ∧ t ≤ (b:ℝ)/s)) :
    (q,a) = (s,b) := by
  obtain ⟨hq,hqM,_,ha,hA⟩ := mem_dirichletArcCandidates.mp hqa
  obtain ⟨hs,hsM,_,hb,hB⟩ := mem_dirichletArcCandidates.mp hsb
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have scale (c d : ℕ) (hd : 0 < d) (hDist : |t-(c:ℝ)/d| ≤ 1/(((M:ℝ)+1)*d)) :
      |t*(d:ℝ)-c| ≤ 1/((M:ℝ)+1) := by
    have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    have h := mul_le_mul_of_nonneg_right hDist hd0.le
    rw [← abs_of_pos hd0, ← abs_mul,abs_of_pos hd0, sub_mul,div_mul_cancel₀ _ hd0.ne'] at h
    exact h.trans_eq (by field_simp)
  have hAS := scale a q hq hA
  have hBS := scale b s hs hB
  have hDet : |(a:ℝ)*s-(b:ℝ)*q| < 1 := by
    rcases hside with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have h1' := (div_le_iff₀ hq0).mp h1
      have h2' := (div_le_iff₀ hs0).mp h2
      rw [abs_of_nonneg (sub_nonneg.mpr h1')] at hAS
      rw [abs_of_nonneg (sub_nonneg.mpr h2')] at hBS
      obtain ⟨hX,hX'⟩ := oriented_error_bound hs hsM (sub_nonneg.mpr h1') hAS
      obtain ⟨hY,hY'⟩ := oriented_error_bound hq hqM (sub_nonneg.mpr h2') hBS
      exact abs_lt.mpr ⟨by linarith only [hY,hX'],by linarith only [hX,hY']⟩
    · have h1' := (le_div_iff₀ hq0).mp h1
      have h2' := (le_div_iff₀ hs0).mp h2
      rw [abs_of_nonpos (sub_nonpos.mpr h1'),neg_sub] at hAS
      rw [abs_of_nonpos (sub_nonpos.mpr h2'),neg_sub] at hBS
      obtain ⟨hX,hX'⟩ := oriented_error_bound hs hsM (sub_nonneg.mpr h1') hAS
      obtain ⟨hY,hY'⟩ := oriented_error_bound hq hqM (sub_nonneg.mpr h2') hBS
      exact abs_lt.mpr ⟨by linarith only [hX,hY'],by linarith only [hY,hX']⟩
  have hCross : a*s = b*q := by
    by_contra h
    have hInt : (a:ℤ)*s-(b:ℤ)*q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hOne : (1:ℝ) ≤ |(a:ℝ)*s-(b:ℝ)*q| := by exact_mod_cast Int.one_le_abs hInt
    exact (not_lt_of_ge hOne) hDet
  have hqs : q ∣ s := ha.symm.dvd_of_dvd_mul_left ⟨b, hCross.trans (Nat.mul_comm b q)⟩
  have hsq : s ∣ q := hb.symm.dvd_of_dvd_mul_left ⟨a, hCross.symm.trans (Nat.mul_comm a s)⟩
  obtain rfl := Nat.dvd_antisymm hqs hsq
  have hab := Nat.eq_of_mul_eq_mul_right hq hCross
  simp [hab]

theorem dirichletArcCandidates_card_le_two (M : ℕ) (t : ℝ) :
    (dirichletArcCandidates M t).card ≤ 2 := by
  classical
  let left (z : ℕ × ℕ) : Bool := decide ((z.2:ℝ)/z.1 ≤ t)
  have h := card_le_card_of_injOn (s:=dirichletArcCandidates M t) (t:=univ) left
    (fun _ _ => mem_univ _) (by
      rintro ⟨q,a⟩ hqa ⟨s,b⟩ hsb he
      apply dirichletArc_same_side_unique hqa hsb
      by_cases ha : (a:ℝ)/q ≤ t
      · exact Or.inl ⟨ha, of_decide_eq_true (by simpa only [left,ha,decide_true] using he.symm)⟩
      · exact Or.inr ⟨(lt_of_not_ge ha).le, le_of_not_ge (of_decide_eq_false
          (by simpa only [left,ha,decide_false] using he.symm))⟩)
  simpa using h

theorem dirichletArcCandidates_nonempty {M : ℕ} (hM : 0 < M) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : (dirichletArcCandidates M t).Nonempty := by
  obtain ⟨q,a,hq,hqM,ha,hc,hDist⟩ := reduced_dirichlet_on_unit hM ht
  exact ⟨(q,a),mem_dirichletArcCandidates.mpr ⟨hq,hqM,ha,hc,hDist⟩⟩

noncomputable def dirichletCell (M : ℕ) (z : ℕ × ℕ) : Set ℝ :=
  {t | |t-(z.2:ℝ)/z.1| ≤ 1/(((M:ℝ)+1)*z.1)}

theorem measurable_dirichletCell (M : ℕ) (z : ℕ × ℕ) : MeasurableSet (dirichletCell M z) :=
  (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet

/-- A complete sum of true energies over primitive Dirichlet cells costs at
most two copies of the original energy. The same region is retained throughout. -/
theorem dirichletCell_energy_sum_le_two {M : ℕ} (Z : Finset (ℕ × ℕ))
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1)
    (E : Set ℝ) {V : ℝ → ℝ} (hV0 : ∀ t, 0 ≤ V t) (hV : IntegrableOn V E volume) :
    (∑ z ∈ Z, ∫ t in E ∩ dirichletCell M z, V t) ≤ 2 * ∫ t in E, V t := by
  classical
  let F (z : ℕ × ℕ) := (dirichletCell M z).indicator V
  have hi (z : ℕ × ℕ) : IntegrableOn (F z) E volume := hV.indicator (measurable_dirichletCell M z)
  have he (z : ℕ × ℕ) : (∫ t in E ∩ dirichletCell M z, V t) = ∫ t in E, F z t :=
    (setIntegral_indicator (measurable_dirichletCell M z)).symm
  have hPt (t : ℝ) : ∑ z ∈ Z, F z t ≤ 2 * V t := by
    let S := Z.filter (fun z => t ∈ dirichletCell M z)
    have hSub : S ⊆ dirichletArcCandidates M t := by
      rintro ⟨q,a⟩ hz
      obtain ⟨hzZ,hzt⟩ := mem_filter.mp hz
      obtain ⟨hq,hM,ha,hc⟩ := hZ (q,a) hzZ
      exact mem_dirichletArcCandidates.mpr ⟨hq,hM,ha,hc,hzt⟩
    have hcard : (S.card:ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card hSub).trans (dirichletArcCandidates_card_le_two M t)
    have hSum : ∑ z ∈ Z, F z t = (S.card:ℝ)*V t := by
      change ∑ z ∈ Z, (if t ∈ dirichletCell M z then V t else 0) = _
      rw [← sum_filter, sum_const,nsmul_eq_mul]
    rw [hSum]
    exact mul_le_mul_of_nonneg_right hcard (hV0 t)
  simp_rw [he]
  rw [← integral_finsetSum Z (fun z _ => hi z), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun z _ => hi z)) (hV.const_mul 2) hPt

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.dirichletArc_same_side_unique
#print axioms Goldbach.PrivateResearch.dirichletArcCandidates_card_le_two
#print axioms Goldbach.PrivateResearch.dirichletArcCandidates_nonempty
#print axioms Goldbach.PrivateResearch.dirichletCell_energy_sum_le_two
