import ImprovedPacketTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Roots

open Finset Polynomial

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (packet length)

private noncomputable def packetEquation (m : ℕ) : Polynomial ℝ :=
  (∑ j ∈ range m, Chebyshev.T ℝ (((2:ℕ)^(j+1):ℕ):ℤ)) - C ((m:ℝ)/2)

private theorem packetEquation_eval (m : ℕ) (t : ℝ) :
    (packetEquation m).eval (Real.cos (2*Real.pi*t)) = packet m t - (m:ℝ)/2 := by
  unfold packetEquation packet
  simp only [eval_sub, eval_finsetSum, eval_C, Chebyshev.T_real_cos]
  apply congrArg (fun y : ℝ => y-(m:ℝ)/2)
  apply sum_congr rfl
  intro j _
  push_cast
  ring_nf

private theorem packetEquation_ne_zero {m : ℕ} (hm : 0 < m) : packetEquation m ≠ 0 := by
  intro h
  have hh := packetEquation_eval m 0
  simp [h,packet] at hh
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  linarith

private theorem packetEquation_degree (m : ℕ) : (packetEquation m).natDegree ≤ 2^m := by
  apply (natDegree_sub_le ..).trans
  apply max_le
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [Chebyshev.natDegree_T]
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hj) :
      2^(j+1) ≤ 2^m)
  · simp

/-- Two inverse-cosine images of the polynomial roots contain all
crossings of the original strict half-height packet on the unit interval. -/
noncomputable def packetBoundary (m : ℕ) : Finset ℝ := by
  classical
  let R := (packetEquation m).roots.toFinset
  let u (x : ℝ) := Real.arccos x/(2*Real.pi)
  exact R.image u ∪ R.image (fun x => 1-u x)

theorem packetBoundary_card (m : ℕ) : (packetBoundary m).card ≤ 2*2^m := by
  classical
  have hr := (packetEquation m).roots.toFinset_card_le.trans
    ((card_roots' _).trans (packetEquation_degree m))
  apply (card_union_le ..).trans
  exact (add_le_add (card_image_le.trans hr) (card_image_le.trans hr)).trans_eq (by omega)

theorem mem_packetBoundary {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : packet m t = (m:ℝ)/2) : t ∈ packetBoundary m := by
  classical
  let x := Real.cos (2*Real.pi*t)
  have he : (packetEquation m).eval x = 0 := (packetEquation_eval m t).trans (sub_eq_zero.mpr h)
  have hx : x ∈ (packetEquation m).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots (packetEquation_ne_zero hm)).mpr he)
  have hpi := Real.pi_pos
  rcases le_or_gt t (1/2) with ht'|ht'
  · apply mem_union_left _ (mem_image.mpr ⟨x,hx,?_⟩)
    have ha := Real.arccos_cos (mul_nonneg (by positivity : 0 ≤ 2*Real.pi) ht.1)
      (by nlinarith [mul_nonneg ((sub_nonneg.mpr ht')) hpi.le] : 2*Real.pi*t ≤ Real.pi)
    dsimp only [x]
    rw [ha]
    field_simp
  · apply mem_union_right _ (mem_image.mpr ⟨x,hx,?_⟩)
    have hb : Real.cos (2*Real.pi*(1-t)) = x := by
      dsimp only [x]
      rw [show 2*Real.pi*(1-t)=2*Real.pi-2*Real.pi*t by ring, Real.cos_two_pi_sub]
    have hu := Real.arccos_cos (mul_nonneg (by positivity : 0 ≤ 2*Real.pi) (sub_nonneg.mpr ht.2))
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) hpi.le] : 2*Real.pi*(1-t) ≤ Real.pi)
    change 1-Real.arccos x/(2*Real.pi)=t
    rw [← hb, hu]
    field_simp
    ring

theorem crossing_mem_packetBoundary {m : ℕ} (hm : 0 < m) {t x r : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hT : (m:ℝ)/2 < packet m t) (hX : packet m x ≤ (m:ℝ)/2) (hd : |t-x| ≤ r) :
    ∃ b ∈ packetBoundary m, t ∈ Set.Icc (b-r) (b+r) := by
  have hc : Continuous (packet m) := by unfold packet; fun_prop
  have hh : (m:ℝ)/2 ∈ Set.uIcc (packet m x) (packet m t) := Set.mem_uIcc_of_le hX hT.le
  obtain ⟨b,hb,hLevel⟩ := intermediate_value_uIcc hc.continuousOn hh
  refine ⟨b,mem_packetBoundary hm (Set.uIcc_subset_Icc hx ht hb) hLevel,?_⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  rcases le_total x t with hxt|htx
  · rw [Set.uIcc_of_le hxt] at hb
    exact ⟨by linarith only [hb.2,h₁,h₂],by linarith only [hb.1,h₂]⟩
  · rw [Set.uIcc_of_ge htx] at hb
    exact ⟨by linarith only [hb.2,h₁],by linarith only [hb.1,h₁,h₂]⟩

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.packetBoundary_card
#print axioms Goldbach.PrivateResearch.FrozenFarey.mem_packetBoundary
#print axioms Goldbach.PrivateResearch.FrozenFarey.crossing_mem_packetBoundary
