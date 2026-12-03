import DyadicOrbitExteriorEnergy

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Bound the integral on a covered subset by the sum of masked arc integrals. -/
theorem integral_covered_rational_arc_sum {D H : Set ℝ} (hD : MeasurableSet D)
    (hH : MeasurableSet H) (hDH : D ⊆ H) (hI : D ⊆ Set.Icc 0 1)
    (Q : Finset ℕ) (A : ℕ → Finset ℕ) (r : ℕ → ℝ) (F : ℝ → ℝ)
    (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t)
    (hCover : ∀ t ∈ D, ∃ q ∈ Q, ∃ a ∈ A q, t ∈ orbitArc q a (r q)) :
    (∫ t in D, F t) ≤ ∑ q ∈ Q, ∑ a ∈ A q, ∫ t in orbitArc q a (r q), H.indicator F t := by
  let f := H.indicator F
  let pairs := Q.sigma A
  let J (i : (q : ℕ) × ℕ) := orbitArc i.1 i.2 (r i.1)
  let g (i : (q : ℕ) × ℕ) := (J i).indicator f
  have hf0 (t) : 0 ≤ f t := Set.indicator_nonneg (fun u _ => hF0 u) _
  have hg0 (i t) : 0 ≤ g i t := Set.indicator_nonneg (fun u _ => hf0 u) _
  have hfInt (a b : ℝ) : IntegrableOn f (Set.Icc a b) := hF.continuousOn.integrableOn_Icc.indicator hH
  have hgInt (i) : IntegrableOn (g i) D := ((hfInt 0 1).mono_set hI).indicator measurableSet_Icc
  have hMajor (t : ℝ) (ht : t ∈ D) : F t ≤ ∑ i ∈ pairs, g i t := by
    obtain ⟨q,hq,a,ha,htA⟩ := hCover t ht
    let i : (q : ℕ) × ℕ := ⟨q,a⟩
    have hi : i ∈ pairs := mem_sigma.mpr ⟨hq,ha⟩
    have hj : t ∈ J i := htA
    have h := single_le_sum (f := fun i => g i t) (fun i _ => hg0 i t) hi
    simpa only [g,Set.indicator_of_mem hj,f,Set.indicator_of_mem (hDH ht)] using h
  have hInt := setIntegral_mono_on (hF.continuousOn.integrableOn_Icc.mono_set hI)
    (integrable_finsetSum pairs (fun i _ => hgInt i)) hD hMajor
  rw [integral_finsetSum pairs (fun i _ => hgInt i)] at hInt
  have hCharge (i) : (∫ t in D, g i t) ≤ ∫ t in J i, f t := by
    change (∫ t in D, (J i).indicator f t) ≤ _
    rw [setIntegral_indicator (show MeasurableSet (J i) from measurableSet_Icc)]
    exact setIntegral_mono_set (hfInt _ _) (Filter.Eventually.of_forall hf0)
      (Filter.Eventually.of_forall fun _ ht => ht.2)
  have hRows := hInt.trans (sum_le_sum fun i _ => hCharge i)
  simp only [pairs, sum_sigma] at hRows
  exact hRows

theorem integral_orbitArc_shift (q a : ℕ) {R : ℝ} (hR₀ : 0 ≤ R) (f : ℝ → ℝ) :
    (∫ t in orbitArc q a R, f t) = ∫ β in (-R)..R, f (β + (a:ℝ)/q) := by
  let c := (a:ℝ)/q
  have hR : -R ≤ R := neg_le_self hR₀
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le
    (show -R + c ≤ R + c by linarith only [hR]), ← integral_Icc_eq_integral_Ioc]
  have hArc : orbitArc q a R = Set.Icc (-R+c) (R+c) := by
    change Set.Icc (c-R) (c+R) = Set.Icc (-R+c) (R+c)
    rw [sub_eq_add_neg,add_comm c (-R),add_comm c R]
  rw [hArc]

/-- Integrate a per-shift numerator count against a pointwise upper bound for
the true energy. Arc overlaps charge only positive quantities. -/
theorem integral_covered_rational_rows_le {D H : Set ℝ} (hD : MeasurableSet D)
    (hH : MeasurableSet H) (hDH : D ⊆ H) (hI : D ⊆ Set.Icc 0 1)
    (Q : Finset ℕ) (A : ℕ → Finset ℕ) (r K V : ℕ → ℝ) (F : ℝ → ℝ)
    (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t)
    (hr : ∀ q ∈ Q, 0 ≤ r q) (hV : ∀ q ∈ Q, 0 ≤ V q)
    (hCover : ∀ t ∈ D, ∃ q ∈ Q, ∃ a ∈ A q, t ∈ orbitArc q a (r q))
    (hCount : ∀ q ∈ Q, ∀ β ∈ Set.Icc (-(r q)) (r q),
      (∑ a ∈ A q, H.indicator (fun _ => (1:ℝ)) ((a:ℝ)/q+β)) ≤ K q)
    (hAmp : ∀ q ∈ Q, ∀ a ∈ A q, ∀ β ∈ Set.Icc (-(r q)) (r q),
      (a:ℝ)/q+β ∈ H → F ((a:ℝ)/q+β) ≤ V q) :
    (∫ t in D, F t) ≤ ∑ q ∈ Q, 2*r q*K q*V q := by
  let f := H.indicator F
  have hRows := integral_covered_rational_arc_sum hD hH hDH hI Q A r F hF hF0 hCover
  apply hRows.trans (sum_le_sum ?_)
  intro q hq
  let R := r q
  have hR : -R ≤ R := neg_le_self (hr q hq)
  let c (a : ℕ) := (a:ℝ)/q
  have hint (a) : IntervalIntegrable (fun β => f (β+c a)) volume (-R) R := by
    have hh : IntervalIntegrable F volume (-R+c a) (R+c a) := hF.intervalIntegrable _ _
    have hh' : IntervalIntegrable f volume (-R+c a) (R+c a) :=
      ⟨hh.1.indicator hH,hh.2.indicator hH⟩
    simpa only [add_sub_cancel_right] using hh'.comp_add_right (c a)
  have hmove (a) : (∫ t in orbitArc q a (r q), f t) = ∫ β in (-R)..R, f (β+c a) :=
    integral_orbitArc_shift q a (hr q hq) f
  change (∑ a ∈ A q, ∫ t in orbitArc q a (r q), f t) ≤ 2*r q*K q*V q
  simp_rw [hmove]
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hint a)]
  have hp (β : ℝ) (hb : β ∈ Set.Icc (-R) R) :
      (∑ a ∈ A q, f (β+c a)) ≤ K q*V q := by
    calc
      _ ≤ ∑ a ∈ A q, H.indicator (fun _ => (1:ℝ)) (c a+β) * V q := by
        apply sum_le_sum
        intro a ha
        rw [add_comm β (c a)]
        by_cases hmem : c a+β ∈ H
        · simpa only [f,Set.indicator_of_mem hmem,one_mul] using (hAmp q hq a ha β hb hmem)
        · simp only [f,Set.indicator_of_notMem hmem,zero_mul,le_refl]
      _ = (∑ a ∈ A q, H.indicator (fun _ => (1:ℝ)) (c a+β))*V q := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCount q hq β hb) (hV q hq)
  have hSumInt : IntervalIntegrable (fun β => ∑ a ∈ A q, f (β+c a)) volume (-R) R :=
    ⟨integrable_finsetSum (A q) (fun a _ => (hint a).1),
      integrable_finsetSum (A q) (fun a _ => (hint a).2)⟩
  calc
    _ ≤ ∫ _β in (-R)..R, K q*V q :=
      intervalIntegral.integral_mono_on hR hSumInt intervalIntegrable_const hp
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; dsimp [R]; ring

/-- A bound on all samples under a common displacement pays for the actual
union of arcs, including overlaps and intersections with the frozen mask. -/
theorem integral_common_rational_arcs_of_samples {D : Set ℝ} (hD : MeasurableSet D)
    (hI : D ⊆ Set.Icc 0 1) (Q : Finset ℕ) (A : ℕ → Finset ℕ) {r K : ℝ}
    (hr : 0 ≤ r) (F : ℝ → ℝ) (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t)
    (hCover : ∀ t ∈ D, ∃ q ∈ Q, ∃ a ∈ A q, t ∈ orbitArc q a r)
    (hSamples : ∀ β ∈ Set.Icc (-r) r, (∑ q ∈ Q, ∑ a ∈ A q, F ((a:ℝ)/q+β)) ≤ K) :
    (∫ t in D, F t) ≤ 2*r*K := by
  have h := integral_covered_rational_arc_sum hD MeasurableSet.univ (Set.subset_univ D) hI
    Q A (fun _ => r) F hF hF0 hCover
  simp only [Set.indicator_univ] at h
  have hc (q a : ℕ) : Continuous (fun β : ℝ => F (β+(a:ℝ)/q)) :=
    hF.comp (continuous_id.add continuous_const)
  have hRow (q : ℕ) : Continuous (fun β : ℝ => ∑ a ∈ A q, F (β+(a:ℝ)/q)) :=
    continuous_finsetSum _ (fun a _ => hc q a)
  have hAll : Continuous (fun β : ℝ => ∑ q ∈ Q, ∑ a ∈ A q, F (β+(a:ℝ)/q)) :=
    continuous_finsetSum _ (fun q _ => hRow q)
  have hArc (q a : ℕ) := integral_orbitArc_shift q a hr F
  simp_rw [hArc] at h
  have he (q : ℕ) : (∑ a ∈ A q, ∫ β in (-r)..r, F (β+(a:ℝ)/q)) =
      ∫ β in (-r)..r, ∑ a ∈ A q, F (β+(a:ℝ)/q) :=
    (intervalIntegral.integral_finsetSum (fun a _ => (hc q a).intervalIntegrable _ _)).symm
  simp_rw [he] at h
  rw [← intervalIntegral.integral_finsetSum (fun q _ => (hRow q).intervalIntegrable _ _)] at h
  have hp (β : ℝ) (hb : β ∈ Set.Icc (-r) r) : (∑ q ∈ Q, ∑ a ∈ A q, F (β+(a:ℝ)/q)) ≤ K := by
    simpa only [add_comm β] using hSamples β hb
  apply h.trans
  calc
    _ ≤ ∫ _β in (-r)..r, K :=
      intervalIntegral.integral_mono_on (neg_le_self hr) (hAll.intervalIntegrable _ _)
        intervalIntegrable_const hp
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integral_covered_rational_rows_le
#print axioms Goldbach.PrivateResearch.integral_common_rational_arcs_of_samples
