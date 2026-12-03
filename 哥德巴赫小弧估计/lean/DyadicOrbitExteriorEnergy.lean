import DyadicOrbitExteriorCover
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private noncomputable def orbitNumerators (q : ℕ) : Finset ℕ :=
  (range (q + 1)).filter (fun a => a.Coprime q)

noncomputable def orbitArc (q a : ℕ) (r : ℝ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r)

noncomputable def orbitModelTerm (n q a : ℕ) (t : ℝ) : ℝ :=
  4 * (n : ℝ) ^ 2 / ((Nat.totient q : ℝ) ^ 2 * (1 + ((n : ℝ) * (t - (a : ℝ) / q)) ^ 2))

noncomputable def orbitModelEnvelope (n W : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 W, ∑ a ∈ orbitNumerators q, orbitModelTerm n q a t

private theorem orbitModelEnvelope_nonneg (n W : ℕ) (t : ℝ) :
    0 ≤ orbitModelEnvelope n W t := by
  unfold orbitModelEnvelope
  exact sum_nonneg fun q _ => sum_nonneg fun a _ => by unfold orbitModelTerm; positivity

private theorem orbitModelTerm_le_envelope {n W q a : ℕ} {t : ℝ} (hq : 0 < q)
    (hqW : q ≤ W) (haq : a ≤ q) (ha : a.Coprime q) :
    orbitModelTerm n q a t ≤ orbitModelEnvelope n W t := by
  unfold orbitModelEnvelope
  apply (single_le_sum (s := orbitNumerators q) (f := fun a => orbitModelTerm n q a t)
    (fun _ _ => by unfold orbitModelTerm; positivity) ?_).trans
  · exact single_le_sum (f := fun q => ∑ a ∈ orbitNumerators q, orbitModelTerm n q a t)
      (fun q _ => sum_nonneg fun a _ => by unfold orbitModelTerm; positivity)
      (mem_Icc.mpr ⟨hq, hqW⟩)
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le haq), ha⟩

private theorem continuous_orbitModelEnvelope (n W : ℕ) : Continuous (orbitModelEnvelope n W) := by
  unfold orbitModelEnvelope
  apply continuous_finsetSum
  intro q hq
  apply continuous_finsetSum
  intro a _
  have hphi : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
  unfold orbitModelTerm
  have harg : Continuous (fun t : ℝ => (n : ℝ) * (t - (a : ℝ) / q)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  apply continuous_const.div (continuous_const.mul (continuous_const.add (harg.pow 2)))
  intro t
  have hargpos : 0 < 1 + ((n : ℝ) * (t - (a : ℝ) / q)) ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  exact (mul_pos (sq_pos_of_pos hphi) hargpos).ne'

private theorem norm_sq_add_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by
    nlinarith only [sq_nonneg (‖x‖ - ‖y‖)])

/-- Bound the energy on the part removed by the orbit guard. The model
envelope contains each reduced pair once, regardless of how many orbit
representatives witness it. The subtracted prefix uses one unit integral. -/
theorem integral_dyadicOrbit_hit_energy_le {n W depth : ℕ} {r : ℝ} {D B : Set ℝ}
    (hD : MeasurableSet D) (hI : D ⊆ Set.Icc (0 : ℝ) 1)
    (hB : ∀ u ∈ B, ∃ q a : ℕ, 0 < q ∧ q ≤ W / 2 ∧ a.Coprime q ∧
      |u - (a : ℝ) / q| ≤ r)
    (hHit : ∀ t ∈ D, ∃ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ depth ∈ B)
    (hgap : r * ((2 ^ depth * W : ℕ) : ℝ) < 1)
    {F U : ℝ → ℂ} (hF : Continuous F) (hU : Continuous U)
    {E M : ℕ → ℕ → ℝ → ℂ} (hE : ∀ q a, Continuous (E q a))
    (hDecomp : ∀ q a : ℕ, 0 < q → a ≤ q → a.Coprime q → ∀ t,
      F t = E q a t + M q a t)
    (hZero : ∀ q a : ℕ, ArithmeticFunction.moebius q = 0 → ∀ t, M q a t = 0)
    (hModel : ∀ q a : ℕ, 0 < q → q ≤ W → a ≤ q → a.Coprime q → ∀ t,
      t ∈ D → |t - (a : ℝ) / q| ≤ r → 2 * ‖M q a t‖ ^ 2 ≤ orbitModelTerm n q a t) :
    (∫ t in D, ‖F t - U t‖ ^ 2) ≤
      4 * (∑ q ∈ Icc 1 (2 ^ depth * W), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in orbitArc q a r, ‖E q a t‖ ^ 2) +
      2 * (∫ t in D, orbitModelEnvelope n W t) +
      2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖U t‖ ^ 2) := by
  let Q := 2 ^ depth * W
  let A := (Icc 1 Q).sigma orbitNumerators
  let V (i : (q : ℕ) × ℕ) := (orbitArc i.1 i.2 r).indicator (fun t => ‖E i.1 i.2 t‖ ^ 2)
  have hV₀ (i : (q : ℕ) × ℕ) (t : ℝ) : 0 ≤ V i t :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hVint (i : (q : ℕ) × ℕ) : IntegrableOn (V i) D := by
    exact (((hE i.1 i.2).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hI).indicator
      measurableSet_Icc
  have hSumInt : IntegrableOn (fun t => ∑ i ∈ A, V i t) D :=
    integrable_finsetSum _ (fun i _ => hVint i)
  have hEnvelopeInt : IntegrableOn (orbitModelEnvelope n W) D :=
    (continuous_orbitModelEnvelope n W).continuousOn.integrableOn_Icc.mono_set hI
  have hFint : IntegrableOn (fun t => ‖F t‖ ^ 2) D :=
    (hF.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hI
  have hUInt : IntegrableOn (fun t => ‖U t‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
    (hU.norm.pow 2).continuousOn.integrableOn_Icc
  have hCutInt : IntegrableOn (fun t => ‖F t - U t‖ ^ 2) D :=
    ((hF.sub hU).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hI
  have hPoint (t : ℝ) (ht : t ∈ D) :
      ‖F t‖ ^ 2 ≤ 2 * (∑ i ∈ A, V i t) + orbitModelEnvelope n W t := by
    obtain ⟨q, a, hq, hqQ, haq, hcop, hdist, hmu⟩ :=
      dyadicOrbit_hit_reduced_cover hB (hI ht) hgap (hHit t ht)
    have hMember : (⟨q, a⟩ : (q : ℕ) × ℕ) ∈ A :=
      mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq, hqQ⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le haq), hcop⟩⟩
    have hArc : t ∈ orbitArc q a r := by
      obtain ⟨hl, hu⟩ := abs_le.mp hdist
      exact ⟨by linarith only [hl], by linarith only [hu]⟩
    have hResidual : ‖E q a t‖ ^ 2 ≤ ∑ i ∈ A, V i t := by
      have hb := single_le_sum (f := fun i => V i t) (fun i _ => hV₀ i t) hMember
      simpa only [V, Set.indicator_of_mem hArc] using hb
    have hModel' : 2 * ‖M q a t‖ ^ 2 ≤ orbitModelEnvelope n W t := by
      by_cases hm : ArithmeticFunction.moebius q = 0
      · simpa only [hZero q a hm t, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
          orbitModelEnvelope_nonneg n W t
      · exact (hModel q a hq (hmu hm) haq hcop t ht hdist).trans
          (orbitModelTerm_le_envelope hq (hmu hm) haq hcop)
    rw [hDecomp q a hq haq hcop t]
    exact (norm_sq_add_le _ _).trans (by linarith only [hResidual, hModel'])
  have hSumIntegral : (∫ t in D, ∑ i ∈ A, V i t) ≤
      ∑ q ∈ Icc 1 Q, ∑ a ∈ orbitNumerators q, ∫ t in orbitArc q a r, ‖E q a t‖ ^ 2 := by
    rw [integral_finsetSum A (fun i _ => hVint i)]
    calc
      _ ≤ ∑ i ∈ A, ∫ t in orbitArc i.1 i.2 r, ‖E i.1 i.2 t‖ ^ 2 := by
        apply sum_le_sum
        intro i _
        change (∫ t in D, (orbitArc i.1 i.2 r).indicator (fun t => ‖E i.1 i.2 t‖ ^ 2) t) ≤ _
        have hArcMeas : MeasurableSet (orbitArc i.1 i.2 r) := measurableSet_Icc
        rw [setIntegral_indicator hArcMeas]
        exact setIntegral_mono_set ((hE i.1 i.2).norm.pow 2).continuousOn.integrableOn_Icc
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun _ ht => ht.2)
      _ = _ := by simp only [A, sum_sigma]
  have hFle : (∫ t in D, ‖F t‖ ^ 2) ≤
      2 * (∑ q ∈ Icc 1 Q, ∑ a ∈ orbitNumerators q, ∫ t in orbitArc q a r, ‖E q a t‖ ^ 2) +
        (∫ t in D, orbitModelEnvelope n W t) := by
    have h := setIntegral_mono_on hFint ((hSumInt.const_mul 2).add hEnvelopeInt) hD hPoint
    change _ ≤ ∫ t in D, 2 * (∑ i ∈ A, V i t) + orbitModelEnvelope n W t at h
    rw [integral_add (hSumInt.const_mul 2) hEnvelopeInt, integral_const_mul] at h
    exact h.trans (by linarith only [hSumIntegral])
  have hUle : (∫ t in D, ‖U t‖ ^ 2) ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖U t‖ ^ 2 :=
    setIntegral_mono_set hUInt (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ ht => hI ht)
  have hCut := setIntegral_mono_on hCutInt ((hFint.const_mul 2).add ((hUInt.mono_set hI).const_mul 2)) hD
    (fun t _ => by
      change ‖F t - U t‖ ^ 2 ≤ 2 * ‖F t‖ ^ 2 + 2 * ‖U t‖ ^ 2
      simpa only [sub_eq_add_neg, norm_neg] using norm_sq_add_le (F t) (-U t))
  change _ ≤ ∫ t in D, 2 * ‖F t‖ ^ 2 + 2 * ‖U t‖ ^ 2 at hCut
  rw [integral_add (hFint.const_mul 2) ((hUInt.mono_set hI).const_mul 2),
    integral_const_mul, integral_const_mul] at hCut
  change _ ≤ 4 * (∑ q ∈ Icc 1 Q, ∑ a ∈ orbitNumerators q, ∫ t in orbitArc q a r, ‖E q a t‖ ^ 2) +
    2 * (∫ t in D, orbitModelEnvelope n W t) + 2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖U t‖ ^ 2)
  linarith only [hCut, hFle, hUle]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integral_dyadicOrbit_hit_energy_le
