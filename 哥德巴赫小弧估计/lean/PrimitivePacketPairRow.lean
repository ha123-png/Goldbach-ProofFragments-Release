import PrimitivePrimePairCancellation
import PrimitiveRowReference

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

def reducedNumerators (q : ℕ) : Finset ℕ :=
  (range q).filter fun a => a.Coprime q

theorem reducedNumerators_card (q : ℕ) : (reducedNumerators q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  simp only [reducedNumerators,Nat.coprime_comm]

noncomputable def centeredPrimitiveMembership (D : Set ℝ) (q : ℕ) (β : ℝ) (a : ℕ) : ℝ :=
  D.indicator (fun _ => 1) ((a:ℝ)/q+β) - primitiveSelectionRatio D q β

theorem centeredPrimitiveMembership_sum {q : ℕ} (hq : 0 < q) (D : Set ℝ) (β : ℝ) :
    ∑ a ∈ reducedNumerators q, centeredPrimitiveMembership D q β a = 0 := by
  classical
  have hφ : (q.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have ha : ((reducedNumerators q).filter (fun a : ℕ => (a:ℝ)/q+β ∈ D)) =
      ((range q).filter (fun a : ℕ => a.Coprime q ∧ (a:ℝ)/q+β ∈ D)) := by
    rw [reducedNumerators,filter_filter]
  unfold centeredPrimitiveMembership
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,reducedNumerators_card]
  simp only [Set.indicator]
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one, ha, primitiveSelectionRatio]
  rw [mul_comm (q.totient:ℝ),div_mul_cancel₀ _ hφ,sub_self]

noncomputable def frozenPrimitivePrimePairRow {q : ℕ} [NeZero q] (n : ℕ) (D : Set ℝ) (β : ℝ) : ℝ :=
  (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ (cubeRetainedPrimes n).filter
    (fun l : ℕ => 2*((p:ZMod q)-(l:ZMod q)) ≠ 0),
    ((Real.log p:ℂ)*(Real.log l:ℂ)) * integerFourierPhase ((p:ℤ)-l) β *
      signedPrimitiveLag (q:=q) (reducedNumerators q) (centeredPrimitiveMembership D q β)
        ((p:ℤ)-l)).re

theorem frozenPrimitivePrimePairRow_eq {q : ℕ} [NeZero q] (n : ℕ) (D : Set ℝ) (β : ℝ) :
    frozenPrimitivePrimePairRow (q:=q) n D β =
      ∑ a ∈ reducedNumerators q,
        (D.indicator (fun t => ‖frozenCubePrimeLogSeries n t‖^2) ((a:ℝ)/q+β) -
          primitiveSelectionRatio D q β * ‖frozenCubePrimeLogSeries n ((a:ℝ)/q+β)‖^2) := by
  rw [frozenPrimitivePrimePairRow,← frozen_primitive_covariance_eq_retained_prime_pairs
    (reducedNumerators q) (fun a ha => (mem_filter.mp ha).2) _ (centeredPrimitiveMembership_sum
      (NeZero.pos q) D β)]
  apply sum_congr rfl
  intro a _
  unfold centeredPrimitiveMembership
  by_cases h : (a:ℝ)/q+β ∈ D <;> simp [Set.indicator,h,sub_mul]

private theorem primitiveSelectionRatio_le_one (D : Set ℝ) {q : ℕ} (hq : 0 < q) (β : ℝ) :
    primitiveSelectionRatio D q β ≤ 1 := by
  classical
  unfold primitiveSelectionRatio
  apply (div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))).mpr
  rw [← reducedNumerators_card]
  exact_mod_cast (card_le_card (fun a ha => mem_filter.mpr
    ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩) :
    ((range q).filter (fun a : ℕ => a.Coprime q ∧ (a:ℝ)/q+β ∈ D)).card ≤ (reducedNumerators q).card)

private theorem frozenEnergy_cont (n : ℕ) : Continuous (fun t => ‖frozenCubePrimeLogSeries n t‖^2) := by
  simp_rw [frozenCubePrimeLogSeries_eq_sum]
  unfold primeSeriesPhase
  fun_prop

/-- The signed prime-pair row integrates over one common beta interval for every
primitive numerator. Its mean and all doubled-zero lag classes have been removed. -/
theorem integral_frozenPrimitivePrimePairRow {q : ℕ} [NeZero q] (n : ℕ)
    (D : Set ℝ) (hD : MeasurableSet D) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ β in -ρ..ρ, frozenPrimitivePrimePairRow (q:=q) n D β) =
      ∑ a ∈ reducedNumerators q,
        ∫ t in Set.Icc ((a:ℝ)/q-ρ) ((a:ℝ)/q+ρ),
          D.indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t -
          primitiveSelectionRatio D q (t-(a:ℝ)/q) * ‖frozenCubePrimeLogSeries n t‖^2 := by
  let V := fun t => ‖frozenCubePrimeLogSeries n t‖^2
  let f (a : ℕ) (t : ℝ) := D.indicator V t - primitiveSelectionRatio D q (t-(a:ℝ)/q)*V t
  have hi (a : ℕ) : IntervalIntegrable (fun β => f a (β+(a:ℝ)/q)) volume (-ρ) ρ := by
    let v := fun β : ℝ => V (β+(a:ℝ)/q)
    have hv : Continuous v := (frozenEnergy_cont n).comp (continuous_id.add continuous_const)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self hρ)]
    have hI : IntegrableOn v (Set.Ioc (-ρ) ρ) volume := (hv.intervalIntegrable _ _).1
    have hJ := hI.indicator (hD.preimage (show Measurable (fun β : ℝ => β+(a:ℝ)/q)
      from measurable_id.add measurable_const))
    have hK := hI.bdd_mul (primitiveSelectionRatio_measurable hD q).aestronglyMeasurable
      (c:=1) (Filter.Eventually.of_forall (fun β => by
        rw [Real.norm_of_nonneg (primitiveSelectionRatio_nonneg ..)]
        exact primitiveSelectionRatio_le_one D (NeZero.pos q) β))
    convert hJ.sub hK using 1
    ext β
    simp only [f,add_sub_cancel_right,Pi.sub_apply,Set.indicator]
    rfl
  have he (β : ℝ) : frozenPrimitivePrimePairRow (q:=q) n D β =
      ∑ a ∈ reducedNumerators q, f a (β+(a:ℝ)/q) := by
    simp only [f,V,add_comm β,add_sub_cancel_left,frozenPrimitivePrimePairRow_eq]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun a _ => hi a)]
  apply sum_congr rfl
  intro a _
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc,add_comm (-ρ),← sub_eq_add_neg,add_comm ρ]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.centeredPrimitiveMembership_sum
#print axioms Goldbach.PrivateResearch.integral_frozenPrimitivePrimePairRow
