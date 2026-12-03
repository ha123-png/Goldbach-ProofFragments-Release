import GuardedCofactorDifferences
import TightGuardedCofactor

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

private theorem regularLongDenominator_bounds {n q : ℕ} (hq : q ∈ regularLongDenominators n) :
    0 < q ∧ q ≤ n := by
  have h := mem_Ioc.mp (mem_filter.mp hq).1
  exact ⟨(Nat.zero_le _).trans_lt h.1, h.2⟩

/-- The real Fourier coefficient of the centered and projected row. -/
noncomputable def tightDifferenceRow (n q : ℕ) (S : Finset ℕ) (h : ℤ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (signedPrimitiveLag (q := q) (reducedNumerators q)
      (staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2) q S) h).re

/-- The signed kernel on the integer differences of true prime pairs. -/
noncomputable def tightDifferenceKernel (n : ℕ) (A : ℕ → Finset ℕ) (h : ℤ) : ℝ :=
  2 * ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q * tightDifferenceRow n q (A q) h

private theorem tightDifferenceRow_neg (n q : ℕ) (S : Finset ℕ) (h : ℤ) :
    tightDifferenceRow n q S (-h) = tightDifferenceRow n q S h := by
  by_cases hq : q = 0
  · simp only [tightDifferenceRow, dite_eq_left hq]
  let : NeZero q := ⟨hq⟩
  simp only [tightDifferenceRow, dite_eq_right hq, real_signedPrimitiveLag_neg]

private theorem tightDifferenceRow_zero {n q : ℕ} (hq : 0 < q) (S : Finset ℕ)
    (hS : S ⊆ reducedNumerators q) : tightDifferenceRow n q S 0 = 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  simp only [tightDifferenceRow, dite_eq_right hq.ne']
  let w := staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2) q S
  have hW : ∑ a ∈ reducedNumerators q, w a = 0 := staticLongHighConductorWeight_sum hq hS
  have hz := signedPrimitiveLag_eq_zero (q := q) (reducedNumerators q)
    (fun a ha => (mem_filter.mp ha).2) w hW 0 (by simp)
  change (signedPrimitiveLag (q := q) (reducedNumerators q) w 0).re = 0
  rw [hz, Complex.zero_re]

/-- Orthogonality removes each row whose modulus and lag share a large gcd. -/
theorem tightDifferenceRow_eq_zero_of_gcd_ge {n q : ℕ} {S : Finset ℕ} {h : ℤ}
    (hS : S ⊆ reducedNumerators q) (hg : (conductorLogScale n)^136 ≤ q.gcd h.natAbs) :
    tightDifferenceRow n q S h = 0 := by
  by_cases hq : q = 0
  · simp only [tightDifferenceRow, dite_eq_left hq]
  let : NeZero q := ⟨hq⟩
  let K := tightConductorRowCutoff (conductorLogScale n) q
  have hT : 0 < conductorLogScale n := by unfold conductorLogScale; omega
  have hK : staticLagAdditiveConductor q h ≤ K := by
    apply le_of_not_gt
    intro hf
    exact (not_lt_of_ge hg) ((tight_conductor_cutoff_lt_lag_iff hT (NeZero.pos q) h).mp hf)
  have hRoot : (↑(K^2 : ℕ) : ℝ)^(1/2 : ℝ) = K := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) K)]
    norm_num
  have hLe : (staticLagAdditiveConductor q h : ℝ) ≤ (↑(K^2 : ℕ) : ℝ)^(1/2 : ℝ) := by
    rw [hRoot]
    exact_mod_cast hK
  simp only [tightDifferenceRow, dite_eq_right hq]
  change (signedPrimitiveLag (q := q) (reducedNumerators q)
    (staticLongHighConductorWeight (K^2) q S) h).re = 0
  rw [signedPrimitiveLag_staticLongHighConductor_eq_zero S hS h hLe, Complex.zero_re]

private theorem tight_row_energy_eq_signed_differences {n q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, staticLongHighConductorWeight
      ((tightConductorRowCutoff (conductorLogScale n) q)^2) q S a *
      ‖frozenCubePrimeLogSeries n ((a : ℝ)/q)‖^2) =
    ∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ cubeRetainedPrimes n,
      (Real.log (p:ℝ)*Real.log (l:ℝ)) * tightDifferenceRow n q S ((p:ℤ)-l) := by
  rw [tight_weighted_energy_eq_gcd_filtered_pairs S hS]
  simp only [Complex.re_sum, sum_filter]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  by_cases hg : q.gcd (((p:ℤ)-l).natAbs) < (conductorLogScale n)^136
  · simp only [ite_eq_left hg, tightDifferenceRow, dite_eq_right (NeZero.ne q),
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, sub_zero]
  · rw [tightDifferenceRow_eq_zero_of_gcd_ge hS (Nat.le_of_not_gt hg)]
    simp only [ite_eq_right hg, Complex.zero_re, mul_zero]

/-- The sharper remainder is the pairing of the signed kernel with the retained
prime-pair mass at each positive difference. -/
theorem tightGuardedCofactorRemainder_eq_positive_differences (n : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q) :
    tightGuardedCofactorRemainder n A =
      ∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h * tightDifferenceKernel n A h := by
  unfold tightGuardedCofactorRemainder
  calc
    _ = ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        (2*∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h * tightDifferenceRow n q (A q) h) := by
      apply sum_congr rfl
      intro q hq
      have hp := (regularLongDenominator_bounds hq).1
      let : NeZero q := ⟨hp.ne'⟩
      rw [tight_row_energy_eq_signed_differences _ (hA q hq)]
      exact congrArg (fun x : ℝ => staticDirichletWidth n q * x)
        (sum_retained_pairs_eq_twice_positive n _ (tightDifferenceRow_neg n q (A q))
          (tightDifferenceRow_zero hp _ (hA q hq)))
    _ = _ := by
      simp only [tightDifferenceKernel, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro q _
      ring

private theorem abs_staticPrimitiveWeight_le_one {q : ℕ} (hq : 0 < q) {S : Finset ℕ}
    (hS : S ⊆ reducedNumerators q) (a : ℕ) : |staticPrimitiveWeight q S a| ≤ 1 := by
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hCard : S.card ≤ q.totient := (card_le_card hS).trans_eq (reducedNumerators_card q)
  have hθ₀ : 0 ≤ staticPrimitiveRatio q S := by unfold staticPrimitiveRatio; positivity
  have hθ₁ : staticPrimitiveRatio q S ≤ 1 := by
    unfold staticPrimitiveRatio
    apply (div_le_iff₀ hφ).mpr
    rw [one_mul]
    exact_mod_cast hCard
  unfold staticPrimitiveWeight
  rw [abs_le]
  split <;> constructor <;> linarith only [hθ₀, hθ₁]

private theorem abs_tightDifferenceRow_le {n q : ℕ} (hq : 0 < q) (S : Finset ℕ) (h : ℤ)
    (hW : ∀ a ∈ reducedNumerators q,
      |staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
        q S a| ≤ 2) :
    |tightDifferenceRow n q S h| ≤ 2 * q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [tightDifferenceRow, dite_eq_right hq.ne']
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold signedPrimitiveLag
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ _a ∈ reducedNumerators q, (2:ℝ) := sum_le_sum hW
    _ = _ := by rw [sum_const, nsmul_eq_mul, reducedNumerators_card, mul_comm]

/-- Each long row contributes width times its primitive cardinality to a
total of at most two. -/
theorem regularLongDenominators_width_totient_sum_le (n : ℕ) :
    ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q * (q.totient:ℝ) ≤ 2 := by
  let G := regularLongDenominators n
  have hSub : G ⊆ Ioc 0 n := fun q hq => mem_Ioc.mpr (regularLongDenominator_bounds hq)
  have hCard : (G.card:ℝ) ≤ n := by
    have h := card_le_card hSub
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact_mod_cast h
  have hN : 0 < (n:ℝ)+1 := by positivity
  calc
    _ ≤ ∑ q ∈ G, 2/((n:ℝ)+1) := by
      apply sum_le_sum
      intro q hq
      have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr (regularLongDenominator_bounds hq).1
      calc
        _ ≤ staticDirichletWidth n q * (q:ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q))
            (by unfold staticDirichletWidth; positivity)
        _ = _ := by unfold staticDirichletWidth; field_simp [hqR.ne']
    _ = (G.card:ℝ) * (2/((n:ℝ)+1)) := by simp
    _ ≤ ((n:ℝ)+1) * (2/((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (hCard.trans (by linarith)) (by positivity)
    _ = 2 := by field_simp [hN.ne']

/-- The kernel is uniformly bounded for every signed lag and every allowed
selection in the regular rows. -/
theorem eventually_abs_tightDifferenceKernel_le :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q) →
      (∀ q ∈ regularLongDenominators n, ∀ a ∈ A q,
        (length n:ℝ)/2-2 < packet (length n) ((a:ℝ)/q)) →
      ∀ h : ℤ, |tightDifferenceKernel n A h| ≤ 8 := by
  filter_upwards [eventually_tight_short_conductor_weight_le,
    conductorLogScale_tendsto.eventually_ge_atTop tightGridConstant] with n hSmall hGrow
  intro A hA hPeak h
  let T := conductorLogScale n
  have hT : (1:ℝ) ≤ T := by
    exact_mod_cast (show 1 ≤ conductorLogScale n by unfold conductorLogScale; omega)
  have hPow : (T:ℝ) ≤ (T:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ 4)
  have hSmallOne : tightGridConstant/(T:ℝ)^4 ≤ 1 := by
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hT) 4)).mpr
    rw [one_mul]
    exact hGrow.trans hPow
  have hTerm (q : ℕ) (hq : q ∈ regularLongDenominators n) :
      |staticDirichletWidth n q * tightDifferenceRow n q (A q) h| ≤
        2 * (staticDirichletWidth n q * (q.totient:ℝ)) := by
    have hQ := regularLongDenominator_bounds hq
    let : NeZero q := ⟨hQ.1.ne'⟩
    have hW (a : ℕ) (_ : a ∈ reducedNumerators q) :
        |staticLongHighConductorWeight ((tightConductorRowCutoff T q)^2) q (A q) a| ≤ 2 := by
      unfold staticLongHighConductorWeight
      have hOne := (hSmall q hQ.2 (mem_filter.mp hq).2 (A q) (hPeak q hq) a).trans hSmallOne
      exact (abs_sub _ _).trans ((add_le_add (abs_staticPrimitiveWeight_le_one hQ.1 (hA q hq) a)
        hOne).trans_eq (by norm_num))
    have hWidth : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
    rw [abs_mul, abs_of_nonneg hWidth, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (abs_tightDifferenceRow_le hQ.1 (A q) h hW) hWidth
  rw [tightDifferenceKernel, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ∑ q ∈ regularLongDenominators n,
        |staticDirichletWidth n q * tightDifferenceRow n q (A q) h| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 2 * ∑ q ∈ regularLongDenominators n, 2*(staticDirichletWidth n q * (q.totient:ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hTerm) (by positivity)
    _ = 4 * (∑ q ∈ regularLongDenominators n, staticDirichletWidth n q * (q.totient:ℝ)) := by
      rw [← mul_sum]
      ring
    _ ≤ 8 := by linarith only [regularLongDenominators_width_totient_sum_le n]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.tightDifferenceRow_eq_zero_of_gcd_ge
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightGuardedCofactorRemainder_eq_positive_differences
#print axioms Goldbach.PrivateResearch.FrozenFarey.regularLongDenominators_width_totient_sum_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_abs_tightDifferenceKernel_le
