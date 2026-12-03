import GuardedCofactorTarget

open Filter Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The true, sharply truncated positive-lag prime correlation. -/
noncomputable def retainedPrimeDifferenceMass (n h : ℕ) : ℝ :=
  ∑ p ∈ cubeRetainedPrimes n, if p+h ∈ cubeRetainedPrimes n then
    Real.log (p:ℝ)*Real.log ((p+h:ℕ):ℝ) else 0

/-- The signed Fourier coefficient after both row projections. -/
noncomputable def guardedDifferenceRow (n q : ℕ) (S : Finset ℕ) (h : ℤ) : ℝ :=
  if hq : q=0 then 0 else
    letI : NeZero q := ⟨hq⟩
    if q.gcd h.natAbs < (conductorLogScale n)^480012 then
      (signedPrimitiveLag (q := q) (reducedNumerators q)
        (staticLongHighConductorWeight ((conductorRowCutoff (conductorLogScale n) q)^2) q S) h).re
    else 0

noncomputable def guardedDifferenceKernel (n : ℕ) (A : ℕ → Finset ℕ) (h : ℕ) : ℝ :=
  2*∑ q ∈ regularLongDenominators n, staticDirichletWidth n q * guardedDifferenceRow n q (A q) h

theorem real_signedPrimitiveLag_neg {q : ℕ} [NeZero q] (A : Finset ℕ)
    (w : ℕ → ℝ) (h : ℤ) :
    (signedPrimitiveLag (q := q) A w (-h)).re = (signedPrimitiveLag (q := q) A w h).re := by
  simp only [signedPrimitiveLag,Complex.re_sum,Int.cast_neg,mul_neg,
    AddChar.map_neg_eq_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.conj_re]

private theorem guardedDifferenceRow_neg (n q : ℕ) (S : Finset ℕ) (h : ℤ) :
    guardedDifferenceRow n q S (-h) = guardedDifferenceRow n q S h := by
  by_cases hq : q=0
  · simp only [guardedDifferenceRow,dite_eq_left hq]
  let : NeZero q := ⟨hq⟩
  simp only [guardedDifferenceRow,dite_eq_right hq,Int.natAbs_neg]
  rw [real_signedPrimitiveLag_neg]

private theorem guardedDifferenceRow_zero {n q : ℕ} (hq : 0<q) (S : Finset ℕ)
    (hS : S ⊆ reducedNumerators q) : guardedDifferenceRow n q S 0 = 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  simp only [guardedDifferenceRow,dite_eq_right hq.ne']
  let w := staticLongHighConductorWeight ((conductorRowCutoff (conductorLogScale n) q)^2) q S
  have hW : ∑ a ∈ reducedNumerators q, w a = 0 := staticLongHighConductorWeight_sum hq hS
  have hz := signedPrimitiveLag_eq_zero (q := q) (reducedNumerators q)
    (fun a ha => (mem_filter.mp ha).2) w hW 0 (by simp)
  dsimp only [w] at hz
  rw [hz,Complex.zero_re]; simp only [ite_self]

private theorem row_energy_eq_all_signed_differences {n q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, staticLongHighConductorWeight
      ((conductorRowCutoff (conductorLogScale n) q)^2) q S a *
      ‖frozenCubePrimeLogSeries n ((a:ℝ)/q)‖^2) =
    ∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ cubeRetainedPrimes n,
      (Real.log (p:ℝ)*Real.log (l:ℝ))*guardedDifferenceRow n q S ((p:ℤ)-l) := by
  classical
  rw [weighted_energy_eq_conductor_filtered_pairs _ S hS]
  have hT : 0<conductorLogScale n := by unfold conductorLogScale; omega
  simp only [Complex.re_sum,sum_filter]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  simp only [conductor_cutoff_lt_lag_iff_gcd_lt hT (NeZero.pos q),
    guardedDifferenceRow,dite_eq_right (NeZero.ne q)]
  split <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,add_zero,sub_zero,Complex.zero_re]

/-- Both orders contribute to the real part with the same sign. Only the
positive differences appear in the correlation on the right. -/
theorem sum_retained_pairs_eq_twice_positive (n : ℕ) (K : ℤ → ℝ)
    (hK : ∀ h, K (-h) = K h) (h0 : K 0 = 0) :
    (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ cubeRetainedPrimes n,
      Real.log (p:ℝ)*Real.log (l:ℝ)*K ((p:ℤ)-l)) =
    2*∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h * K h := by
  classical
  let I := cubeRetainedPrimes n
  let C (p l : ℕ) := if p<l then Real.log (p:ℝ)*Real.log (l:ℝ)*K ((l:ℤ)-p) else 0
  have hPair (p l : ℕ) : Real.log (p:ℝ)*Real.log (l:ℝ)*K ((p:ℤ)-l) = C p l+C l p := by
    rcases lt_trichotomy p l with hp | rfl | hl
    · simp only [C,ite_eq_left hp,ite_eq_right hp.not_gt,add_zero]
      rw [show (p:ℤ)-l = -((l:ℤ)-p) by ring,hK]
    · simp [C,h0]
    · simp only [C,ite_eq_left hl,ite_eq_right hl.not_gt,zero_add]
      rw [mul_comm (Real.log (p:ℝ)) (Real.log (l:ℝ))]
  have hSwap : (∑ p ∈ I, ∑ l ∈ I, C l p) = ∑ p ∈ I, ∑ l ∈ I, C p l := sum_comm
  have hReindex (p : ℕ) : (∑ l ∈ I, C p l) = ∑ h ∈ Icc 1 n,
      (if p+h ∈ I then Real.log (p:ℝ)*Real.log ((p+h:ℕ):ℝ) else 0)*K h := by
    unfold C
    simp only [ite_mul,zero_mul]
    rw [← sum_filter,← sum_filter]
    apply sum_nbij' (fun l : ℕ => l-p) (fun h : ℕ => p+h)
    · intro l hl
      obtain ⟨hlI,hpl⟩ := mem_filter.mp hl
      have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hlI).1)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simpa only [show p+(l-p)=l by omega] using hlI⟩
    · intro h hh
      obtain ⟨hi,hMem⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨hMem,by have := (mem_Icc.mp hi).1; omega⟩
    · intro l hl; have := (mem_filter.mp hl).2; omega
    · intro h hh; omega
    · intro l hl
      have hpl := (mem_filter.mp hl).2
      rw [show p+(l-p)=l by omega, Nat.cast_sub hpl.le]
  calc
    _ = (∑ p ∈ I, ∑ l ∈ I, C p l)+(∑ p ∈ I, ∑ l ∈ I, C l p) := by
      simp_rw [hPair,sum_add_distrib]; rfl
    _ = 2*(∑ p ∈ I, ∑ l ∈ I, C p l) := by rw [hSwap,two_mul]
    _ = _ := by
      congr 1
      simp_rw [hReindex]
      rw [sum_comm]
      simp only [retainedPrimeDifferenceMass,sum_mul,I]

/-- The remaining scalar is a signed pairing with the true prime-pair
counts at each positive lag, with the exact gcd test inside its coefficient. -/
theorem guardedCofactorRemainder_eq_positive_differences (n : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q) :
    guardedCofactorRemainder n A =
      ∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h * guardedDifferenceKernel n A h := by
  unfold guardedCofactorRemainder
  calc
    _ = ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        (2*∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h * guardedDifferenceRow n q (A q) h) := by
      apply sum_congr rfl
      intro q hq
      have hg := (mem_filter.mp hq).1
      have hp : 0<q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hg).1
      let : NeZero q := ⟨hp.ne'⟩
      rw [row_energy_eq_all_signed_differences _ (hA q hq)]
      rw [sum_retained_pairs_eq_twice_positive _ _ (guardedDifferenceRow_neg n q _) (guardedDifferenceRow_zero hp _ (hA q hq))]
    _ = _ := by
      simp only [guardedDifferenceKernel,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro q _
      ring

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.guardedCofactorRemainder_eq_positive_differences
