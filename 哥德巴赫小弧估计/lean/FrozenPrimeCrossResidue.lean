import FrozenPrimeRowConcentration

open Filter Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The signed part of the frozen prime energy contributed by pairs in
different residue classes modulo the dyadic projection modulus. -/
noncomputable def frozenPrimeCrossResidue (n j : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n,
    if ¬ (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs then
      Real.log (p : ℝ) * Real.log (q : ℝ) *
        Real.cos (2 * Real.pi * ((((p : ℤ) - (q : ℤ)).natAbs : ℝ) * t))
    else 0

private theorem cos_realDifference_eq_cos_natAbs (p q : ℕ) (t : ℝ) :
    Real.cos (2 * Real.pi * (((p : ℝ) - (q : ℝ)) * t)) =
      Real.cos (2 * Real.pi * ((((p : ℤ) - (q : ℤ)).natAbs : ℝ) * t)) := by
  let h := (p : ℤ) - (q : ℤ)
  have hR : (h : ℝ) = (p : ℝ) - (q : ℝ) := by simp [h]
  have habs : (h.natAbs : ℝ) = |(h : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs h)
  change Real.cos (2 * Real.pi * (((p : ℝ) - (q : ℝ)) * t)) =
    Real.cos (2 * Real.pi * ((h.natAbs : ℝ) * t))
  rw [← hR, habs]
  by_cases hs : (0 : ℝ) ≤ h
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos (le_of_not_ge hs)]
    rw [show 2 * Real.pi * (-(h : ℝ) * t) = -(2 * Real.pi * ((h : ℝ) * t)) by ring, Real.cos_neg]

-- The expansion is the private real_polynomial_energy_eq_pair proof from
-- DyadicPrimeEnergyProjection, reused here for the unprojected frozen spectrum.
private theorem unprojectedEnergy_eq_pair (S : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) :
    ‖residualPolynomial S (fun p => (c p : ℂ)) t‖ ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, c p * c q *
        Real.cos (2 * Real.pi * ((((p : ℤ) - (q : ℤ)).natAbs : ℝ) * t)) := by
  let a (p : ℕ) := (((2 * Real.pi * ((p : ℝ) * t) : ℝ) : ℂ) * Complex.I)
  let e (p : ℕ) := (c p : ℂ) * Complex.exp (a p)
  let b (p q : ℕ) := (((2 * Real.pi * (((p : ℝ) - (q : ℝ)) * t) : ℝ) : ℂ) * Complex.I)
  have hPair (p q : ℕ) : e p * conj (e q) = ((c p * c q : ℝ) : ℂ) * Complex.exp (b p q) := by
    have hConj : conj (a q) = -(a q) := by
      unfold a
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hArg : a p + -(a q) = b p q := by
      unfold a b
      push_cast
      ring
    unfold e
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hConj, Complex.ofReal_mul,
      mul_mul_mul_comm, ← Complex.exp_add, hArg]
  have hComp : ((‖residualPolynomial S (fun p => (c p : ℂ)) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, ((c p * c q : ℝ) : ℂ) * Complex.exp (b p q) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', residualPolynomial_eq_sum]
    change (∑ p ∈ S, e p) * conj (∑ p ∈ S, e p) = _
    rw [map_sum, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    exact sum_congr rfl (fun q _ => hPair p q)
  have h := congrArg Complex.re hComp
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul,
    b, Complex.exp_ofReal_mul_I_re, cos_realDifference_eq_cos_natAbs] at h
  exact h

theorem frozenPrimeEnergy_eq_crossResidue_add_trace (n j : ℕ) (t : ℝ) :
    ‖frozenPrimeSpectrum n t‖ ^ 2 = frozenPrimeCrossResidue n j t + frozenPrimeTrace n j t := by
  rw [frozenPrimeSpectrum, unprojectedEnergy_eq_pair, frozenPrimeCrossResidue,
    frozenPrimeTrace_eq_divisible_prime_pairs, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases h : (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs <;> simp [h]

private theorem frozenPrimeCrossResidue_continuous (n j : ℕ) :
    Continuous (frozenPrimeCrossResidue n j) := by
  unfold frozenPrimeCrossResidue
  refine continuous_finsetSum _ fun p _ => ?_
  refine continuous_finsetSum _ fun q _ => ?_
  by_cases h : (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs
  · simp only [ite_eq_right (not_not.mpr h)]
    exact continuous_const
  · simp only [ite_eq_left h]
    fun_prop

private theorem frozenPrimeTrace_continuous (n j : ℕ) : Continuous (frozenPrimeTrace n j) := by
  change Continuous (fun t => frozenPrimeTrace n j t)
  simp_rw [frozenPrimeTrace, shiftMean, frozenPrimeSpectrum, residualPolynomial_eq_sum]
  fun_prop

/-- Bounds the full energy on a measurable half-packet subset by the signed
cross-residue contribution and the dyadic projection budget. -/
theorem integral_frozenPrimeEnergy_le_crossResidue_add {D : Set ℝ} (hD : MeasurableSet D)
    (hDomain : D ⊆ Set.Icc 0 1) (n : ℕ) {k j : ℕ} (hj : j ≤ k) (hj0 : 0 < j)
    (hHalf : ∀ t ∈ D, (k : ℝ) / 2 < ImprovedPacketTail.packet k t)
    (hDepth : (k : ℝ) / 2 ≤ (j : ℝ))
    (hScale : 14 * (j : ℝ) * Real.log (1 + Real.log (n : ℝ)) ≤
      ((j : ℝ) - (k : ℝ) / 2) ^ 2) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
      (∫ t in D, frozenPrimeCrossResidue n j t) + (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 5 := by
  have hCross : IntegrableOn (frozenPrimeCrossResidue n j) D volume :=
    (frozenPrimeCrossResidue_continuous n j).continuousOn.integrableOn_Icc.mono_set hDomain
  have hTrace : IntegrableOn (frozenPrimeTrace n j) D volume :=
    (frozenPrimeTrace_continuous n j).continuousOn.integrableOn_Icc.mono_set hDomain
  simp_rw [frozenPrimeEnergy_eq_crossResidue_add_trace n j]
  rw [integral_add hCross hTrace]
  exact add_le_add_right (integral_frozenPrimeTrace_log_le hD hDomain n hj hj0 hHalf hDepth hScale) _

theorem eventually_integral_frozenPrimeEnergy_le_crossResidue_add :
    ∀ᶠ n : ℕ in atTop, ∀ D : Set ℝ, MeasurableSet D → D ⊆ Set.Icc 0 1 →
      (∀ t ∈ D, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∫ t in D, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
        (∫ t in D, frozenPrimeCrossResidue n (primeRowDepth n) t) +
          (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 5 := by
  filter_upwards [eventually_primeRowDepth_conditions] with n hn
  intro D hD hDomain hHalf
  exact integral_frozenPrimeEnergy_le_crossResidue_add hD hDomain n hn.1 hn.2.1
    hHalf hn.2.2.1 hn.2.2.2

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenPrimeEnergy_eq_crossResidue_add_trace
#print axioms Goldbach.PrivateResearch.integral_frozenPrimeEnergy_le_crossResidue_add
#print axioms Goldbach.PrivateResearch.eventually_integral_frozenPrimeEnergy_le_crossResidue_add
