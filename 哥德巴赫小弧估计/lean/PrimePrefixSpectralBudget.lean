import RectangularPrimePairCriterion
import FejerMomentAbsoluteMass

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

noncomputable def mediumPairing (n : ℕ) (J : Finset ℕ) (A : ℤ → ℂ) : ℝ :=
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  ∑ h ∈ mediumEvenPrimeShifts n, (1-plateauLagWeight (packetBandRadius n/2) h) *
    (intervalWeightFourierMoment w h * A h).re

theorem mediumPairing_sub (n : ℕ) (J : Finset ℕ) (A B : ℤ → ℂ) :
    mediumPairing n J (fun h => A h-B h) = mediumPairing n J A - mediumPairing n J B := by
  simp only [mediumPairing,mul_sub,Complex.sub_re,sum_sub_distrib]

theorem mediumPairing_real_mul (n : ℕ) (J : Finset ℕ) (c : ℝ) (A : ℤ → ℂ) :
    mediumPairing n J (fun h => (c:ℂ)*A h) = c * mediumPairing n J A := by
  unfold mediumPairing
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [mul_left_comm _ (c:ℂ),Complex.re_ofReal_mul,mul_left_comm]

theorem bounded_fejer_integral_le_coeff {M : ℕ} (hM : 0 < M) (J : Finset ℕ) (hJ : J ⊆ range M)
    (S : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖residualPolynomial S c t‖^2) ≤
      ∑ k ∈ S, ‖c k‖^2 := by
  let F (t : ℝ) := ‖residualPolynomial S c t‖^2
  have hc : Continuous F := by simp only [F,residualPolynomial_eq_sum]; fun_prop
  calc
    _ ≤ ∫ t in (0:ℝ)..1, F t := by
      apply intervalIntegral.integral_mono_on zero_le_one (((fejer_weight_continuous M J).mul hc).intervalIntegrable ..)
        (hc.intervalIntegrable ..)
      intro t _
      exact (mul_le_mul_of_nonneg_right ((fejer_weight_between_zero_and_grid hM J t).2.trans
        (normalizedFejer_grid_partial_nonneg_le_one hM J hJ t).2) (sq_nonneg _)).trans_eq (one_mul _)
    _ = _ := by simp_rw [F,residualPolynomial_eq_sum,finite_polynomial_parseval]

/-- The complete high-pass, even-shift pairing of an odd-prime prefix
costs at most twice its own Parseval energy, uniformly in the mesh scale. -/
theorem abs_mediumPairing_oddPrime_prefix_le {n : ℕ} (X : ℕ) (J : Finset ℕ)
    (hJ : J ⊆ range (packetFejerMesh n)) (hr : 0 < packetBandRadius n/2) :
    |mediumPairing n J (fun h => (oddPrimeLogShift X h:ℂ))| ≤ 2*oddPrimeLogShift X 0 := by
  let M := packetFejerMesh n
  let r := packetBandRadius n/2
  let w := shiftedFejerPowerSum M J 64
  let c := oddPrimeWindowCoeff X
  have hM : 0 < M := packetFejerMesh_pos n
  have h0 t : 0 ≤ w t := (fejer_weight_between_zero_and_grid hM J t).1
  have hCoeff : (∑ k ∈ range (X+1), ‖c k‖^2) = oddPrimeLogShift X 0 := by
    rw [oddPrimeLogShift_zero,oddPrimeIndices,sum_filter]
    apply sum_congr rfl
    intro k hk
    by_cases hp : k.Prime ∧ k ≠ 2
    · have hm := mem_oddPrimeIndices.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hk),hp⟩
      rw [ite_eq_left hp]
      simp only [c,oddPrimeWindowCoeff,hm,ite_true,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · have hm : k ∉ oddPrimeIndices X := fun h => hp (mem_filter.mp h).2
      simp [c,oddPrimeWindowCoeff,hm,hp]
  have tri (R : ℕ) (hR : 0 < R) := triangularWeightedGram_nonneg_and_le X R hR w
    (fejer_weight_continuous M J) h0 c (δ:=1) (fun S d _ => by
      simpa only [one_mul] using bounded_fejer_integral_le_coeff hM J hJ S d)
  have t1 := tri r hr
  have t2 := tri (2*r) (by omega)
  simp only [one_mul,hCoeff] at t1 t2
  let V := ∫ t in (0:ℝ)..1, w t * ‖oddPrimeLogSeries X t‖^2
  have hv0 : 0 ≤ V := intervalIntegral.integral_nonneg zero_le_one (fun t _ => mul_nonneg (h0 t) (sq_nonneg _))
  have hv : V ≤ oddPrimeLogShift X 0 := by
    rw [oddPrimeLogShift_zero]
    simpa only [V,w,oddPrimeLogSeries,oddPrimeIndices,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      bounded_fejer_integral_le_coeff hM J hJ (oddPrimeIndices X) (fun k => (Real.log (k:ℝ):ℂ))
  have heq : V = 2*triangularGramSum X (2*r) (weightedGramEntry w c) -
      triangularGramSum X r (weightedGramEntry w c) + mediumPairing n J (fun h => (oddPrimeLogShift X h:ℂ)) := by
    have h := oddPrimeFejerEnergy_eq_plateau_add_even_tail X r M J hr
    dsimp only at h
    rw [plateauGramSum_eq] at h
    convert h using 2
    unfold oddPrimeFejerPlateauTail mediumPairing
    apply sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [mediumEvenPrimeShifts,evenFejerShifts,mem_filter,M,r,and_assoc,and_left_comm,and_comm]
  exact abs_le.mpr ⟨by linarith only [heq,hv0,t1.1,t2.2],by linarith only [heq,hv,t1.2,t2.1]⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.abs_mediumPairing_oddPrime_prefix_le
