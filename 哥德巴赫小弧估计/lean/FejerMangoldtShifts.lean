import FejerCompositeGram
import FejerRationalModelCancellation

open MeasureTheory Filter Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The sharp, unweighted-in-position correlation of the two actual
Mangoldt coefficients with difference h. -/
noncomputable def mangoldtShift (n : ℕ) (h : ℤ) : ℝ :=
  ∑ l ∈ range (n+1), ∑ k ∈ range (n+1),
    if (k:ℤ)-(l:ℤ)=h then ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt l else 0

theorem mangoldtShift_nat (n h : ℕ) :
    mangoldtShift n (h:ℤ) = ∑ l ∈ (range (n+1)).filter (fun l => l+h ≤ n),
      ArithmeticFunction.vonMangoldt (l+h) * ArithmeticFunction.vonMangoldt l := by
  simp only [mangoldtShift,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  have he (k : ℕ) : ((k:ℤ)-(l:ℤ)=(h:ℤ)) ↔ k=l+h := by omega
  simp only [he, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

theorem mangoldtShift_neg (n : ℕ) (h : ℤ) : mangoldtShift n (-h) = mangoldtShift n h := by
  unfold mangoldtShift
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have he : ((k:ℤ)-(l:ℤ) = -h) ↔ (l:ℤ)-(k:ℤ)=h := by omega
  simp only [he,mul_comm]

/-- The positive-phase moment pairs with the actual prime-power
autocorrelation at k-l on the whole finite bandwidth. -/
theorem integral_fejerPow64_mangoldt_eq_shift_pair (n M : ℕ) (J : Finset ℕ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64*((M:ℤ)-1)
    (∫ t in (0:ℝ)..1, w t *
      ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2) =
      (∑ h ∈ Finset.Icc (-B) B, intervalWeightFourierMoment w h * (mangoldtShift n h:ℂ)).re := by
  let w := shiftedFejerPowerSum M J 64
  let B : ℤ := 64*((M:ℤ)-1)
  let S := range (n+1)
  let c := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
  have hG := interval_weighted_fourier_energy_eq w (continuous_shiftedFejerPowerSum M J 64)
    S (fun k : ℕ => (k:ℤ)) c
  have hForm : (∫ t in (0:ℝ)..1, w t * ‖residualPolynomial S c t‖^2) =
      ∑ l ∈ S, ∑ k ∈ S, (c k * conj (c l) * intervalWeightFourierMoment w ((k:ℤ)-l)).re := by
    rw [Finset.sum_comm]
    simpa only [residualPolynomial_eq_sum, integerFourierPhase,Int.cast_natCast] using hG
  apply hForm.trans
  have hExpand (h : ℤ) : (mangoldtShift n h : ℂ) =
      ∑ l ∈ S, ∑ k ∈ S, if (k:ℤ)-(l:ℤ)=h then c k * conj (c l) else 0 := by
    simp only [S,c,mangoldtShift,Complex.ofReal_sum,apply_ite Complex.ofReal,
      Complex.ofReal_mul,Complex.ofReal_zero,Complex.conj_ofReal]
  simp_rw [hExpand, Finset.mul_sum]
  simp only [Complex.re_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Complex.re_sum]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq]
  change (c k * conj (c l) * intervalWeightFourierMoment w ((k:ℤ)-l)).re =
    (if (k:ℤ)-l ∈ Finset.Icc (-B) B then
      intervalWeightFourierMoment w ((k:ℤ)-l) * (c k * conj (c l)) else 0).re
  by_cases hh : ((k:ℤ)-l) ∈ Finset.Icc (-B) B
  · rw [ite_eq_left hh, mul_comm (c k * conj (c l))]
  · have hgt : B < |(k:ℤ)-l| := lt_of_not_ge (fun hl => hh (Finset.mem_Icc.mpr (abs_le.mp hl)))
    have hz : intervalWeightFourierMoment w ((k:ℤ)-l) = 0 :=
      integral_shiftedFejerPow64_mul_phase_eq_zero M J _ hgt
    rw [ite_eq_right hh,hz,mul_zero]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.mangoldtShift_nat
#print axioms Goldbach.PrivateResearch.mangoldtShift_neg
#print axioms Goldbach.PrivateResearch.integral_fejerPow64_mangoldt_eq_shift_pair
