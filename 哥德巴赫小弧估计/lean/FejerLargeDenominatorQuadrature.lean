import FejerRationalModelCancellation
import CardinalFejerGrid

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem integer_phase_add_time (h : ℤ) (u v : ℝ) :
    integerFourierPhase h (u+v) = integerFourierPhase h u * integerFourierPhase h v := by
  unfold integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every translated full grid of denominator exceeding the bandwidth
samples the weight with its exact continuous mean. -/
theorem fejer_full_grid_mean_exact {M q : ℕ} (hM : 0 < M) (hq : 0 < q)
    (hBand : 64*((M:ℤ)-1) < (q:ℤ)) (J : Finset ℕ) (x : ℝ) :
    (∑ a ∈ range q, shiftedFejerPowerSum M J 64 (x+(a:ℝ)/q)) =
      (q:ℝ) * (∫ t in (0:ℝ)..1, shiftedFejerPowerSum M J 64 t) := by
  let w := shiftedFejerPowerSum M J 64
  let B : ℤ := 64*((M:ℤ)-1)
  let T := Icc (-B) B
  have hB : 0 ≤ B := by dsimp [B]; omega
  have hz : (0:ℤ) ∈ T := mem_Icc.mpr ⟨by omega,hB⟩
  have hSum (h : ℤ) (hh : h ∈ T) (hne : h ≠ 0) :
      (∑ a ∈ range q, integerFourierPhase (-h) ((a:ℝ)/q)) = 0 := by
    rw [sum_grid_integerFourierPhase q hq]
    apply ite_eq_right
    intro hc
    have hDvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (-h) q).mp hc
    have hab := Int.le_abs_of_dvd (neg_ne_zero.mpr hne) hDvd
    rw [abs_neg] at hab
    exact (not_le_of_gt ((abs_le.mpr (mem_Icc.mp hh)).trans_lt hBand)) hab
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ a ∈ range q, ∑ h ∈ T,
        intervalWeightFourierMoment w h * integerFourierPhase (-h) (x+(a:ℝ)/q) := by
      exact sum_congr rfl (fun a _ => (fejerPow64_weight_fourier_inversion M J _).symm)
    _ = ∑ h ∈ T, (intervalWeightFourierMoment w h * integerFourierPhase (-h) x) *
        ∑ a ∈ range q, integerFourierPhase (-h) ((a:ℝ)/q) := by
      rw [sum_comm]
      simp only [Finset.mul_sum,integer_phase_add_time,mul_assoc]
    _ = _ := by
      rw [sum_eq_single_of_mem 0 hz (fun h hh hne => by rw [hSum h hh hne,mul_zero])]
      simp only [neg_zero,integerFourierPhase,Int.cast_zero,mul_zero,zero_mul,Complex.ofReal_zero,
        Complex.exp_zero,mul_one,sum_const,card_range,nsmul_eq_mul,intervalWeightFourierMoment_zero,
        intervalIntegral.integral_ofReal]
      rw [mul_comm]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.fejer_full_grid_mean_exact
