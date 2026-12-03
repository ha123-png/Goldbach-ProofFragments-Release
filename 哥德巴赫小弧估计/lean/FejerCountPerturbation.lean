import FejerModelPerturbation

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Errors in the actual pair count are unscaled. With the packet mean
alone every exponent strictly below three fifths fits the logarithmic budget. -/
theorem eventually_fejer_supported_count_perturbation_le {K γ ε : ℝ}
    (hK : 0 < K) (hγ : γ < 3/5) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (S : Finset ℤ) (E : ℤ → ℂ),
      let M := packetFejerMesh n
      let B : ℤ := 64*((M:ℤ)-1)
      let w := shiftedFejerPowerSum M J 64
      (∫ t in (0:ℝ)..1, w t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      S ⊆ Icc (-B) B → (∀ h ∈ S, ‖E h‖ ≤ K*(n:ℝ)^γ) →
      (∑ h ∈ S, ‖intervalWeightFourierMoment w h * E h‖) ≤ ε*n/(1+Real.log n)^2 := by
  have hPow := eventually_const_rpow_le_log_budget (K := 6*K) (β := 2/5+γ)
    (by positivity) (by linarith only [hγ]) hε
  filter_upwards [eventually_packetFejer_bandwidth_le_rpow,eventually_ge_atTop (1:ℕ),hPow]
    with n hB hn hPay J S E M B w hMean hS hE
  let x : ℝ := n
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx := zero_lt_one.trans_le hx1
  have hB0 : 0 ≤ B := by have hm := packetFejerMesh_pos n; dsimp [B,M]; omega
  have hBr : (B:ℝ) ≤ x^(13/25:ℝ) := by simpa [B,M,x] using hB
  have hCountInt := Int.card_Icc_of_le (-B) B (by omega)
  have hCount : ((Icc (-B) B).card:ℝ) = (B:ℝ)+1-(-(B:ℝ)) := by exact_mod_cast hCountInt
  have hc : (S.card:ℝ) ≤ 3*x^(13/25:ℝ) := by
    have h := (Nat.cast_le.mpr (card_le_card hS) : (S.card:ℝ) ≤ ((Icc (-B) B).card:ℝ))
    have h1 := Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤13/25)
    linarith only [h,hCount,hBr,h1]
  have he (h : ℤ) (hh : h ∈ S) : ‖intervalWeightFourierMoment w h * E h‖ ≤
      (2*x^(-(3/25):ℝ))*(K*x^γ) := by
    rw [norm_mul]
    exact mul_le_mul ((norm_intervalWeightFourierMoment_le_mean (w := w)
      (fun _ => Finset.sum_nonneg fun _ _ => pow_nonneg (normalizedFejer_nonneg _ _) 64) h).trans hMean)
      (hE h hh) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ _h ∈ S, (2*x^(-(3/25):ℝ))*(K*x^γ) := sum_le_sum he
    _ = (S.card:ℝ)*((2*x^(-(3/25):ℝ))*(K*x^γ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (3*x^(13/25:ℝ))*((2*x^(-(3/25):ℝ))*(K*x^γ)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 6*K*((x^(13/25:ℝ)*x^(-(3/25):ℝ))*x^γ) := by ring
    _ = (6*K)*x^(2/5+γ) := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx]
      congr 2
      ring
    _ ≤ _ := hPay

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_fejer_supported_count_perturbation_le
