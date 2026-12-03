import FejerTriangularModelBudget
import FejerMiddleLagRange

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- An arbitrary subset of the bandwidth can absorb a uniform approximation
to its singular-series coefficient with exponent better than two fifths.
The overlap n-|h| and the complete number of possible shifts are included. -/
theorem eventually_fejer_supported_model_perturbation_le {K δ ε : ℝ}
    (hK : 0 < K) (hδ : 2/5 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (S : Finset ℤ) (E : ℤ → ℂ),
      let M := packetFejerMesh n
      let B : ℤ := 64*((M:ℤ)-1)
      let w := shiftedFejerPowerSum M J 64
      (∫ t in (0:ℝ)..1, w t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      S ⊆ Icc (-B) B → (∀ h ∈ S, ‖E h‖ ≤ K*(n:ℝ)^(-δ)) →
      (∑ h ∈ S, ‖((n:ℂ)-(↑|h|:ℂ)) * (intervalWeightFourierMoment w h * E h)‖) ≤
        ε*n/(1+Real.log n)^2 := by
  have hPow := eventually_const_rpow_le_log_budget (K := 6*K) (β := 7/5-δ)
    (by positivity) (by linarith only [hδ]) hε
  filter_upwards [eventually_packetFejer_bandwidth_le_rpow,eventually_ge_atTop (1:ℕ),hPow]
    with n hB hn hPay
  intro J S E M B w hMean hS hE
  let x : ℝ := n
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx := zero_lt_one.trans_le hx1
  have hB0 : 0 ≤ B := by have hm := packetFejerMesh_pos n; dsimp [B,M]; omega
  have hBr : (B:ℝ) ≤ x^(13/25:ℝ) := by simpa [B,M,x] using hB
  have hBx : B ≤ (n:ℤ) := by
    have h := hBr.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (13/25:ℝ)≤1))
    rw [Real.rpow_one] at h
    change (B:ℝ) ≤ (n:ℝ) at h
    exact_mod_cast h
  have hCountInt := Int.card_Icc_of_le (-B) B (by omega)
  have hCount : ((Icc (-B) B).card:ℝ) = (B:ℝ)+1-(-(B:ℝ)) := by exact_mod_cast hCountInt
  have hc : (S.card:ℝ) ≤ 3*x^(13/25:ℝ) := by
    have h := (Nat.cast_le.mpr (card_le_card hS) : (S.card:ℝ) ≤ ((Icc (-B) B).card:ℝ))
    have h1 := Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤13/25)
    linarith only [h,hCount,hBr,h1]
  have hTerm (h : ℤ) (hh : h ∈ S) :
      ‖((n:ℂ)-(↑|h|:ℂ))*(intervalWeightFourierMoment w h*E h)‖ ≤
        x*((2*x^(-(3/25):ℝ))*(K*x^(-δ))) := by
    have hAbs := (abs_le.mpr (mem_Icc.mp (hS hh))).trans hBx
    have hOverlap : ‖(n:ℂ)-(↑|h|:ℂ)‖ ≤ x := by
      have ha : (↑|h|:ℝ) ≤ (n:ℝ) := by exact_mod_cast hAbs
      rw [← Complex.ofReal_natCast,← Complex.ofReal_intCast,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ha)]
      exact sub_le_self _ (by exact_mod_cast abs_nonneg h)
    have hm := (norm_intervalWeightFourierMoment_le_mean (w := w)
      (fun _ => Finset.sum_nonneg fun _ _ => pow_nonneg (normalizedFejer_nonneg _ _) 64) h).trans hMean
    simp only [norm_mul]
    exact mul_le_mul hOverlap (mul_le_mul hm (hE h hh) (norm_nonneg _) (by positivity))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hx.le
  calc
    _ ≤ ∑ _h ∈ S, x*((2*x^(-(3/25):ℝ))*(K*x^(-δ))) := sum_le_sum hTerm
    _ = (S.card:ℝ)*(x*((2*x^(-(3/25):ℝ))*(K*x^(-δ)))) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (3*x^(13/25:ℝ))*(x*((2*x^(-(3/25):ℝ))*(K*x^(-δ)))) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 6*K*(x^(13/25:ℝ)*(x*x^(-(3/25):ℝ))*x^(-δ)) := by ring
    _ = (6*K)*x^(7/5-δ) := by
      conv_lhs => pattern x*x^(-(3/25):ℝ); lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
      congr 2
      ring
    _ ≤ _ := hPay

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_fejer_supported_model_perturbation_le
