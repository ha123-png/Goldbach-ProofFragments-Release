import NearRootFejerSeparation
import NearRootRationalModel
import OddPrimeFejerPeakTransfer

open Filter Finset OAI.Problem337
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

theorem nearRoot_cross_fraction_distance {a s r : ℕ} {b : ℤ} {t H : ℝ}
    (hs : 0 < s) (hr : 0 < r) (ha : a.Coprime s) (hrs : r < s)
    (hH : 2*(r:ℝ) ≤ H) (ht : |t-(a:ℝ)/s| ≤ 1/((s:ℝ)*H)) :
    1/(2*((s:ℝ)*r)) ≤ RealPhase.integerDistance (t-(b:ℝ)/r) := by
  let z := round (t-(b:ℝ)/r)
  let c : ℤ := b+z*(r:ℤ)
  have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have hs0 : (0:ℝ)<s := Nat.cast_pos.mpr hs
  have hc : (c:ℝ)/r = (b:ℝ)/r+(z:ℝ) := by
    dsimp only [c]; push_cast; rw [add_div,mul_div_cancel_right₀ _ hr0.ne']
  have hD : RealPhase.integerDistance (t-(b:ℝ)/r) = |t-(c:ℝ)/r| := by
    rw [hc]; unfold RealPhase.integerDistance; congr 1; dsimp only [z]; ring
  have hA : 1/((s:ℝ)*H) ≤ 1/(2*((s:ℝ)*r)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hH hs0.le])
  have hGap := reduced_fraction_gap_of_lt_denominator hs hr ha hrs c
  have hTri := abs_sub_le ((a:ℝ)/s) t ((c:ℝ)/r)
  rw [abs_sub_comm ((a:ℝ)/s) t] at hTri
  have hHalf : 1/((s:ℝ)*r) = 2*(1/(2*((s:ℝ)*r))) := by ring
  rw [hHalf] at hGap
  rw [hD]
  linarith only [hGap,hTri,ht,hA]

theorem norm_cross_kernel_le {n s r : ℕ} (hs : 0 < s) (hr : 0 < r) {β : ℝ}
    (hβ : 1/(2*((s:ℝ)*r)) ≤ RealPhase.integerDistance β) :
    ‖sharpUnitExpSum n β‖ ≤ (s:ℝ)*r := by
  have hp : (0:ℝ) < (s:ℝ)*r := by positivity
  have hDist : 0 < RealPhase.integerDistance β := (by positivity : 0 < 1/(2*((s:ℝ)*r))).trans_le hβ
  have h := RealPhase.norm_sum_phase_le_envelope β (n+1)
  have he : sharpUnitExpSum n β = ∑ j ∈ range (n+1), RealPhase.phase ((j:ℝ)*β) := by
    unfold sharpUnitExpSum RealPhase.phase
    apply sum_congr rfl
    intro i _
    rw [mul_comm _ Complex.I]
  rw [he]
  apply h.trans
  unfold RealPhase.envelope
  rw [ite_eq_right hDist.ne']
  apply (min_le_right ..).trans
  apply (div_le_iff₀ (by positivity)).mpr
  have hb := (div_le_iff₀ (by positivity : 0 < 2*((s:ℝ)*r))).mp hβ
  linarith only [hb]

theorem norm_cross_small_denominator_model_le {n a s r : ℕ} {b : ℤ} {t H : ℝ}
    (hs : 0 < s) (hr : 0 < r) (ha : a.Coprime s) (hrs : r < s)
    (hH : 2*(r:ℝ) ≤ H) (ht : |t-(a:ℝ)/s| ≤ 1/((s:ℝ)*H)) :
    ‖nearRootRationalModel n r (t-(b:ℝ)/r)‖ ≤ (s:ℝ)*r.divisors.card := by
  have hK := norm_cross_kernel_le (n:=n) hs hr (nearRoot_cross_fraction_distance (b:=b) hs hr ha hrs hH ht)
  have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have hφ : (0:ℝ)<r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hMu : (|(ArithmeticFunction.moebius r : ℤ)|:ℝ) ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=r)
  have hRatio : 1/(r.totient:ℝ) ≤ (r.divisors.card:ℝ)/r := by
    apply (div_le_div_iff₀ hφ hr0).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast le_totient_mul_divisorCard hr
  rw [nearRootRationalModel,norm_mul,norm_div,Complex.norm_intCast,Complex.norm_natCast]
  calc
    _ ≤ ((r.divisors.card:ℝ)/r)*((s:ℝ)*r) := mul_le_mul
      ((div_le_div_of_nonneg_right hMu hφ.le).trans hRatio) hK (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- At a frequency admitting a near-root witness, every reduced center of
denominator ≤ √n has a small rational model, including the distant centers. -/
theorem eventually_nearRoot_all_reduced_models_small :
    ∀ᶠ n : ℕ in atTop, ∀ (a s : ℕ) (t : ℝ),
      0 < s → Real.sqrt n/(1+Real.log n)^8 ≤ (s:ℝ) → (s:ℝ) ≤ Real.sqrt n →
      a.Coprime s → |t-(a:ℝ)/s| ≤ 1/((s:ℝ)*Real.sqrt n) →
      ∀ (r : ℕ) (b : ℤ), 0 < r → (r:ℝ) ≤ Real.sqrt n →
        ‖nearRootRationalModel n r (t-(b:ℝ)/r)‖ ≤ (n:ℝ)^(53/100:ℝ) := by
  obtain ⟨C,_,hTau⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (ε:=1/100) (by norm_num)
  have hC := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [eventually_nearRootRationalModel_le,eventually_ge_atTop (1:ℕ),hC,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with n hNear hn hCn hLog a s t hs hLo hHi ha ht r b hr hrHi
  by_cases hLarge : Real.sqrt n/(1+Real.log n)^8 ≤ (r:ℝ)
  · exact hNear r hLarge hrHi _
  have hSmall := lt_of_not_ge hLarge
  have hrs : r < s := Nat.cast_lt.mp (hSmall.trans_le hLo)
  have hL : 2 ≤ (1+Real.log n)^8 := by
    have hx : (2:ℝ) ≤ 1+Real.log n := by linarith only [show 1 ≤ Real.log n from hLog]
    exact (by norm_num : (2:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) hx 8)
  have hH : 2*(r:ℝ) ≤ Real.sqrt n := (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg r)).trans
    ((mul_comm _ _).le.trans ((lt_div_iff₀ (by linarith only [hL])).mp hSmall).le)
  have hN : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 := zero_lt_one.trans_le hN
  have hrn : (r:ℝ) ≤ n := hrHi.trans (by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1/(2:ℝ)) ≤ 1))
  have hDiv : (r.divisors.card:ℝ) ≤ (n:ℝ)^(1/50:ℝ)*(n:ℝ)^(1/100:ℝ) :=
    (hTau r hr.ne').trans (mul_le_mul (show C ≤ (n:ℝ)^(1/50:ℝ) from hCn)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrn (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc
    _ ≤ (s:ℝ)*r.divisors.card := norm_cross_small_denominator_model_le hs hr ha hrs hH ht
    _ ≤ Real.sqrt n*((n:ℝ)^(1/50:ℝ)*(n:ℝ)^(1/100:ℝ)) :=
      mul_le_mul hHi hDiv (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_add hn0,← Real.rpow_add hn0]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_all_reduced_models_small
