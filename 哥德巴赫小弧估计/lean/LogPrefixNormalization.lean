import RectangularPrefixSpectralBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

noncomputable def lateRectangularPairError (n X : ℕ) (J : Finset ℕ) : ℝ :=
  mediumPairing n J (fun h => (rectangularMangoldtIntervalShift X n h.natAbs:ℂ) -
    ((n:ℂ)-(X:ℂ))*infiniteMangoldtCorrelation h)

/-- Rescaling the full centered correlation cancels the model exactly.
Only the true prefix count and a fraction of the full count are charged. -/
theorem scaled_rectangularPairError_eq {n X : ℕ} (hn : 0 < n) (hX : X ≤ n) (J : Finset ℕ) :
    (1-(X:ℝ)/(n:ℝ))*rectangularWeightedPrimePairError n J = lateRectangularPairError n X J +
      rawRectangularPairing n X J - ((X:ℝ)/(n:ℝ))*rawRectangularPairing n n J := by
  let Z := infiniteMangoldtCorrelation
  let P := mediumPairing n J Z
  have hFull : rectangularWeightedPrimePairError n J = rawRectangularPairing n n J - (n:ℝ)*P := by
    change mediumPairing n J (fun h => (rectangularMangoldtShift n h.natAbs:ℂ) - (((n:ℝ):ℂ)*Z h)) = _
    rw [mediumPairing_sub,mediumPairing_real_mul]
    rfl
  have hInterval : (fun h : ℤ => (rectangularMangoldtIntervalShift X n h.natAbs:ℂ)) =
      fun h : ℤ => (rectangularMangoldtShift n h.natAbs:ℂ)-(rectangularMangoldtShift X h.natAbs:ℂ) := by
    funext h
    rw [rectangularMangoldtShift_eq_prefix_add_interval hX]
    push_cast
    ring
  have hLate : lateRectangularPairError n X J = rawRectangularPairing n n J -
      rawRectangularPairing n X J - ((n:ℝ)-(X:ℝ))*P := by
    unfold lateRectangularPairError
    rw [mediumPairing_sub,hInterval,mediumPairing_sub]
    have hC : ((n:ℂ)-(X:ℂ)) = (((n:ℝ)-(X:ℝ):ℝ):ℂ) := by push_cast; rfl
    rw [hC,mediumPairing_real_mul]
    rfl
  rw [hFull,hLate]
  have hnR : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hnR]
  <;> ring

/-- All base indices below an inverse logarithmic fraction of n may be
discarded together. The original grid and the classical main term survive. -/
theorem eventually_log_prefix_pair_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (X : ℕ), J ⊆ range (packetFejerMesh n) →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      (n:ℝ)^(13/25:ℝ) ≤ (X:ℝ) → (X:ℝ) ≤ (n:ℝ)/(1+Real.log n)^6 →
      (1-(X:ℝ)/(n:ℝ))*rectangularWeightedPrimePairError n J ≤
        ε*n/(1+Real.log n)^2 + lateRectangularPairError n X J := by
  have hLgrow := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (16/ε)
  filter_upwards [eventually_abs_rawRectangularPairing_le (ε:=ε/4) (by positivity),hLgrow,
    eventually_ge_atTop (1:ℕ)] with n hRaw hGrow hn J X hJ hMean hLo hHi
  let x : ℝ := n
  let u : ℝ := X
  let L : ℝ := 1+Real.log n
  let c : ℝ := u/x
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx := zero_lt_one.trans_le hx1
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hL := zero_lt_one.trans_le hL1
  have hu1 : 1 ≤ u := (Real.one_le_rpow hx1 (by norm_num)).trans hLo
  have hUX : u ≤ x := hHi.trans (div_le_self hx.le (one_le_pow₀ hL1))
  have hX : X ≤ n := Nat.cast_le.mp hUX
  have hc : 0 ≤ c := div_nonneg (zero_le_one.trans hu1) hx.le
  have hc1 : c ≤ 1 := (div_le_one hx).mpr hUX
  have hcx : c*x=u := div_mul_cancel₀ _ hx.ne'
  have hnLo : x^(13/25:ℝ) ≤ x := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (13/25:ℝ) ≤ 1))
  have hSmall := (abs_le.mp (hRaw J X hJ hMean hX hLo)).2
  have hLarge := (abs_le.mp (hRaw J n hJ hMean le_rfl hnLo)).1
  let η := (ε/4)*x/L^2
  change rawRectangularPairing n X J ≤ 2*(u+1)*L^2+η at hSmall
  change -(2*(x+1)*L^2+η) ≤ rawRectangularPairing n n J at hLarge
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hUp : 2*(u+1)*L^2 ≤ 4*u*L^2 := mul_le_mul_of_nonneg_right (by linarith only [hu1]) (sq_nonneg _)
  have hDown : c*(2*(x+1)*L^2) ≤ 4*u*L^2 := calc
    _ ≤ c*(4*x*L^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hx1]) (sq_nonneg _)) hc
    _ = _ := by rw [← hcx]; ring
  have hPow : 8*u*L^2 ≤ (ε/2)*x/L^2 := by
    have h₁ : 16 ≤ ε*L^2 := by
      have hb := (div_le_iff₀ hε).mp (show 16/ε ≤ Real.log n from hGrow)
      have hLsq : Real.log n ≤ L^2 := by dsimp only [L]; nlinarith only [sq_nonneg (Real.log n),Real.log_natCast_nonneg n]
      linarith only [hb,mul_le_mul_of_nonneg_left hLsq hε.le]
    have H : u*L^6 ≤ x := (le_div_iff₀ (pow_pos hL 6)).mp hHi
    apply (le_div_iff₀ (pow_pos hL 2)).mpr
    have hScale := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ u*L^4 by positivity)
    have hN := mul_le_mul_of_nonneg_left H hε.le
    nlinarith only [hScale,hN]
  rw [scaled_rectangularPairError_eq hn hX J]
  change lateRectangularPairError n X J + rawRectangularPairing n X J - c * rawRectangularPairing n n J ≤ _
  have hScaled := mul_le_mul_of_nonneg_left hLarge hc
  have hηc := mul_le_mul_of_nonneg_right hc1 hη
  rw [mul_neg,mul_add] at hScaled
  have hPay : 2*η + (ε/2)*x/L^2 = ε*n/(1+Real.log n)^2 := by dsimp only [η,x,L]; ring
  linarith only [hSmall,hScaled,hUp,hDown,hPow,hηc,hPay]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.scaled_rectangularPairError_eq
#print axioms Goldbach.PrivateResearch.eventually_log_prefix_pair_le
