import TightGuardedSingularSeries

open Filter Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch.FrozenFarey

private theorem abs_ramanujanCoeff_le_inv_totient (h : ℕ) {s : ℕ} (hs : 0 < s) :
    |primeDifferenceRamanujanCoeff h s| ≤ 1/(s.totient : ℝ) := by
  have hφ : 0 < (s.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hs)
  have hG : ((s.gcd h).totient : ℝ) ≤ (s.totient : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hs)
      (Nat.totient_dvd_of_dvd (Nat.gcd_dvd_left s h))
  have hμ : |(μ s : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
  have hμ' : |(μ (s/s.gcd h) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s/s.gcd h)
  have hSq : |(μ s : ℝ)|^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hμ 2
  unfold primeDifferenceRamanujanCoeff
  rw [abs_div,abs_of_nonneg (sq_nonneg (s.totient : ℝ)),abs_mul,abs_mul,abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (s.gcd h).totient)]
  calc
    _ ≤ (s.totient : ℝ)/(s.totient : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ (1*1 : ℝ)*(s.totient : ℝ) :=
          mul_le_mul (mul_le_mul hSq hμ' (abs_nonneg _) zero_le_one) hG
            (Nat.cast_nonneg _) (by positivity)
        _ = _ := by norm_num
    _ = _ := by field_simp [hφ.ne']

/-- A uniform bound for the finite model, obtained from the harmonic sum
of inverse totients. -/
theorem abs_primeDifferenceSingularSeriesCut_le_log (h J : ℕ) :
    |primeDifferenceSingularSeriesCut h J| ≤
      (1 + (Nat.log 2 J : ℝ))*(1+Real.log J) := by
  rw [primeDifferenceSingularSeriesCut_eq_sum_Icc]
  have hHarm : (∑ s ∈ Icc 1 J, (s : ℝ)⁻¹) ≤ 1 + Real.log J := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log J
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Icc 1 J, (1 + (Nat.log 2 J : ℝ))*(s : ℝ)⁻¹ := by
      apply sum_le_sum
      intro s hs
      have hs₀ : 0 < s := (mem_Icc.mp hs).1
      have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs₀
      have hLog : (Nat.log 2 s : ℝ) ≤ (Nat.log 2 J : ℝ) :=
        Nat.cast_le.mpr (Nat.log_mono_right (mem_Icc.mp hs).2)
      have hLogAdd : 1+(Nat.log 2 s : ℝ) ≤ 1+(Nat.log 2 J : ℝ) := by linarith only [hLog]
      have hRatio := (totient_ratio_le_one_add_natLog hs₀).trans hLogAdd
      calc
        _ ≤ 1/(s.totient : ℝ) := abs_ramanujanCoeff_le_inv_totient h hs₀
        _ = ((s : ℝ)/(s.totient : ℝ))*(s : ℝ)⁻¹ := by field_simp [hsR.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hRatio (by positivity)
    _ = (1+(Nat.log 2 J : ℝ))*∑ s ∈ Icc 1 J, (s : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hHarm (by positivity)

private theorem abs_primeDifferenceSingularSeriesCut_pow_le {n : ℕ} (hn : 0 < n) (h : ℕ) :
    |primeDifferenceSingularSeriesCut h (n^16)| ≤ 256*(conductorLogScale n : ℝ)^2 := by
  let k := Nat.log 2 (n+2)
  let T := (conductorLogScale n : ℝ)
  have hBound : n < (2 : ℕ)^(k+1) :=
    (Nat.le_add_right n 2).trans_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two (n+2))
  have hNatLog : Nat.log 2 (n^16) < (k+1)*16 := by
    have hp : n^16 < (2 : ℕ)^((k+1)*16) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left hBound (by decide : 16 ≠ 0)
    exact Nat.log_lt_of_lt_pow (show n^16 ≠ 0 from pow_ne_zero 16 hn.ne') hp
  have hLog₁ : 1 + (Nat.log 2 (n^16) : ℝ) ≤ 16*T := by
    dsimp only [T]
    exact_mod_cast (show 1+Nat.log 2 (n^16) ≤ 16*conductorLogScale n by
      unfold conductorLogScale
      change 1+Nat.log 2 (n^16) ≤ 16*(2+k)
      omega)
  have hLog₂ : 1 + Real.log ((n^16 : ℕ) : ℝ) ≤ 16*T := by
    rw [Nat.cast_pow,Real.log_pow]
    change (1:ℝ)+16*Real.log n ≤ 16*(conductorLogScale n : ℝ)
    linarith only [conductorLogScale_log_le n]
  calc
    _ ≤ _ := abs_primeDifferenceSingularSeriesCut_le_log h (n^16)
    _ ≤ (16*T)*(16*T) := mul_le_mul hLog₁ hLog₂ (by positivity) (by dsimp only [T]; positivity)
    _ = _ := by dsimp only [T]; ring

/-- The deviation is zero at the origin and outside its natural interval.
The two-sided version reflects positive lags to the negative lags. -/
noncomputable def tightExtendedPrimeDifferenceDeviation (n : ℕ) (twoSided : Bool) (h : ℤ) : ℝ :=
  if h.natAbs ∈ Icc 1 n ∧ (0 < h ∨ twoSided = true)
  then tightPrimeDifferenceDeviation n h.natAbs else 0

theorem eventually_abs_tightExtendedPrimeDifferenceDeviation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (twoSided : Bool) (h : ℤ),
      |tightExtendedPrimeDifferenceDeviation n twoSided h| ≤
        C*(n : ℝ)*(conductorLogScale n : ℝ)^2 := by
  obtain ⟨B, hB, hTail⟩ := eventually_abs_primeDifferenceSingularSeries_sub_pow_cut_le
  let C := Real.log 4 + 256 + B
  have hLog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hTail] with n hn hTailN
  intro twoSided h
  let T := (conductorLogScale n : ℝ)
  have hT : 1 ≤ T := by
    dsimp only [T]
    exact_mod_cast (show 1 ≤ conductorLogScale n by unfold conductorLogScale; omega)
  have hT₂ : 1 ≤ T^2 := one_le_pow₀ hT
  have hnR : (1 : ℝ) ≤ n := Nat.cast_le.mpr hn
  unfold tightExtendedPrimeDifferenceDeviation
  split
  · rename_i hD
    have hh : 0 < h.natAbs := (mem_Icc.mp hD.1).1
    have hhn : h.natAbs ≤ n := (mem_Icc.mp hD.1).2
    have hS : |primeDifferenceSingularSeries h.natAbs| ≤ (256+B)*T^2 := by
      have hTailB : B/(n:ℝ)^3 ≤ B := div_le_self hB.le (one_le_pow₀ hnR)
      calc
        _ = |(primeDifferenceSingularSeries h.natAbs -
            primeDifferenceSingularSeriesCut h.natAbs (n^16)) +
            primeDifferenceSingularSeriesCut h.natAbs (n^16)| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
        _ ≤ B + 256*T^2 := add_le_add ((hTailN h.natAbs hh hhn).trans hTailB)
          (abs_primeDifferenceSingularSeriesCut_pow_le hn h.natAbs)
        _ ≤ _ := by nlinarith only [mul_nonneg hB.le (sub_nonneg.mpr hT₂)]
    have hLog : Real.log (n:ℝ) ≤ T^2 := by
      have hLT : Real.log (n:ℝ) ≤ T := by linarith only [conductorLogScale_log_le n]
      have hTP : T ≤ T^2 := by simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ 2)
      exact hLT.trans hTP
    unfold tightPrimeDifferenceDeviation
    calc
      _ ≤ |retainedPrimeDifferenceMass n h.natAbs| +
          |(tightModelLagLength n h.natAbs : ℝ)*primeDifferenceSingularSeries h.natAbs| :=
        abs_sub _ _
      _ ≤ Real.log 4*(n : ℝ)*T^2 + (n : ℝ)*((256+B)*T^2) := by
        apply add_le_add
        · rw [abs_of_nonneg (retainedPrimeDifferenceMass_nonneg n h.natAbs)]
          exact (retainedPrimeDifferenceMass_le n h.natAbs).trans
            (mul_le_mul_of_nonneg_left hLog (mul_nonneg hLog4 (Nat.cast_nonneg _)))
        · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          exact mul_le_mul (Nat.cast_le.mpr (tightModelLagLength_le n h.natAbs)) hS
            (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by dsimp only [C,T]; ring
  · rw [abs_zero]
    positivity

/-- Subtract a local probability average at arbitrary integer shifts. -/
noncomputable def tightHighpassPrimeDifferenceDeviation {ι : Type*}
    (n : ℕ) (twoSided : Bool) (I : Finset ι) (κ : ι → ℝ) (shift : ι → ℤ) (h : ℤ) : ℝ :=
  tightExtendedPrimeDifferenceDeviation n twoSided h -
    ∑ v ∈ I, κ v * tightExtendedPrimeDifferenceDeviation n twoSided (h-shift v)

private theorem abs_tightHighpassPrimeDifferenceDeviation_le {ι : Type*}
    {n : ℕ} {M : ℝ} (hE : ∀ (twoSided : Bool) (h : ℤ),
      |tightExtendedPrimeDifferenceDeviation n twoSided h| ≤ M)
    (twoSided : Bool) (I : Finset ι) (κ : ι → ℝ)
    (hκ₀ : ∀ v ∈ I, 0 ≤ κ v) (hκ₁ : ∑ v ∈ I, κ v = 1)
    (shift : ι → ℤ) (h : ℤ) :
    |tightHighpassPrimeDifferenceDeviation n twoSided I κ shift h| ≤ 2*M := by
  have hMean :
      |∑ v ∈ I, κ v * tightExtendedPrimeDifferenceDeviation n twoSided (h-shift v)| ≤ M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ v ∈ I, κ v*M := by
        apply sum_le_sum
        intro v hv
        rw [abs_mul,abs_of_nonneg (hκ₀ v hv)]
        exact mul_le_mul_of_nonneg_left (hE twoSided (h-shift v)) (hκ₀ v hv)
      _ = _ := by rw [← sum_mul,hκ₁,one_mul]
  unfold tightHighpassPrimeDifferenceDeviation
  exact (abs_sub _ _).trans ((add_le_add (hE twoSided h) hMean).trans_eq (by ring))

private theorem higherPeak_subset_selected (n q : ℕ) :
    sharpGuardedHigherPeakNumerators n q ⊆ selectedNumerators n q := by
  classical
  intro a ha
  have h := ((mem_intermediatePeakNumeratorsWithin n q a _).mp (mem_filter.mp ha).1).1
  exact (mem_filter.mp h).1

/-- The true high-pass deviation costs an arbitrarily small linear amount
on any sparse family of signed outer lags. The averaging probabilities
and all shifts can vary with the scale. -/
theorem eventually_tightHighpass_sparse_mass_le {ι : Type*} {γ ε : ℝ}
    (hγ : γ < sharpHalfPacketExponent) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (twoSided : Bool) (I : Finset ι) (κ : ι → ℝ),
      (∀ v ∈ I, 0 ≤ κ v) → (∑ v ∈ I, κ v = 1) → ∀ (shift : ι → ℤ) (D : Finset ℤ),
      (D.card : ℝ) ≤ (n : ℝ)^γ →
      (∑ h ∈ D, |tightHighpassPrimeDifferenceDeviation n twoSided I κ shift h *
          tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h|) ≤ ε*(n : ℝ) := by
  obtain ⟨C,hC,hE⟩ := eventually_abs_tightExtendedPrimeDifferenceDeviation_le
  let α := sharpHalfPacketExponent
  let δ := α-γ
  have hδ : 0 < δ := sub_pos.mpr hγ
  have hSmall : 0 < ε/(12*C) := div_pos hε (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hE,
    eventually_guardedSelectedWidth_le hSmall, eventually_tightConductorLog_pow_le 26 hδ]
    with n hn hEn hWidth hScale
  intro twoSided I κ hκ₀ hκ₁ shift D hD
  let A := sharpGuardedHigherPeakNumerators n
  let Ω := guardedSelectedWidth n A
  let T := (conductorLogScale n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΩ : 0 ≤ Ω := guardedSelectedWidth_nonneg n A
  have hT : 1 ≤ T := by
    dsimp only [T]
    exact_mod_cast (show 1 ≤ conductorLogScale n by unfold conductorLogScale; omega)
  have hT₂₄ : 1 ≤ T^24 := one_le_pow₀ hT
  have hWidth' : Ω ≤ (ε/(12*C))*(n : ℝ)^(-α) := hWidth A (fun q _ => higherPeak_subset_selected n q)
  have hKernel (h : ℤ) : |tightDifferenceKernel n A h| ≤ 6*T^24*Ω :=
    (abs_tightDifferenceKernel_le_width n h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hT₂₄]) hΩ)
  calc
    _ ≤ ∑ _h ∈ D, (2*(C*(n : ℝ)*T^2))*(6*T^24*Ω) := by
      apply sum_le_sum
      intro h _
      rw [abs_mul]
      exact mul_le_mul (abs_tightHighpassPrimeDifferenceDeviation_le hEn twoSided I κ hκ₀ hκ₁ shift h)
        (hKernel h) (abs_nonneg _) (by positivity)
    _ = (12*C*(n : ℝ))*((T^26*Ω)*(D.card : ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      ring
    _ ≤ (12*C*(n : ℝ))*((((n : ℝ)^δ)*((ε/(12*C))*(n : ℝ)^(-α)))*(n : ℝ)^γ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul hScale hWidth' hΩ (by positivity)) hD
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      have hExp : (n : ℝ)^δ * (n : ℝ)^(-α) * (n : ℝ)^γ = 1 := by
        rw [← Real.rpow_add hnR, ← Real.rpow_add hnR,
          show δ + -α + γ = 0 by dsimp only [δ]; ring, Real.rpow_zero]
      calc
        _ = (12*C*(n : ℝ))*(ε/(12*C))*((n : ℝ)^δ * (n : ℝ)^(-α) * (n : ℝ)^γ) := by ring
        _ = _ := by rw [hExp,mul_one]; field_simp [hC.ne']

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.abs_primeDifferenceSingularSeriesCut_le_log
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_abs_tightExtendedPrimeDifferenceDeviation_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_tightHighpass_sparse_mass_le
