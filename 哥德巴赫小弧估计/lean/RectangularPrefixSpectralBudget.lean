import PrimePrefixSpectralBudget
import RectangularDyadicPrefix

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

noncomputable def rawRectangularPairing (n X : ℕ) (J : Finset ℕ) : ℝ :=
  mediumPairing n J (fun h => (rectangularMangoldtShift X h.natAbs:ℂ))

theorem eventually_uniform_prefix_count_correction :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, X ≤ n → (n:ℝ)^(13/25:ℝ) ≤ (X:ℝ) →
      ∀ h ∈ mediumEvenPrimeShifts n,
        ‖(rectangularMangoldtShift X h.natAbs:ℂ) - (oddPrimeLogShift X h:ℂ)‖ ≤ 7*(n:ℝ)^(27/50:ℝ) := by
  filter_upwards [eventually_mediumEvenPrimeShifts_range,eventually_ge_atTop (1:ℕ),
    eventually_logScale_le_rpow (ε:=1/100) (a:=1) (by norm_num) (by norm_num)] with n hRange hn hLog
  intro X hX hlo h hh
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 := zero_lt_one.trans_le hn1
  have hX1 : 1 ≤ X := Nat.one_le_cast.mp ((Real.one_le_rpow hn1 (by norm_num)).trans hlo)
  have hhX : h.natAbs ≤ X := Nat.cast_le.mp ((hRange h hh).2.2.trans hlo)
  have h0 := abs_oddPrimeLogShift_sub_rectangularMangoldtShift_le hX1 hhX
  rw [oddPrimeLogShift_natAbs_eq] at h0
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  apply h0.trans
  have hRX : (X:ℝ) ≤ n := Nat.cast_le.mpr hX
  have hSqrt : Real.sqrt X ≤ (n:ℝ)^(13/25:ℝ) := by
    apply (Real.sqrt_le_sqrt hRX).trans
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hLog0 : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by have hx : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hX1; linarith)
  have hTwo : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans_eq (by norm_num)
  have hLogX : Real.log (2*(X:ℝ)) ≤ (n:ℝ)^(1/100:ℝ) := calc
    _ ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by positivity) (by linarith only [hRX])
    _ ≤ 1+Real.log n := by rw [Real.log_mul (by norm_num) hn0.ne']; exact add_le_add hTwo le_rfl
    _ ≤ _ := by simpa only [one_mul] using hLog
  calc
    _ ≤ (7*(n:ℝ)^(13/25:ℝ))*((n:ℝ)^(1/100:ℝ))^2 :=
      mul_le_mul (by linarith only [hSqrt,(hRange h hh).2.2]) (pow_le_pow_left₀ hLog0 hLogX 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0]; norm_num

theorem eventually_abs_rawRectangularPairing_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (X : ℕ), J ⊆ range (packetFejerMesh n) →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      X ≤ n → (n:ℝ)^(13/25:ℝ) ≤ (X:ℝ) →
      |rawRectangularPairing n X J| ≤ 2*((X:ℝ)+1)*(1+Real.log n)^2 + ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_uniform_prefix_count_correction,eventually_packet_count_perturbation_le
    (by norm_num : (0:ℝ)<7) (by norm_num : (27/50:ℝ)<161/200) hε,
    eventually_packetBand_halfRadius_scale,eventually_ge_atTop (1:ℕ)] with n hCor hPert hRad hn
  intro J X hJ hMean hX hLo
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  let S := mediumEvenPrimeShifts n
  let ρ (h : ℤ) := 1-plateauLagWeight (packetBandRadius n/2) h
  let A (h : ℤ) : ℂ := rectangularMangoldtShift X h.natAbs
  let B (h : ℤ) : ℂ := oddPrimeLogShift X h
  have hS : S ⊆ Icc (-(64*((packetFejerMesh n:ℤ)-1))) (64*((packetFejerMesh n:ℤ)-1)) :=
    fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  have hAbs := hPert J S (fun h => A h-B h) hJ hMean hS (hCor X hX hLo)
  have hρ (h : ℤ) (_ : h∈S) : 0 ≤ ρ h ∧ ρ h ≤ 1 := by
    obtain ⟨hlo,hhi⟩ := plateauWeight_between_zero_one hRad.1 h
    exact ⟨sub_nonneg.mpr hhi,sub_le_self _ hlo⟩
  have hCmp := signed_moment_sum_le_of_difference S ρ (intervalWeightFourierMoment w) A B hρ
  have hRev := signed_moment_sum_le_of_difference S ρ (intervalWeightFourierMoment w) B A hρ
  have heq (h : ℤ) : ‖intervalWeightFourierMoment w h*(B h-A h)‖ =
      ‖intervalWeightFourierMoment w h*(A h-B h)‖ := by rw [← neg_sub (A h) (B h),mul_neg,norm_neg]
  simp only [heq] at hRev
  change mediumPairing n J A ≤ mediumPairing n J B + _ at hCmp
  change mediumPairing n J B ≤ mediumPairing n J A + _ at hRev
  have hX1 : 1 ≤ X := Nat.one_le_cast.mp ((Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)).trans hLo)
  have hLogX : Real.log X ≤ 1+Real.log n := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hX1) (show (X:ℝ) ≤ n from Nat.cast_le.mpr hX)
    linarith only [h]
  have hP := (abs_mediumPairing_oddPrime_prefix_le X J hJ hRad.1).trans
    (mul_le_mul_of_nonneg_left ((oddPrimeLogShift_zero_le X).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg X) hLogX 2) (by positivity))) (by norm_num))
  change |mediumPairing n J B| ≤ _ at hP
  change |mediumPairing n J A| ≤ _
  rw [abs_le] at hP ⊢
  constructor <;> linarith only [hP.1,hP.2,hCmp,hRev,hAbs]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_abs_rawRectangularPairing_le
