import FrozenGeometricPairModel
import FrozenGeometricModelSpectrum
import ModelCompleteRowBudget
import PrimeDifferenceAverageRamanujanTail
import TightGuardedSingularSeries

open Filter Finset MeasureTheory
open scoped Interval Topology

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The geometric weight is independent of the primes used in the correlation. -/
noncomputable def geometricLagWeight (n h : ℕ) : ℝ :=
  (maskFourierCoeff (frozenTrimmedGeometricTest n) (h:ℤ)).re

/-- Both orientations of the nonzero differences are included. -/
noncomputable def geometricPrimeDeviation (n : ℕ) : ℝ :=
  2*∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h * geometricLagWeight n h

theorem geometricLagWeight_abs_le (n h : ℕ) :
    |geometricLagWeight n h| ≤ volume.real (frozenTrimmedGeometricTest n) := by
  let E := frozenTrimmedGeometricTest n
  let g (t : ℝ) := Real.cos (2*Real.pi*((h:ℝ)*t))
  have hEI := frozenTrimmedGeometricTest_subset_Icc n
  have hFin : volume E ≠ ⊤ := measure_ne_top_of_subset hEI measure_Icc_lt_top.ne
  have hInt : IntegrableOn g E volume :=
    (show Continuous g by dsimp [g]; fun_prop).integrableOn_Icc.mono_set hEI
  rw [geometricLagWeight,maskFourierCoeff_re_eq_cos_integral _ hEI]
  change |∫ t in E, g t| ≤ _
  calc
    _ ≤ ∫ t in E, |g t| := abs_integral_le_integral_abs
    _ ≤ ∫ _t in E, (1:ℝ) := setIntegral_mono_on hInt.abs (integrableOn_const hFin)
      (measurable_frozenTrimmedGeometricTest n) (fun _ _ => Real.abs_cos_le_one _)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]

private theorem geometricSmall_cut_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |∑ h ∈ Icc 1 n, (primeDifferenceSingularSeries h-primeDifferenceSingularSeriesCut h n)*
        (tightModelLagLength n h:ℝ)*geometricLagWeight n h| ≤ ε*n := by
  let N (n h : ℕ) := (tightModelLagLength n h:ℝ)
  have hN (n h : ℕ) (_ : h ∈ Icc 1 n) : |N n h| ≤ n := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (tightModelLagLength_le n h)
  have hK : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Icc 1 n,
      |geometricLagWeight n h| ≤ (n:ℝ)^(-(1/20):ℝ) := by
    filter_upwards [eventually_frozenTrimmedGeometricTest_measure_le,eventually_ge_atTop (1:ℕ)] with n hVol hn
    exact fun h _ => ((geometricLagWeight_abs_le n h).trans hVol).trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))
  obtain ⟨C,hC,hTail⟩ := eventually_abs_weighted_primeDifferenceSingularSeries_sub_cut_at_length_le
    N geometricLagWeight hN hK
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/ε)
  filter_upwards [hGrow,eventually_ge_atTop (1:ℕ),hTail] with n hG hn hT
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine hT.trans ?_
  calc
    _ ≤ ((n:ℝ)^(1/100:ℝ)*ε)*(n:ℝ)^(99/100:ℝ) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hε).mp hG) (Real.rpow_nonneg hn0.le _)
    _ = ε*((n:ℝ)^(1/100:ℝ)*(n:ℝ)^(99/100:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn0]; norm_num

private theorem eventually_geometricDiagonals_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let v := volume.real (frozenTrimmedGeometricTest n)
      v * (∑ p ∈ cubeRetainedPrimes n, (Real.log (p:ℝ))^2) ≤ ε*n ∧
      v * truncatedPairModelDiagonal (frozenRamanujanIndices n).card n ≤ ε*n := by
  filter_upwards [eventually_frozenGeometricTest_cutoff_error_le (show 0 < ε/4 by positivity),
    eventually_ge_atTop (1:ℕ)] with n hCost hn
  dsimp only
  let L := Real.log (n:ℝ)
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hL : 0 ≤ L := Real.log_nonneg hn1
  have hf : 1 ≤ 1+L := by linarith
  have hLo : 0 ≤ 1+L := zero_le_one.trans hf
  have hPow : (1+L)^2 ≤ (1+L)^4 := pow_le_pow_right₀ hf (by decide)
  have hAll : (∑ p ∈ cubeRetainedPrimes n, (Real.log (p:ℝ))^2) ≤
      (n:ℝ)*(4*(1+L)^4) := by
    have hcard : (cubeRetainedPrimes n).card ≤ n+1 := by
      simpa only [card_range] using (card_le_card (filter_subset _ (range (n+1)))
        : (cubeRetainedPrimes n).card ≤ (range (n+1)).card)
    calc
      _ ≤ ∑ _p ∈ cubeRetainedPrimes n, (1+L)^4 := by
        apply sum_le_sum
        intro p hp
        have hmem := mem_filter.mp hp
        have hp₀ : (1:ℝ) ≤ p := Nat.one_le_cast.mpr hmem.2.1.one_le
        have hpN : (p:ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hmem.1))
        have hh : Real.log (p:ℝ) ≤ L := Real.log_le_log (zero_lt_one.trans_le hp₀) hpN
        exact (pow_le_pow_left₀ (Real.log_nonneg hp₀) (by linarith only [hh] : Real.log (p:ℝ) ≤ 1+L) 2).trans hPow
      _ = ((cubeRetainedPrimes n).card:ℝ)*(1+L)^4 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (4*(n:ℝ))*(1+L)^4 := mul_le_mul_of_nonneg_right
        (by have hh : ((cubeRetainedPrimes n).card:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hcard
            linarith only [hh,hn1]) (by positivity)
      _ = _ := by ring
  have hlogPow : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity) hlogPow
  rw [Real.log_pow] at hlog
  have hLog2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hNat : (Nat.log 2 n:ℝ) ≤ 2*L := by
    dsimp [L]
    linarith only [hlog,mul_le_mul_of_nonneg_left hLog2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]
  have hB : (frozenRamanujanIndices n).card ≤ n := by
    simpa only [tightModelLagLength,Nat.sub_zero] using tightModelLagLength_le n 0
  have hModel : truncatedPairModelDiagonal (frozenRamanujanIndices n).card n ≤
      (n:ℝ)*(4*(1+L)^4) := by
    let B := (frozenRamanujanIndices n).card
    have hDiag : truncatedPairModelDiagonal B n = (B:ℝ)*ramanujanModelWeightMass n := by
      unfold truncatedPairModelDiagonal ramanujanModelWeightMass
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
    rw [hDiag]
    have hm := ramanujanModelWeightMass_le n
    have hBound : ramanujanModelWeightMass n ≤ 4*(1+L)^4 := by
      calc
        _ ≤ (1+(Nat.log 2 n:ℝ))*(1+L) := hm
        _ ≤ (2*(1+L))*(1+L) := mul_le_mul_of_nonneg_right (by linarith only [hNat]) hLo
        _ = 2*(1+L)^2 := by ring
        _ ≤ 4*(1+L)^4 := by linarith only [hPow,pow_nonneg hLo 4]
    exact mul_le_mul (Nat.cast_le.mpr hB) hBound (ramanujanModelWeightMass_nonneg n) (Nat.cast_nonneg _)
  have hv : volume.real (frozenTrimmedGeometricTest n) ≤ volume.real (frozenGeometricTest n) :=
    measureReal_mono (show frozenTrimmedGeometricTest n ⊆ frozenGeometricTest n from Set.sdiff_subset)
    (measure_ne_top_of_subset (frozenGeometricTest_subset_Ioc n) measure_Ioc_lt_top.ne)
  have hBudget : volume.real (frozenTrimmedGeometricTest n)*((n:ℝ)*(4*(1+L)^4)) ≤ ε*n := by
    calc
      _ ≤ volume.real (frozenGeometricTest n)*((n:ℝ)*(4*(1+L)^4)) :=
        mul_le_mul_of_nonneg_right hv (by positivity)
      _ = 4*((n:ℝ)*(1+L)^4 * volume.real (frozenGeometricTest n)) := by ring
      _ ≤ _ := by dsimp only [L]; linarith only [hCost]
  exact ⟨(mul_le_mul_of_nonneg_left hAll measureReal_nonneg).trans hBudget,
    (mul_le_mul_of_nonneg_left hModel measureReal_nonneg).trans hBudget⟩

/-- The frozen energy differs sublinearly from a single complete-series deviation,
tested on a set defined using only n, the packet, and rational neighborhoods. -/
theorem eventually_geometricPrimeDeviation_compare {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let A := ∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t
      |A-geometricPrimeDeviation n| ≤ ε*n := by
  let e := ε/8
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [eventually_frozenTrimmedGeometricTest_energy_compare he,
    eventually_geometricFullModel_le he,eventually_geometricDiagonals_le he,geometricSmall_cut_error he]
    with n hA hM hD hT
  dsimp only at hA hD ⊢
  let B := (frozenRamanujanIndices n).card
  let U := frozenTrimmedGeometricTest n
  have hBn : B ≤ n := by simpa only [tightModelLagLength,Nat.sub_zero,B] using tightModelLagLength_le n 0
  have hB : B ≤ n+1 := hBn.trans (Nat.le_succ _)
  have hTrue := frozen_trimmedGeometricEnergy_eq_positive_differences n
  have hModel := truncatedPairModelEnergy_setIntegral_eq_positive_differences hB n U
    (frozenTrimmedGeometricTest_subset_Icc n)
  let T := ∑ h ∈ Icc 1 n, (primeDifferenceSingularSeries h - primeDifferenceSingularSeriesCut h n)*
    (tightModelLagLength n h:ℝ)*geometricLagWeight n h
  have hSum : geometricPrimeDeviation n + 2*T =
      (2*∑ h ∈ Icc 1 n, retainedPrimeDifferenceMass n h*geometricLagWeight n h) -
      2*∑ h ∈ Icc 1 n, ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h n*geometricLagWeight n h := by
    unfold geometricPrimeDeviation T
    rw [← mul_add,← sum_add_distrib,← mul_sub,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro h _
    unfold tightPrimeDifferenceDeviation tightModelLagLength B
    ring
  have hNN : 0 ≤ volume.real U*truncatedPairModelDiagonal B n := mul_nonneg measureReal_nonneg
    (sum_nonneg fun q _ => mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hDN : 0 ≤ volume.real U * (∑ p ∈ cubeRetainedPrimes n, (Real.log (p:ℝ))^2) :=
    mul_nonneg measureReal_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
  have hMN : 0 ≤ ∫ t in U, truncatedPairModelEnergy B n t := integral_nonneg
    (fun _ => sum_nonneg fun q _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  have hPaid := hM B hB
  have hLow := (abs_le.mp hT).1
  have hHigh := (abs_le.mp hT).2
  dsimp only [U,B,T,geometricLagWeight,e] at hSum hModel hNN hDN hMN hD hPaid hA hHigh hLow
  apply abs_le.mpr
  constructor <;> linarith only [hTrue,hModel,hSum,hA.1,hA.2,hD.1,hD.2,hNN,hDN,hMN,hPaid,hLow,hHigh]

theorem frozenTargetOfGeometricPrimeDeviationMargin {δ : ℝ} (hδ : 0 < δ)
    (hRem : ∀ᶠ n : ℕ in atTop, Even n → (∃ m : ℕ, n = 6*m) →
      geometricPrimeDeviation n ≤ (n:ℝ)/2304-δ*n) : leasedStatement := by
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_geometricPrimeDeviation_compare hδ,hRem] with n hF hR
  intro hEven hSix
  linarith only [(abs_le.mp hF).2,hR hEven hSix]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.geometricLagWeight_abs_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_geometricPrimeDeviation_compare
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfGeometricPrimeDeviationMargin
