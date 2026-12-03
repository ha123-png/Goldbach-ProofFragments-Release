import NearRootCompositePrimeSpike
import VaughanLongPrimeDiagonal
import MaskedFourierEnergy
import ImprovedPacketTail
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- Signed off-diagonal contribution of the fixed composite polynomial. -/
noncomputable def compositeOffDiagonal (n W : ℕ) (D : Set ℝ) : ℝ :=
  let S := range (n+1)
  let c := fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ)
  ∑ k ∈ S, ∑ l ∈ S.erase k, (c k * conj (c l) * maskFourierCoeff D ((l : ℤ) - k)).re

private theorem unitInterval_mass_eq (D : Set ℝ) (hD : MeasurableSet D) (hSub : D ⊆ Set.Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t) = volume.real D := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_indicator hD, Measure.restrict_restrict hD, Set.inter_eq_left.mpr hSub]
  simp

private theorem composite_gram_eq (n W : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (hSub : D ⊆ Set.Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, D.indicator (fun t => ‖compositePrimeSpectrum n W t‖^2) t) =
      volume.real D * (∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2) + compositeOffDiagonal n W D := by
  simpa only [compositePrimeSpectrum, residualPolynomial_eq_sum, compositeOffDiagonal, asymmetricUnitLongPrimeCoeff,
    integerFourierPhase, Int.cast_natCast] using masked_fourier_energy_interval_eq D hD hSub
      (range (n+1)) (fun k : ℕ => (k : ℤ)) (fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ))

private theorem composite_peak_charge (n W : ℕ) (y : ℝ) (hy : 0 ≤ y) (D H B : Set ℝ)
    (hD : MeasurableSet D) (hH : MeasurableSet H) (hB : MeasurableSet B) (hDH : D ⊆ H)
    (hPeak : ∀ t ∈ D, t ∉ B → y/256 < ‖compositePrimeSpectrum n W t‖^2) :
    y * (∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t) ≤
      y * (∫ t in (0:ℝ)..1, B.indicator (fun _ => (1:ℝ)) t) +
      256 * (∫ t in (0:ℝ)..1, H.indicator (fun t => ‖compositePrimeSpectrum n W t‖^2) t) := by
  have hi (A : Set ℝ) (hA : MeasurableSet A) (f : ℝ → ℝ) (hf : Continuous f) :
      IntervalIntegrable (A.indicator f) volume 0 1 :=
    ⟨(hf.intervalIntegrable ..).1.indicator hA,(hf.intervalIntegrable ..).2.indicator hA⟩
  have hDC := hi D hD (fun _ => (1:ℝ)) continuous_const
  have hBC := hi B hB (fun _ => (1:ℝ)) continuous_const
  have hPC := hi H hH (fun t => ‖compositePrimeSpectrum n W t‖^2) (by
    simp_rw [compositePrimeSpectrum, residualPolynomial_eq_sum]; fun_prop)
  have hbpos (t : ℝ) : 0 ≤ B.indicator (fun _ => (1:ℝ)) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hDC.const_mul y)
      ((hBC.const_mul y).add (hPC.const_mul 256)) (fun t _ => by
        by_cases htd : t ∈ D
        · simp only [Set.indicator_of_mem htd,Set.indicator_of_mem (hDH htd),mul_one]
          by_cases htb : t ∈ B
          · rw [Set.indicator_of_mem htb,mul_one]
            exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
          · rw [Set.indicator_of_notMem htb,mul_zero,zero_add]
            linarith only [hPeak t htd htb]
        · simp only [Set.indicator_of_notMem htd,mul_zero]
          exact add_nonneg (mul_nonneg hy (hbpos t)) (mul_nonneg (by norm_num)
            (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)))
  rw [intervalIntegral.integral_add (hBC.const_mul y) (hPC.const_mul 256)] at h
  simpa only [intervalIntegral.integral_const_mul] using h

/-- A one-sided signed correlation bound is sufficient for the prescribed
middle-band budget. The mask, the denominator and the numerator may all vary. -/
theorem eventually_composite_offDiagonal_suffices :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (y : ℝ) (D H : Set ℝ), 0 < W → (W : ℝ) ≤ (n : ℝ)^(1/1000 : ℝ) →
      (n : ℝ)^(1+2601/20000 : ℝ) ≤ y → MeasurableSet D → MeasurableSet H → D ⊆ H → H ⊆ Set.Icc (0:ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ)/2 < ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∀ t ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n/(1+Real.log n)^8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |t-(a : ℝ)/q| ≤ 1/((q : ℝ)*Real.sqrt n) ∧
        y/64 < ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
          nearRootRationalModel n q (t-(a : ℝ)/q)‖^2) →
      compositeOffDiagonal n W H ≤ (n : ℝ)/(3276800000 * (1+Real.log n)^2) →
      y * volume.real D ≤ (n : ℝ)/(6400000 * (1+Real.log n)^2) := by
  obtain ⟨N,hN⟩ := ImprovedPacketTail.strip_for_subset (show (0:ℝ) < 13107200000 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop N,
    eventually_nearRoot_composite_prime_spike (show (0:ℝ) < 1/25600000 by norm_num)] with n hn hnN hTransfer
  intro W y D H hW hWn hy hD hH hDH hSub hPacket hCover hOff
  obtain ⟨B,hB,hBmass,hBand⟩ := hTransfer y hy
  have hCharge := composite_peak_charge n W y ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hy) D H B hD hH hB.measurableSet hDH
    (fun t htd htb => by
      obtain ⟨a,q,hq,hLo,hHi,ha,hArc,hPeak⟩ := hCover t htd
      exact hBand a q W t htb hq hW hWn hLo hHi ha hArc hPeak W (Or.inr rfl))
  rw [unitInterval_mass_eq D hD (hDH.trans hSub), composite_gram_eq n W H hH hSub] at hCharge
  have hTail := hN n hnN 0 (by omega) H hH hPacket
  simp only [pow_zero, one_mul, unitInterval_mass_eq H hH hSub] at hTail
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let L := 1+Real.log (n : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hLg : (Real.log (n : ℝ))^2 ≤ L^4 := by
    have hc := pow_le_pow_left₀ (Real.log_natCast_nonneg n) (show Real.log (n : ℝ) ≤ L by dsimp [L]; linarith) 2
    exact hc.trans (pow_le_pow_right₀ hL (by decide : (2:ℕ) ≤ 4))
  have hDiagNum := (sum_norm_asymmetricUnitLongPrimeCoeff_sq_le n W).trans
      (mul_le_mul (show (n : ℝ)+1 ≤ 2*n by linarith) hLg (sq_nonneg _) (by positivity))
  have hDiag : volume.real H * (∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2) ≤
      2 * ((n : ℝ)/(13107200000 * L^2)) := calc
    _ ≤ volume.real H * (2*(n : ℝ)*L^4) := mul_le_mul_of_nonneg_left hDiagNum (by positivity)
    _ = 2 * (((n : ℝ)*L^4) * volume.real H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTail (by norm_num)
  change compositeOffDiagonal n W H ≤ (n : ℝ)/(3276800000 * L^2) at hOff
  change y * _ ≤ (1/25600000 : ℝ) * n / L^2 at hBmass
  change _ ≤ (n : ℝ)/(6400000 * L^2)
  rw [mul_comm (13107200000 : ℝ) (L^2), ← div_div] at hDiag
  rw [mul_comm (3276800000 : ℝ) (L^2), ← div_div] at hOff
  rw [mul_div_assoc] at hBmass
  rw [mul_comm (6400000 : ℝ) (L^2), ← div_div]
  linarith only [hCharge,hBmass,hDiag,hOff]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_composite_offDiagonal_suffices
