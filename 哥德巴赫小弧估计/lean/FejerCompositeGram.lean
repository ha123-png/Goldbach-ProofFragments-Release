import FejerFiniteSpectrum
import LongPrimeBlocks
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The integral that tests a weight against a positive-sign Fourier phase. -/
noncomputable def intervalWeightFourierMoment (w : ℝ → ℝ) (h : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (w t : ℂ) * integerFourierPhase h t

theorem intervalWeightFourierMoment_zero (w : ℝ → ℝ) :
    intervalWeightFourierMoment w 0 = ((∫ t in (0 : ℝ)..1, w t) : ℂ) := by
  simp only [intervalWeightFourierMoment, integerFourierPhase, Int.cast_zero,
    zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    intervalIntegral.integral_ofReal]

private theorem weightedPhase_mul_conj (k l : ℤ) (t : ℝ) :
    integerFourierPhase k t * conj (integerFourierPhase l t) = integerFourierPhase (k - l) t := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The real part of a weighted cross integral is the finite mixed Gram sum. -/
theorem interval_weighted_fourier_cross_eq {ι κ : Type*} (w : ℝ → ℝ) (hw : Continuous w)
    (S : Finset ι) (T : Finset κ) (m : ι → ℤ) (n : κ → ℤ) (c : ι → ℂ) (d : κ → ℂ) :
    (∫ t in (0 : ℝ)..1, (w t : ℂ) * (∑ i ∈ S, c i * integerFourierPhase (m i) t) *
      conj (∑ j ∈ T, d j * integerFourierPhase (n j) t)).re =
      ∑ i ∈ S, ∑ j ∈ T, (c i * conj (d j) * intervalWeightFourierMoment w (m i - n j)).re := by
  let G (i : ι) (j : κ) (t : ℝ) := (c i * conj (d j)) * ((w t : ℂ) * integerFourierPhase (m i - n j) t)
  have hG (i : ι) (j : κ) : Continuous (G i j) := by
    unfold G integerFourierPhase
    fun_prop
  have hPoint (t : ℝ) :
      (w t : ℂ) * (∑ i ∈ S, c i * integerFourierPhase (m i) t) *
        conj (∑ j ∈ T, d j * integerFourierPhase (n j) t) = ∑ i ∈ S, ∑ j ∈ T, G i j t := by
    rw [mul_assoc, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, mul_mul_mul_comm, weightedPhase_mul_conj]
    dsimp only [G]
    ring
  have hInt :
      (∫ t in (0 : ℝ)..1, (w t : ℂ) * (∑ i ∈ S, c i * integerFourierPhase (m i) t) *
        conj (∑ j ∈ T, d j * integerFourierPhase (n j) t)) =
        ∑ i ∈ S, ∑ j ∈ T, c i * conj (d j) * intervalWeightFourierMoment w (m i - n j) := by
    simp_rw [hPoint]
    have hRow (i : ι) : Continuous (fun t : ℝ => ∑ j ∈ T, G i j t) :=
      continuous_finsetSum _ (fun j _ => hG i j)
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hRow i).intervalIntegrable ..)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hG i j).intervalIntegrable ..)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [G, intervalWeightFourierMoment, intervalIntegral.integral_const_mul]
  simpa only [Complex.re_sum] using congrArg Complex.re hInt

/-- The weighted energy on one period is the real part of the finite Gram sum. -/
theorem interval_weighted_fourier_energy_eq {ι : Type*} (w : ℝ → ℝ) (hw : Continuous w)
    (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) :
    (∫ t in (0 : ℝ)..1, w t * ‖∑ i ∈ S, c i * integerFourierPhase (m i) t‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (c i * conj (c j) * intervalWeightFourierMoment w (m i - m j)).re := by
  have hPoint (a : ℝ) (z : ℂ) : (a : ℂ) * z * conj z = ((a * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  simpa only [hPoint, intervalIntegral.integral_ofReal, Complex.ofReal_re] using
    interval_weighted_fourier_cross_eq w hw S S m m c c

private theorem sum_weighted_gram_eq_filtered {ι κ : Type*} (w : ℝ → ℝ)
    (S : Finset ι) (T : Finset κ) (m : ι → ℤ) (n : κ → ℤ) (c : ι → ℂ) (d : κ → ℂ) (B : ℤ)
    (hBand : ∀ h : ℤ, B < |h| → intervalWeightFourierMoment w h = 0) :
    (∑ i ∈ S, ∑ j ∈ T, (c i * conj (d j) * intervalWeightFourierMoment w (m i - n j)).re) =
      ∑ i ∈ S, ∑ j ∈ T.filter (fun j => |m i - n j| ≤ B),
        (c i * conj (d j) * intervalWeightFourierMoment w (m i - n j)).re := by
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hOutside
  have hLarge : B < |m i - n j| := lt_of_not_ge (fun h => hOutside (Finset.mem_filter.mpr ⟨hj, h⟩))
  rw [hBand _ hLarge, mul_zero, Complex.zero_re]

/-- A weight of Fourier radius `B` sees only frequency differences within `B`. -/
theorem interval_weighted_fourier_energy_eq_filtered {ι : Type*} (w : ℝ → ℝ) (hw : Continuous w)
    (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) (B : ℤ)
    (hBand : ∀ h : ℤ, B < |h| → intervalWeightFourierMoment w h = 0) :
    (∫ t in (0 : ℝ)..1, w t * ‖∑ i ∈ S, c i * integerFourierPhase (m i) t‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => |m i - m j| ≤ B),
        (c i * conj (c j) * intervalWeightFourierMoment w (m i - m j)).re :=
  (interval_weighted_fourier_energy_eq w hw S m c).trans
    (sum_weighted_gram_eq_filtered w S S m m c c B hBand)

/-- The same truncation for two independent finite spectra. -/
theorem interval_weighted_fourier_cross_eq_filtered {ι κ : Type*} (w : ℝ → ℝ) (hw : Continuous w)
    (S : Finset ι) (T : Finset κ) (m : ι → ℤ) (n : κ → ℤ) (c : ι → ℂ) (d : κ → ℂ) (B : ℤ)
    (hBand : ∀ h : ℤ, B < |h| → intervalWeightFourierMoment w h = 0) :
    (∫ t in (0 : ℝ)..1, (w t : ℂ) * (∑ i ∈ S, c i * integerFourierPhase (m i) t) *
      conj (∑ j ∈ T, d j * integerFourierPhase (n j) t)).re =
      ∑ i ∈ S, ∑ j ∈ T.filter (fun j => |m i - n j| ≤ B),
        (c i * conj (d j) * intervalWeightFourierMoment w (m i - n j)).re :=
  (interval_weighted_fourier_cross_eq w hw S T m n c d).trans
    (sum_weighted_gram_eq_filtered w S T m n c d B hBand)

/-- With separated frequencies the weighted energy is purely diagonal. -/
theorem interval_weighted_fourier_energy_eq_mean_mul_of_separated {ι : Type*}
    (w : ℝ → ℝ) (hw : Continuous w) (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) (B : ℤ)
    (hBand : ∀ h : ℤ, B < |h| → intervalWeightFourierMoment w h = 0)
    (hSep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B < |m i - m j|) :
    (∫ t in (0 : ℝ)..1, w t * ‖∑ i ∈ S, c i * integerFourierPhase (m i) t‖ ^ 2) =
      (∫ t in (0 : ℝ)..1, w t) * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  classical
  rw [interval_weighted_fourier_energy_eq w hw S m c, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hOff : (∑ j ∈ S.erase i,
      (c i * conj (c j) * intervalWeightFourierMoment w (m i - m j)).re) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
    rw [hBand _ (hSep i hi j hjS hne.symm), mul_zero, Complex.zero_re]
  rw [← Finset.sum_erase_add S _ hi, hOff, zero_add, sub_self, intervalWeightFourierMoment_zero,
    Complex.mul_conj', ← Complex.ofReal_pow]
  simp only [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

theorem continuous_shiftedFejerPowerSum (M : ℕ) (J : Finset ℕ) (r : ℕ) :
    Continuous (shiftedFejerPowerSum M J r) := by
  unfold shiftedFejerPowerSum normalizedFejer OAI.Problem337.RealPhase.phase
  fun_prop

/-- The Fejér power weight restricts the mixed residual Gram sum to its exact bandwidth. -/
theorem integral_fejerPow64_cross_residual_eq_filtered (M : ℕ) (J I L : Finset ℕ)
    (c d : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1,
      (shiftedFejerPowerSum M J 64 t : ℂ) * residualPolynomial I c t * conj (residualPolynomial L d t)).re =
      ∑ k ∈ I, ∑ l ∈ L.filter (fun l : ℕ => |(k : ℤ) - (l : ℤ)| ≤ 64 * ((M : ℤ) - 1)),
        (c k * conj (d l) * intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) ((k : ℤ) - (l : ℤ))).re := by
  simpa only [residualPolynomial_eq_sum, integerFourierPhase, Int.cast_natCast] using
    interval_weighted_fourier_cross_eq_filtered (shiftedFejerPowerSum M J 64)
      (continuous_shiftedFejerPowerSum M J 64) I L (fun k : ℕ => (k : ℤ)) (fun l : ℕ => (l : ℤ))
      c d (64 * ((M : ℤ) - 1)) (fun h => integral_shiftedFejerPow64_mul_phase_eq_zero M J h)

/-- The exact Fejér-weighted Gram sum for the actual cutoff-one composite spectrum. -/
theorem integral_fejerPow64_compositePrimeSpectrum_eq_near (n W M : ℕ) (J : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖compositePrimeSpectrum n W t‖ ^ 2) =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).filter
        (fun l : ℕ => |(k : ℤ) - (l : ℤ)| ≤ 64 * ((M : ℤ) - 1)),
        ((asymmetricUnitLongPrimeCoeff n W k : ℂ) * conj (asymmetricUnitLongPrimeCoeff n W l : ℂ) *
          intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) ((k : ℤ) - (l : ℤ))).re := by
  simpa only [compositePrimeSpectrum, residualPolynomial_eq_sum, asymmetricUnitLongPrimeCoeff,
    integerFourierPhase, Int.cast_natCast] using
      interval_weighted_fourier_energy_eq_filtered (shiftedFejerPowerSum M J 64)
        (continuous_shiftedFejerPowerSum M J 64) (Finset.range (n + 1)) (fun k : ℕ => (k : ℤ))
        (fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ)) (64 * ((M : ℤ) - 1))
        (fun h => integral_shiftedFejerPow64_mul_phase_eq_zero M J h)

/-- For a prime block whose frequency step exceeds the Fejér bandwidth,
the weight captures exactly its mean times the full-period energy. -/
theorem integral_fejerPow64_longPrimeBlock_eq_mean_mul (n W p M : ℕ) (J : Finset ℕ)
    (hLarge : 64 * ((M : ℤ) - 1) < (p : ℤ)) :
    (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖longPrimeBlock n W p t‖ ^ 2) =
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) *
        (∫ t in (0 : ℝ)..1, ‖longPrimeBlock n W p t‖ ^ 2) := by
  let S := primeBlockSupport n p
  let c (k : ℕ) := (asymmetricUnitLongPrimeCoeff n W k : ℂ)
  have hSep (k : ℕ) (hk : k ∈ S) (l : ℕ) (hl : l ∈ S) (hkl : k ≠ l) :
      64 * ((M : ℤ) - 1) < |(k : ℤ) - (l : ℤ)| := by
    have hkD : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hk).2.2
    have hlD : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hl).2.2
    have hNe : (k : ℤ) - (l : ℤ) ≠ 0 := by omega
    exact hLarge.trans_le (Int.le_abs_of_dvd hNe (dvd_sub hkD hlD))
  have hParseval : (∫ t in (0 : ℝ)..1, ‖longPrimeBlock n W p t‖ ^ 2) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    simpa only [longPrimeBlock, residualPolynomial_eq_sum, S, c] using finite_polynomial_parseval S c
  rw [hParseval]
  simpa only [longPrimeBlock, residualPolynomial_eq_sum, S, c, integerFourierPhase, Int.cast_natCast] using
    interval_weighted_fourier_energy_eq_mean_mul_of_separated (shiftedFejerPowerSum M J 64)
      (continuous_shiftedFejerPowerSum M J 64) S (fun k : ℕ => (k : ℤ)) c
      (64 * ((M : ℤ) - 1)) (fun h => integral_shiftedFejerPow64_mul_phase_eq_zero M J h) hSep

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.interval_weighted_fourier_energy_eq_filtered
#print axioms Goldbach.PrivateResearch.integral_fejerPow64_cross_residual_eq_filtered
#print axioms Goldbach.PrivateResearch.integral_fejerPow64_compositePrimeSpectrum_eq_near
#print axioms Goldbach.PrivateResearch.integral_fejerPow64_longPrimeBlock_eq_mean_mul
