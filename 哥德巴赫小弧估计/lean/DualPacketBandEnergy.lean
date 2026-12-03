import MaskedFourierEnergy
import PacketFrequencyBandEnergy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

private theorem conj_integerFourierPhase_neg (h : ℤ) (t : ℝ) :
    conj (integerFourierPhase (-h) t) = integerFourierPhase h t := by
  rw [integerFourierPhase, integerFourierPhase, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem integral_integerFourierPhase_eq_conj (H : Set ℝ) (h : ℤ) :
    (∫ t in H, integerFourierPhase h t) = conj (maskFourierCoeff H h) := by
  rw [maskFourierCoeff, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ (fun t => (conj_integerFourierPhase_neg h t).symm))

/-- The restriction bound for a band also bounds the energy of the mask's
Fourier coefficients on that band. -/
theorem sum_norm_maskFourierCoeff_sq_le_of_band_energy
    (H : Set ℝ) (hH01 : H ⊆ Set.Icc (0 : ℝ) 1) (S : Finset ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hEnergy : ∀ c : ℤ → ℂ, (∫ t in H, ‖∑ h ∈ S, c h * integerFourierPhase h t‖ ^ 2) ≤
      K * ∑ h ∈ S, ‖c h‖ ^ 2) :
    (∑ h ∈ S, ‖maskFourierCoeff H h‖ ^ 2) ≤ K * volume.real H := by
  let c := maskFourierCoeff H
  let P (t : ℝ) := ∑ h ∈ S, c h * integerFourierPhase h t
  let A := ∑ h ∈ S, ‖c h‖ ^ 2
  let E := ∫ t in H, ‖P t‖ ^ 2
  let M := volume.real H
  have hA : 0 ≤ A := Finset.sum_nonneg (fun h _ => sq_nonneg ‖c h‖)
  have hE₀ : 0 ≤ E := integral_nonneg (fun t => sq_nonneg ‖P t‖)
  have hM : 0 ≤ M := measureReal_nonneg
  have hP : Continuous P := by
    unfold P integerFourierPhase
    fun_prop
  have hTerm (h : ℤ) : IntegrableOn (fun t => c h * integerFourierPhase h t) H :=
    (show Continuous (fun t => c h * integerFourierPhase h t) by
      unfold integerFourierPhase
      fun_prop).continuousOn.integrableOn_Icc.mono_set hH01
  have hIntegral : (∫ t in H, P t) = (A : ℂ) := by
    dsimp only [P, A]
    rw [integral_finsetSum S (fun h _ => hTerm h), Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [integral_const_mul, integral_integerFourierPhase_eq_conj, Complex.mul_conj', Complex.ofReal_pow]
  have : IsFiniteMeasure (volume.restrict H) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hH01).trans_lt measure_Icc_lt_top⟩
  have hLp : MemLp P 2 (volume.restrict H) :=
    (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mpr
      ((hP.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hH01)
  have hOne : MemLp (fun _ : ℝ => (1 : ℂ)) 2 (volume.restrict H) := memLp_const 1
  have hHolder : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hCauchy : (∫ t in H, ‖P t‖) ≤ Real.sqrt E * Real.sqrt M := by
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict H) hHolder
      (show MemLp P (ENNReal.ofReal 2) (volume.restrict H) by simpa using hLp)
      (show MemLp (fun _ : ℝ => (1 : ℂ)) (ENNReal.ofReal 2) (volume.restrict H) by simpa using hOne)
    simpa only [norm_one, mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
      measureReal_restrict_apply_univ, ← Real.sqrt_eq_rpow, E, M] using h
  have hLinear : A ≤ Real.sqrt E * Real.sqrt M := by
    have h := norm_integral_le_integral_norm (μ := volume.restrict H) P
    rw [hIntegral, Complex.norm_real, Real.norm_of_nonneg hA] at h
    exact h.trans hCauchy
  have hSquared : A ^ 2 ≤ E * M := by
    calc
      _ ≤ (Real.sqrt E * Real.sqrt M) ^ 2 := pow_le_pow_left₀ hA hLinear 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hE₀, Real.sq_sqrt hM]
  change A ≤ K * M
  by_cases hZero : A = 0
  · rw [hZero]
    exact mul_nonneg hK hM
  have hPos : 0 < A := lt_of_le_of_ne hA (Ne.symm hZero)
  apply (mul_le_mul_iff_of_pos_right hPos).mp
  calc
    _ = A ^ 2 := (pow_two A).symm
    _ ≤ E * M := hSquared
    _ ≤ (K * A) * M := mul_le_mul_of_nonneg_right (hEnergy c) hM
    _ = _ := by ring

private theorem integerFourierPhase_add (a b : ℤ) (t : ℝ) :
    integerFourierPhase (a + b) t = integerFourierPhase a t * integerFourierPhase b t := by
  unfold integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Translating a frequency band multiplies the polynomial by a common
unit-modulus phase, preserving its restricted energy. -/
theorem translated_frequency_band_energy_le_of_zero_base (H : Set ℝ) (a : ℤ) (S : Finset ℤ) (L : ℕ)
    (hS : ∀ h ∈ S, a ≤ h ∧ h ≤ a + (L : ℤ)) {K : ℝ}
    (hBase : ∀ (T : Finset ℕ) (d : ℕ → ℂ), (∀ k ∈ T, k ≤ L) →
      (∫ t in H, ‖residualPolynomial T d t‖ ^ 2) ≤ K * ∑ k ∈ T, ‖d k‖ ^ 2)
    (c : ℤ → ℂ) :
    (∫ t in H, ‖∑ h ∈ S, c h * integerFourierPhase h t‖ ^ 2) ≤ K * ∑ h ∈ S, ‖c h‖ ^ 2 := by
  let shift (h : ℤ) := (h - a).toNat
  let T := S.image shift
  let d (k : ℕ) := c (a + k)
  have hShift (h : ℤ) (hh : h ∈ S) : a + (shift h : ℤ) = h := by
    dsimp only [shift]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hS h hh).1)]
    omega
  have hInj : Set.InjOn shift (↑S : Set ℤ) := by
    intro g hg h hh hEq
    rw [← hShift g hg, ← hShift h hh, hEq]
  have hT : ∀ k ∈ T, k ≤ L := by
    intro k hk
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
    exact_mod_cast (show (shift h : ℤ) ≤ (L : ℤ) by
      have hUpper := (hS h hh).2
      have hOffset := hShift h hh
      omega)
  have hPolynomial (t : ℝ) :
      (∑ h ∈ S, c h * integerFourierPhase h t) = integerFourierPhase a t * residualPolynomial T d t := by
    rw [residualPolynomial_eq_sum, Finset.mul_sum]
    dsimp only [T]
    rw [Finset.sum_image hInj]
    apply Finset.sum_congr rfl
    intro h hh
    change c h * integerFourierPhase h t =
      integerFourierPhase a t * (c (a + (shift h : ℤ)) * integerFourierPhase (shift h : ℤ) t)
    rw [hShift h hh, show integerFourierPhase h t =
      integerFourierPhase a t * integerFourierPhase (shift h : ℤ) t by
        rw [← integerFourierPhase_add, hShift h hh]]
    ring
  have hNorm (t : ℝ) : ‖integerFourierPhase a t‖ = 1 := by
    rw [integerFourierPhase, Complex.norm_exp_ofReal_mul_I]
  have hCoeff : (∑ k ∈ T, ‖d k‖ ^ 2) = ∑ h ∈ S, ‖c h‖ ^ 2 := by
    dsimp only [T]
    rw [Finset.sum_image hInj]
    exact Finset.sum_congr rfl (fun h hh => by simp only [d, hShift h hh])
  simp_rw [hPolynomial, norm_mul, hNorm, one_mul, ← hCoeff]
  exact hBase T d hT

/-- A zero-based restriction bound controls the mask's Fourier energy on
every integer translate of the same width. -/
theorem translated_maskFourierCoeff_energy_le_of_zero_base
    (H : Set ℝ) (hH01 : H ⊆ Set.Icc (0 : ℝ) 1) (a : ℤ) (S : Finset ℤ) (L : ℕ)
    (hS : ∀ h ∈ S, a ≤ h ∧ h ≤ a + (L : ℤ)) {K : ℝ} (hK : 0 ≤ K)
    (hBase : ∀ (T : Finset ℕ) (d : ℕ → ℂ), (∀ k ∈ T, k ≤ L) →
      (∫ t in H, ‖residualPolynomial T d t‖ ^ 2) ≤ K * ∑ k ∈ T, ‖d k‖ ^ 2) :
    (∑ h ∈ S, ‖maskFourierCoeff H h‖ ^ 2) ≤ K * volume.real H :=
  sum_norm_maskFourierCoeff_sq_le_of_band_energy H hH01 S K hK
    (translated_frequency_band_energy_le_of_zero_base H a S L hS hBase)

/-- The half-packet energy bound on a finite band at any integer location. -/
theorem packet_translated_frequency_band_energy_le {m J : ℕ} (hJ : 25 * J ≤ 12 * m)
    (H : Set ℝ) (hH : MeasurableSet H) (hH01 : H ⊆ Set.Icc (0 : ℝ) 1)
    (hPacket : ∀ t ∈ H, (m : ℝ) / 2 < ImprovedPacketTail.packet m t)
    (a : ℤ) (S : Finset ℤ) (hS : ∀ h ∈ S, a ≤ h ∧ h ≤ a + ((2 ^ J : ℕ) : ℤ)) (c : ℤ → ℂ) :
    (∫ t in H, ‖∑ h ∈ S, c h * integerFourierPhase h t‖ ^ 2) ≤
      (1 + 4 * Real.pi) * Real.exp (-(m : ℝ) / 5000) * ∑ h ∈ S, ‖c h‖ ^ 2 := by
  let H' := H ∩ Set.Ioc (0 : ℝ) 1
  have hAE : H =ᵐ[volume] H' := by
    filter_upwards [Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1) (μ := volume)] with t ht
    exact ⟨fun h => ⟨h, ht.mpr (hH01 h)⟩, fun h => h.1⟩
  refine translated_frequency_band_energy_le_of_zero_base H a S (2 ^ J) hS ?_ c
  intro T d hT
  rw [setIntegral_congr_set hAE]
  exact packet_frequency_band_energy_le hJ H' (hH.inter measurableSet_Ioc) Set.inter_subset_right
    (fun t ht => hPacket t ht.1) T d hT

/-- Dual half-packet bound on every integer band of width `2^J`. -/
theorem packet_translated_maskFourierCoeff_energy_le {m J : ℕ} (hJ : 25 * J ≤ 12 * m)
    (H : Set ℝ) (hH : MeasurableSet H) (hH01 : H ⊆ Set.Icc (0 : ℝ) 1)
    (hPacket : ∀ t ∈ H, (m : ℝ) / 2 < ImprovedPacketTail.packet m t)
    (a : ℤ) (S : Finset ℤ) (hS : ∀ h ∈ S, a ≤ h ∧ h ≤ a + ((2 ^ J : ℕ) : ℤ)) :
    (∑ h ∈ S, ‖maskFourierCoeff H h‖ ^ 2) ≤
      (1 + 4 * Real.pi) * Real.exp (-(m : ℝ) / 5000) * volume.real H := by
  exact sum_norm_maskFourierCoeff_sq_le_of_band_energy H hH01 S _
    (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) Real.pi_pos.le)) (Real.exp_pos _).le)
    (packet_translated_frequency_band_energy_le hJ H hH hH01 hPacket a S hS)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_norm_maskFourierCoeff_sq_le_of_band_energy
#print axioms Goldbach.PrivateResearch.translated_maskFourierCoeff_energy_le_of_zero_base
#print axioms Goldbach.PrivateResearch.packet_translated_maskFourierCoeff_energy_le
