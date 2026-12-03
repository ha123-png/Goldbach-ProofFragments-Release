import MaskWindowAbsoluteMass
import ShortBandDensityScale
import AbsoluteLagCorrelation
import VaughanLongPrimeDiagonal

open Finset Filter MeasureTheory

namespace Goldbach.PrivateResearch

/-- Absolute Fourier mass of any selected lags in one translated window
of width approximately n^0.14, uniformly in the location of the window. -/
theorem eventually_short_mask_fourier_mass :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (a : ℤ) (S : Finset ℤ),
      MeasurableSet H → H ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ h ∈ S, a ≤ h ∧ h < a+(shortPacketBandRadius n : ℤ)) →
      (∑ h ∈ S, ‖maskFourierCoeff H h‖) ≤ 2*(n:ℝ)^(-(1/2000):ℝ) := by
  filter_upwards [eventually_short_packet_band_density_product_le, eventually_ge_atTop (1:ℕ)]
    with n hBound hn
  intro H a S hH hSub hS
  let m := ImprovedPacketTail.length n
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hCell := packet_short_dyadic_cell_density_le (shortPacketBandIndex_admissible n)
  have h := mask_window_one_norm_sq_le (Real.exp_pos _).le hCell H hH (fun _ ht => (hSub ht).1)
    (fun _ ht => (hSub ht).2) a S hS
  have hm : volume.real H ≤ volume.real (halfPacketWindow m) :=
    measureReal_mono hSub ((measure_mono (Set.inter_subset_left :
      halfPacketWindow m ⊆ Set.Ioc (0:ℝ) 1)).trans_lt measure_Ioc_lt_top).ne
  have hSq : (∑ h ∈ S, ‖maskFourierCoeff H h‖)^2 ≤ 4*(n:ℝ)^(-(1/1000):ℝ) := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    simpa only [shortPacketBandRadius, Nat.cast_pow, Nat.cast_ofNat] using hBound
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
  norm_num
  exact hSq

noncomputable def signedCompositeIndices (n : ℕ) : Finset ℤ :=
  (range (n+1)).image (fun k : ℕ => (k:ℤ))

/-- The cost of all coefficient pairs in the selected window is negligible
even after taking each individual term's absolute value. -/
theorem eventually_short_window_absolute_composite_correlations {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (H : Set ℝ) (a : ℤ) (S : Finset ℤ),
      MeasurableSet H → H ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ h ∈ S, a ≤ h ∧ h < a+(shortPacketBandRadius n : ℤ)) →
      (∑ h ∈ S, ∑ k ∈ (signedCompositeIndices n).filter (fun k => k+h ∈ signedCompositeIndices n),
        ‖(asymmetricUnitLongPrimeCoeff n W k.toNat : ℂ)‖ *
        ‖(asymmetricUnitLongPrimeCoeff n W (k+h).toNat : ℂ)‖ * ‖maskFourierCoeff H h‖) ≤
        ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_short_mask_fourier_mass,
    eventually_asymmetricUnitLongPrime_diagonal_le (by norm_num : (0:ℝ)<1/2000)
      (show 0 < ε/2 by positivity)] with n hMask hDiag
  intro W H a S hH hSub hS
  let c (k : ℤ) : ℂ := (asymmetricUnitLongPrimeCoeff n W k.toNat : ℂ)
  have he : (∑ k ∈ signedCompositeIndices n, ‖c k‖^2) =
      ∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2 := by
    rw [signedCompositeIndices, Finset.sum_image (fun i _ j _ h => Int.ofNat_inj.mp h)]
    rfl
  have h₁ := sum_absolute_masked_lags_le (signedCompositeIndices n) S c H
  rw [he,mul_comm] at h₁
  have h₂ := hDiag W ((n:ℝ)^(-(1/2000):ℝ)) (by positivity) le_rfl
  refine h₁.trans ((mul_le_mul_of_nonneg_right (hMask H a S hH hSub hS)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_)
  rw [mul_assoc]
  calc
    _ ≤ 2*((ε/2)*n/(1+Real.log n)^2) := mul_le_mul_of_nonneg_left h₂ (by norm_num)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_short_window_absolute_composite_correlations
