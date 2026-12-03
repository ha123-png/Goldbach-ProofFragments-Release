import DualPacketBandEnergy
import Mathlib.Algebra.Order.Chebyshev

open MeasureTheory Finset

namespace Goldbach.PrivateResearch

/-- Fourier mass on an arbitrarily translated half-open window; the center
does not occur in the upper bound. -/
theorem mask_window_one_norm_sq_le {m J : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hCell : ∀ i : ℤ, (2:ℝ)^J * volume.real
      ({t : ℝ | (m:ℝ)/2 < ImprovedPacketTail.packet m t} ∩
        Set.Icc ((i:ℝ)/(2:ℝ)^J) (((i:ℝ)+1)/(2:ℝ)^J)) ≤ δ)
    (H : Set ℝ) (hHm : MeasurableSet H) (h01 : H ⊆ Set.Ioc (0:ℝ) 1)
    (hHi : ∀ t ∈ H, (m:ℝ)/2 < ImprovedPacketTail.packet m t)
    (a : ℤ) (S : Finset ℤ) (hS : ∀ h ∈ S, a ≤ h ∧ h < a + ((2^J : ℕ):ℤ)) :
    (∑ h ∈ S, ‖maskFourierCoeff H h‖)^2 ≤
      (2:ℝ)^J * ((1+4*Real.pi)*δ) * volume.real H := by
  let K := (1+4*Real.pi)*δ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hSub := h01.trans Set.Ioc_subset_Icc_self
  have hBase := packet_frequency_band_energy_of_cell_bound hδ hCell H hHm h01 hHi
  have hDual := sum_norm_maskFourierCoeff_sq_le_of_band_energy H hSub S K hK
    (translated_frequency_band_energy_le_of_zero_base H a S (2^J)
      (fun h hh => ⟨(hS h hh).1,(hS h hh).2.le⟩) hBase)
  have hInc : S ⊆ Finset.Ico a (a+((2^J : ℕ):ℤ)) := fun h hh => mem_Ico.mpr (hS h hh)
  have hCard := Finset.card_le_card hInc
  rw [Int.card_Ico] at hCard
  have hCard' : S.card ≤ 2^J := by simpa only [add_sub_cancel_left,Int.toNat_natCast] using hCard
  calc
    _ ≤ (S.card:ℝ) * (∑ h ∈ S, ‖maskFourierCoeff H h‖^2) := sq_sum_le_card_mul_sum_sq
    _ ≤ (2:ℝ)^J * (K*volume.real H) :=
      mul_le_mul (by exact_mod_cast hCard') hDual (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by simp only [K, mul_assoc]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.mask_window_one_norm_sq_le
