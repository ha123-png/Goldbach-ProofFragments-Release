import PolynomialEnergyVariation
import LocalDensityVariation
import PacketSubgaussian

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Any uniform upper bound for the density of the high packet in a
sampling cell gives an energy estimate at the reciprocal bandwidth. -/
theorem packet_frequency_band_energy_of_cell_bound {m J : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hCell : ∀ i : ℤ, (2:ℝ)^J * volume.real
      ({t : ℝ | (m:ℝ)/2 < ImprovedPacketTail.packet m t} ∩
        Set.Icc ((i:ℝ)/(2:ℝ)^J) (((i:ℝ)+1)/(2:ℝ)^J)) ≤ δ)
    (H : Set ℝ) (hH : MeasurableSet H) (hUnit : H ⊆ Set.Ioc (0:ℝ) 1)
    (hPacket : ∀ t ∈ H, (m : ℝ)/2 < ImprovedPacketTail.packet m t)
    (S : Finset ℕ) (c : ℕ → ℂ) (hS : ∀ k ∈ S, k ≤ 2^J) :
    (∫ t in H, ‖residualPolynomial S c t‖^2) ≤
      (1+4*Real.pi) * δ * ∑ k ∈ S, ‖c k‖^2 := by
  let K : ℕ := 2^J
  have hK : 0 < K := pow_pos (by decide) _
  have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hMass (i : ℕ) (_ : i < K) : volume.real (H ∩ periodCell K i) ≤ δ*(1/(K : ℝ)) := by
    let A := {t : ℝ | (m : ℝ)/2 < ImprovedPacketTail.packet m t} ∩
      Set.Icc ((i : ℝ)/(K : ℝ)) (((i : ℝ)+1)/K)
    have hInc : H ∩ periodCell K i ⊆ A := by
      intro t ht
      refine ⟨hPacket t ht.1,ht.2.1.le,?_⟩
      simpa only [Nat.cast_add,Nat.cast_one] using ht.2.2
    have hA : volume.real A ≤ δ/(K : ℝ) := by
      apply (le_div_iff₀ hKR).mpr
      rw [mul_comm]
      simpa only [K, A, Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast] using hCell (i : ℤ)
    rw [← div_eq_mul_one_div]
    exact (measureReal_mono hInc ((measure_mono (Set.inter_subset_right :
      A ⊆ Set.Icc ((i : ℝ)/(K : ℝ)) (((i : ℝ)+1)/K))).trans_lt measure_Icc_lt_top).ne).trans hA
  have h := setIntegral_le_of_grid_density_and_variation hK hH hUnit
    (continuous_polynomialEnergyDerivative S c) (hasDerivAt_polynomial_energy S c)
    (fun t => sq_nonneg _) hMass
  have hParse : (∫ t in (0:ℝ)..1, ‖residualPolynomial S c t‖^2) =
      ∑ k ∈ S, ‖c k‖^2 := by simp_rw [residualPolynomial_eq_sum, finite_polynomial_parseval]
  rw [hParse] at h
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (polynomial_energy_variation_le hK S c hS)
    (mul_nonneg hδ (by positivity)))).trans_eq ?_)
  change δ * _ + (δ * (1/(K : ℝ))) * (4*Real.pi*(K:ℝ)*_) = (1+4*Real.pi)*δ*_
  field_simp

/-- Uniform second moment of a frequency band against the actual dyadic
half-height condition at its local sampling scale. -/
theorem packet_frequency_band_energy_le {m J : ℕ} (hJ : 25*J ≤ 12*m)
    (H : Set ℝ) (hH : MeasurableSet H) (hUnit : H ⊆ Set.Ioc (0:ℝ) 1)
    (hPacket : ∀ t ∈ H, (m : ℝ)/2 < ImprovedPacketTail.packet m t)
    (S : Finset ℕ) (c : ℕ → ℂ) (hS : ∀ k ∈ S, k ≤ 2^J) :
    (∫ t in H, ‖residualPolynomial S c t‖^2) ≤
      (1+4*Real.pi) * Real.exp (-(m : ℝ)/5000) * ∑ k ∈ S, ‖c k‖^2 :=
  packet_frequency_band_energy_of_cell_bound (Real.exp_pos _).le
    (packet_halfheight_dyadic_cell_measure_le_exp hJ) H hH hUnit hPacket S c hS

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.packet_frequency_band_energy_le
