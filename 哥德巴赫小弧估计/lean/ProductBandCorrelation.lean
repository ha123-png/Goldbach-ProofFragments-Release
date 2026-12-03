import BandDensityScale
import FrequencyBandPartition
import PacketFrequencyBandEnergy
import SparseBlockCorrelations
import VaughanLongPrimeDiagonal
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

/-- A block of the actual, untranslated Fourier polynomial, at any starting
frequency and with the sharp upper endpoint retained. -/
theorem packet_product_frequencyBand_energy_le {m J : ℕ} (hJ : 25 * J ≤ 12 * m)
    (H : Set ℝ) (hH : MeasurableSet H) (hUnit : H ⊆ Set.Ioc (0 : ℝ) 1)
    (hPacket : ∀ t ∈ H, (m : ℝ) / 2 < ImprovedPacketTail.packet m t)
    (n R b : ℕ) (hR : 0 < R) (hRj : R ≤ 2 ^ J) (c : ℕ → ℂ) :
    (∫ t in H, ‖residualPolynomial (frequencyBandIndices n R b) c t‖ ^ 2) ≤
      (1 + 4 * Real.pi) * Real.exp (-(m : ℝ) / 5000) *
        ∑ s ∈ frequencyBandOffsets n R b, ‖c (b * R + s)‖ ^ 2 := by
  have hSupport : ∀ s ∈ frequencyBandOffsets n R b, s ≤ 2 ^ J := by
    intro s hs
    exact (Finset.mem_range.mp (Finset.mem_filter.mp hs).1).le.trans hRj
  simp_rw [norm_frequencyBandPolynomial_eq_norm_base n R b hR c]
  exact packet_frequency_band_energy_le hJ H hH hUnit hPacket
    (frequencyBandOffsets n R b) (fun s => c (b * R + s)) hSupport

/-- The bound sums over the whole sharp partition without an extra block
count in the coefficient budget. -/
theorem packet_product_frequencyBand_energy_sum_le {m J : ℕ} (hJ : 25 * J ≤ 12 * m)
    (H : Set ℝ) (hH : MeasurableSet H) (hUnit : H ⊆ Set.Ioc (0 : ℝ) 1)
    (hPacket : ∀ t ∈ H, (m : ℝ) / 2 < ImprovedPacketTail.packet m t)
    (n R : ℕ) (hR : 0 < R) (hRj : R ≤ 2 ^ J) (c : ℕ → ℂ) :
    (∑ b ∈ range (n / R + 1), ∫ t in H, ‖residualPolynomial (frequencyBandIndices n R b) c t‖ ^ 2) ≤
      (1 + 4 * Real.pi) * Real.exp (-(m : ℝ) / 5000) * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2 := by
  calc
    _ ≤ ∑ b ∈ range (n / R + 1), (1 + 4 * Real.pi) * Real.exp (-(m : ℝ) / 5000) *
          ∑ s ∈ frequencyBandOffsets n R b, ‖c (b * R + s)‖ ^ 2 :=
      Finset.sum_le_sum (fun b _ => packet_product_frequencyBand_energy_le hJ H hH hUnit hPacket
        n R b hR hRj c)
    _ = _ := by
      rw [← Finset.mul_sum, sum_frequencyBandOffsets_eq n R hR (fun k => ‖c k‖ ^ 2)]

/-- Both the individual and total block energies have the same power saving
at the packet sampling width. The estimates apply to any measurable subset of
the half-height packet. -/
theorem eventually_product_frequencyBand_energy_le :
    ∀ᶠ n : ℕ in atTop,
      ∀ (H : Set ℝ), MeasurableSet H → H ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
        ∀ c : ℕ → ℂ,
          let R := packetBandRadius n
          let M := (n : ℝ) ^ (-(1 / 10000) : ℝ)
          (∀ b : ℕ, (∫ t in H, ‖residualPolynomial (frequencyBandIndices n R b) c t‖ ^ 2) ≤
            M * ∑ s ∈ frequencyBandOffsets n R b, ‖c (b * R + s)‖ ^ 2) ∧
          (∑ b ∈ range (n / R + 1), ∫ t in H, ‖residualPolynomial (frequencyBandIndices n R b) c t‖ ^ 2) ≤
            M * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2 := by
  filter_upwards [eventually_packet_band_density_scale, eventually_packet_band_radius_scale]
    with n hScale hRadius
  intro H hH hSubset c R M
  have hUnit : H ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht => (hSubset ht).1
  have hPacket : ∀ t ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
      ImprovedPacketTail.packet (ImprovedPacketTail.length n) t := fun t ht => (hSubset ht).2
  have hR : 0 < R := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hRj : R ≤ 2 ^ packetBandIndex n := le_rfl
  obtain ⟨_, _, hJ⟩ := hRadius
  refine ⟨?_, ?_⟩
  · intro b
    exact (packet_product_frequencyBand_energy_le hJ H hH hUnit hPacket n R b hR hRj c).trans
      (mul_le_mul_of_nonneg_right hScale (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (packet_product_frequencyBand_energy_sum_le hJ H hH hUnit hPacket n R hR hRj c).trans
      (mul_le_mul_of_nonneg_right hScale (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The sum over ordered adjacent blocks, including the diagonal, with the
absolute real part taken separately for each integral. -/
noncomputable def adjacentFrequencyBandCorrelation (n R : ℕ) (H : Set ℝ) (c : ℕ → ℂ) : ℝ :=
  let F (b : ℕ) := residualPolynomial (frequencyBandIndices n R b) c
  let S := range (n / R + 1)
  ∑ b ∈ S, ∑ d ∈ S.filter (fun d : ℕ => |(b : ℤ) - (d : ℤ)| ≤ 1),
    |(∫ t in H, F b t * conj (F d t)).re|

private theorem card_adjacent_including_self_le (S : Finset ℕ) (b : ℕ) :
    (S.filter (fun d : ℕ => |(b : ℤ) - (d : ℤ)| ≤ 1)).card ≤ 3 := by
  refine (Finset.card_le_card (t := Finset.Icc (b - 1) (b + 1)) ?_).trans ?_
  · intro d hd
    obtain ⟨_, hAbs⟩ := Finset.mem_filter.mp hd
    obtain ⟨hLow, hHigh⟩ := abs_le.mp hAbs
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Nat.card_Icc]
    omega

/-- The graph estimate applies to the original frequency blocks, before
demodulation. A self-edge and the two nearest neighbors are allowed. -/
theorem adjacentFrequencyBandCorrelation_le (n R : ℕ) (H : Set ℝ)
    (hUnit : H ⊆ Set.Ioc (0 : ℝ) 1) (c : ℕ → ℂ) :
    adjacentFrequencyBandCorrelation n R H c ≤
      3 * ∑ b ∈ range (n / R + 1), ∫ t in H, ‖residualPolynomial (frequencyBandIndices n R b) c t‖ ^ 2 := by
  let S := range (n / R + 1)
  let F (b : ℕ) := residualPolynomial (frequencyBandIndices n R b) c
  let adj (b d : ℕ) := |(b : ℤ) - (d : ℤ)| ≤ 1
  have hOut : ∀ b ∈ S, (S.filter (adj b)).card ≤ 3 :=
    fun b _ => card_adjacent_including_self_le S b
  have hIn : ∀ b ∈ S, (S.filter (fun d => adj d b)).card ≤ 3 := by
    intro b _
    simpa only [adj, abs_sub_comm (↑b : ℤ)] using card_adjacent_including_self_le S b
  have hInt : ∀ b ∈ S, Integrable (fun t => ‖F b t‖ ^ 2) (volume.restrict H) := by
    intro b _
    have hC : Continuous (fun t : ℝ => ‖F b t‖ ^ 2) := by
      simp only [F, residualPolynomial_eq_sum]
      fun_prop
    exact (hC.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (hUnit.trans Set.Ioc_subset_Icc_self)
  simpa only [adjacentFrequencyBandCorrelation, S, F, adj, Nat.cast_ofNat] using
    sum_abs_re_integral_mul_conj_le_of_degree (volume.restrict H) S adj 3 F hOut hIn hInt

/-- Uniform little-oh budget for the adjacent-block part of the true long
prime product spectrum, including all self-edges. -/
theorem eventually_adjacent_product_frequencyBand_correlation_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (H : Set ℝ), MeasurableSet H →
      H ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      adjacentFrequencyBandCorrelation n (packetBandRadius n) H
        (fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ)) ≤
        ε * n / (1 + Real.log (n : ℝ)) ^ 2 := by
  filter_upwards [eventually_product_frequencyBand_energy_le,
    eventually_asymmetricUnitLongPrime_diagonal_le (δ := 1 / 10000) (ε := ε / 3)
      (by norm_num) (div_pos hε (by norm_num))] with n hEnergy hMass
  intro W H hH hSubset
  let c := fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ)
  let M := (n : ℝ) ^ (-(1 / 10000) : ℝ)
  have hUnit : H ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht => (hSubset ht).1
  have hDiag := hMass W M (by positivity) le_rfl
  calc
    _ ≤ 3 * (M * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2) :=
      (adjacentFrequencyBandCorrelation_le n (packetBandRadius n) H hUnit c).trans
        (mul_le_mul_of_nonneg_left (hEnergy H hH hSubset c).2 (by norm_num))
    _ ≤ 3 * ((ε / 3) * n / (1 + Real.log (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hDiag (by norm_num)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_product_frequencyBand_energy_le
#print axioms Goldbach.PrivateResearch.eventually_adjacent_product_frequencyBand_correlation_le
