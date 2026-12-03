import BandDensityScale
import FrequencyBandPartition
import LocalDensityVariation
import PacketCellScale
import PacketSubgaussian
import PolynomialEnergyVariation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- Relaxing the raw half-height threshold costs a fixed exponential factor
in the density on each dyadic cell. -/
theorem packet_slack_dyadic_cell_measure_le_exp {m J : ℕ} (hJ : 25 * J ≤ 12 * m)
    (i : ℤ) (slack : ℝ) :
    (2 : ℝ) ^ J * volume.real ({t : ℝ | (m : ℝ) / 2 - slack < packet m t} ∩
      Set.Icc ((i : ℝ) / (2 : ℝ) ^ J) (((i : ℝ) + 1) / (2 : ℝ) ^ J)) ≤
    Real.exp (slack / 50 - (m : ℝ) / 5000) := by
  have hJm : J ≤ m := by omega
  have hJR : 25 * (J : ℝ) ≤ 12 * (m : ℝ) := by exact_mod_cast hJ
  calc
    _ ≤ volume.real ({t : ℝ | (m : ℝ) / 2 - slack - J < packet (m - J) t} ∩ Set.Icc 0 1) :=
      packet_dyadic_cell_measure_le hJm i ((m : ℝ) / 2 - slack)
    _ ≤ Real.exp (((m - J : ℕ) : ℝ) * ((1 / 50 : ℝ) ^ 2 / 2) -
        (1 / 50 : ℝ) * ((m : ℝ) / 2 - slack - J)) :=
      packet_superlevel_measure_le_exp _ _ _ (by norm_num)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub hJm]
      norm_num
      linarith only [hJR, Nat.cast_nonneg (α := ℝ) J]

/-- The variation estimate at reciprocal bandwidth also applies to the
relaxed packet window. -/
theorem relaxed_packet_frequency_band_energy_le {m J : ℕ} (hJ : 25 * J ≤ 12 * m) (slack : ℝ)
    (S : Finset ℕ) (c : ℕ → ℂ) (hS : ∀ k ∈ S, k ≤ 2 ^ J) :
    (∫ t in relaxedHalfPacketWindow m slack, ‖residualPolynomial S c t‖ ^ 2) ≤
      (1 + 4 * Real.pi) * Real.exp (slack / 50 - (m : ℝ) / 5000) * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  let K : ℕ := 2 ^ J
  let H := relaxedHalfPacketWindow m slack
  let δ := Real.exp (slack / 50 - (m : ℝ) / 5000)
  have hK : 0 < K := pow_pos (by decide) _
  have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hH : MeasurableSet H := measurableSet_Ioc.inter
    (isOpen_lt continuous_const (by unfold packet; fun_prop)).measurableSet
  have hMass (i : ℕ) (_ : i < K) : volume.real (H ∩ periodCell K i) ≤ δ * (1 / (K : ℝ)) := by
    let A := {t : ℝ | (m : ℝ) / 2 - slack < packet m t} ∩
      Set.Icc ((i : ℝ) / (K : ℝ)) (((i : ℝ) + 1) / K)
    have hInc : H ∩ periodCell K i ⊆ A := by
      intro t ht
      refine ⟨ht.1.2, ht.2.1.le, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using ht.2.2
    have hA : volume.real A ≤ δ / (K : ℝ) := by
      apply (le_div_iff₀ hKR).mpr
      rw [mul_comm]
      simpa only [K, A, δ, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast] using
        packet_slack_dyadic_cell_measure_le_exp hJ (i : ℤ) slack
    have hFinite : volume A ≠ ⊤ :=
      ((measure_mono (Set.inter_subset_right :
        A ⊆ Set.Icc ((i : ℝ) / (K : ℝ)) (((i : ℝ) + 1) / K))).trans_lt measure_Icc_lt_top).ne
    rw [← div_eq_mul_one_div]
    exact (measureReal_mono hInc hFinite).trans hA
  have h := setIntegral_le_of_grid_density_and_variation hK hH
    (Set.inter_subset_left : H ⊆ Set.Ioc (0 : ℝ) 1)
    (continuous_polynomialEnergyDerivative S c) (hasDerivAt_polynomial_energy S c)
    (fun t => sq_nonneg _) hMass
  have hParse : (∫ t in (0 : ℝ)..1, ‖residualPolynomial S c t‖ ^ 2) =
      ∑ k ∈ S, ‖c k‖ ^ 2 := by simp_rw [residualPolynomial_eq_sum, finite_polynomial_parseval]
  rw [hParse] at h
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (polynomial_energy_variation_le hK S c hS) (by positivity))).trans_eq ?_)
  change δ * _ + (δ * (1 / (K : ℝ))) * (4 * Real.pi * (K : ℝ) * _) = (1 + 4 * Real.pi) * δ * _
  field_simp

/-- A continuous weight bounded by one on the relaxed window and by `η`
outside it costs the relaxed-window energy plus `η` times Parseval. -/
theorem weighted_relaxed_packet_frequency_band_energy_le {m J : ℕ} (hJ : 25 * J ≤ 12 * m)
    (slack η : ℝ) (hη : 0 ≤ η) (w : ℝ → ℝ) (hwC : Continuous w)
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hOutside : ∀ t, packet m t ≤ (m : ℝ) / 2 - slack → w t ≤ η)
    (S : Finset ℕ) (c : ℕ → ℂ) (hS : ∀ k ∈ S, k ≤ 2 ^ J) :
    (∫ t in (0 : ℝ)..1, w t * ‖residualPolynomial S c t‖ ^ 2) ≤
      ((1 + 4 * Real.pi) * Real.exp (slack / 50 - (m : ℝ) / 5000) + η) *
        ∑ k ∈ S, ‖c k‖ ^ 2 := by
  let A := {t : ℝ | (m : ℝ) / 2 - slack < packet m t}
  let F (t : ℝ) := ‖residualPolynomial S c t‖ ^ 2
  have hF : Continuous F := by
    simp only [F, residualPolynomial_eq_sum]
    fun_prop
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const (by unfold packet; fun_prop)).measurableSet
  have hIntF : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable ..
  have hIntA : IntervalIntegrable (A.indicator F) volume 0 1 :=
    ⟨hIntF.1.indicator hA, hIntF.2.indicator hA⟩
  have hIntη : IntervalIntegrable (fun t => η * F t) volume 0 1 :=
    (continuous_const.mul hF).intervalIntegrable ..
  have hMask : (∫ t in (0 : ℝ)..1, A.indicator F t) = ∫ t in relaxedHalfPacketWindow m slack, F t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator hA, Measure.restrict_restrict hA]
    simp only [relaxedHalfPacketWindow, A, Set.inter_comm]
  have hParse : (∫ t in (0 : ℝ)..1, F t) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    simpa only [F, residualPolynomial_eq_sum] using finite_polynomial_parseval S c
  change (∫ t in (0 : ℝ)..1, w t * F t) ≤ _
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, A.indicator F t + η * F t := by
      apply intervalIntegral.integral_mono_on zero_le_one ((hwC.mul hF).intervalIntegrable ..)
        (hIntA.add hIntη)
      intro t _
      have hFt : 0 ≤ F t := sq_nonneg _
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht]
        exact ((mul_le_mul_of_nonneg_right (hw t).2 hFt).trans_eq (one_mul _)).trans
          (le_add_of_nonneg_right (mul_nonneg hη hFt))
      · rw [Set.indicator_of_notMem ht, zero_add]
        exact mul_le_mul_of_nonneg_right (hOutside t (le_of_not_gt ht)) hFt
    _ = (∫ t in relaxedHalfPacketWindow m slack, F t) + η * ∑ k ∈ S, ‖c k‖ ^ 2 := by
      rw [intervalIntegral.integral_add hIntA hIntη, intervalIntegral.integral_const_mul, hMask, hParse]
    _ ≤ _ := (add_le_add (relaxed_packet_frequency_band_energy_le hJ slack S c hS) le_rfl).trans_eq
      (by ring)

/-- For the packet bandwidth, all of the weighted block energies add up
to at most `n ^ (-1/20000)` times the full coefficient energy. -/
theorem eventually_weighted_fejer_frequencyBand_energy_sum_le :
    ∀ᶠ n : ℕ in atTop,
      ∀ w : ℝ → ℝ, Continuous w → (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n : ℝ) / 2 - 2 →
          w t ≤ (n : ℝ) ^ (-(1 / 10) : ℝ)) →
        ∀ c : ℕ → ℂ,
          let R := packetBandRadius n
          (∑ b ∈ range (n / R + 1), ∫ t in (0 : ℝ)..1,
            w t * ‖residualPolynomial (frequencyBandIndices n R b) c t‖ ^ 2) ≤
            (n : ℝ) ^ (-(1 / 20000) : ℝ) * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2 := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20000)).comp hNat).eventually_ge_atTop
    (Real.exp (2 / 50 : ℝ) + 1)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_packet_band_density_scale, hGrow]
    with n hn hDensity hLarge
  intro w hwC hw hOutside c R
  let η := (n : ℝ) ^ (-(1 / 10) : ℝ)
  let M := (1 + 4 * Real.pi) * Real.exp (2 / 50 - (length n : ℝ) / 5000) + η
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hR : 0 < R := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hScale : M ≤ (n : ℝ) ^ (-(1 / 20000) : ℝ) := by
    have hExp : (1 + 4 * Real.pi) * Real.exp (2 / 50 - (length n : ℝ) / 5000) =
        Real.exp (2 / 50 : ℝ) * ((1 + 4 * Real.pi) * Real.exp (-(length n : ℝ) / 5000)) := by
      rw [show (2 / 50 : ℝ) - (length n : ℝ) / 5000 = 2 / 50 + (-(length n : ℝ) / 5000) by ring,
        Real.exp_add]
      ring
    have hη : η ≤ (n : ℝ) ^ (-(1 / 10000) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    calc
      _ ≤ Real.exp (2 / 50 : ℝ) * (n : ℝ) ^ (-(1 / 10000) : ℝ) +
          (n : ℝ) ^ (-(1 / 10000) : ℝ) := by
        dsimp only [M]
        rw [hExp]
        exact add_le_add (mul_le_mul_of_nonneg_left hDensity (Real.exp_pos _).le) hη
      _ = (Real.exp (2 / 50 : ℝ) + 1) * (n : ℝ) ^ (-(1 / 10000) : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (1 / 20000 : ℝ) * (n : ℝ) ^ (-(1 / 10000) : ℝ) :=
        mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hBlock (b : ℕ) :
      (∫ t in (0 : ℝ)..1, w t * ‖residualPolynomial (frequencyBandIndices n R b) c t‖ ^ 2) ≤
        M * ∑ s ∈ frequencyBandOffsets n R b, ‖c (b * R + s)‖ ^ 2 := by
    simp_rw [norm_frequencyBandPolynomial_eq_norm_base n R b hR c]
    apply weighted_relaxed_packet_frequency_band_energy_le (packetBandIndex_admissible n) 2 η
      (by positivity) w hwC hw hOutside (frequencyBandOffsets n R b) (fun s => c (b * R + s))
    intro s hs
    exact (Finset.mem_range.mp (Finset.mem_filter.mp hs).1).le
  calc
    _ ≤ ∑ b ∈ range (n / R + 1), M * ∑ s ∈ frequencyBandOffsets n R b, ‖c (b * R + s)‖ ^ 2 :=
      Finset.sum_le_sum (fun b _ => hBlock b)
    _ = M * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2 := by
      rw [← Finset.mul_sum, sum_frequencyBandOffsets_eq n R hR (fun k => ‖c k‖ ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.packet_slack_dyadic_cell_measure_le_exp
#print axioms Goldbach.PrivateResearch.eventually_weighted_fejer_frequencyBand_energy_sum_le
