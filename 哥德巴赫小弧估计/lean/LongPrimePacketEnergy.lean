import LongPrimeBlocks
import PacketSamplingScale
import PacketLevelComponents
import Mathlib.Tactic.FunProp

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Restricted second moments of all individual large-prime blocks, including
every correlation between products with the same large prime divisor. -/
theorem eventually_longPrimeBlock_packet_energy :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (H : Set ℝ), H ⊆ Set.Icc (0:ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ)/2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∑ p ∈ longBlockPrimes n, ∫ t in H, ‖longPrimeBlock n W p t‖^2) ≤
        (n : ℝ)^(-(1/50) : ℝ) *
          (∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2) := by
  filter_upwards [eventually_halfPacket_sampling_scale] with n hScale
  intro W H hH hPeak
  let m := ImprovedPacketTail.length n
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Nat.log 2 n / 2))
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hMask : halfPacketWindow m = Set.Ioc (0:ℝ) 1 ∩ pureHalfPacketMask m := by
    apply congrArg (Set.inter _)
    ext t
    change (m : ℝ)/2 < ImprovedPacketTail.packet m t ↔
      (1/2 : ℝ) < ImprovedPacketTail.packet m t / m
    rw [lt_div_iff₀ hmR]
    constructor <;> intro ht <;> linarith only [ht]
  obtain ⟨A,r,hCard,hRange,hDis,hEq⟩ := pureHalfPacketMask_exists_intervals hm
  rw [← hMask] at hEq
  have hSub : H ≤ᵐ[volume] halfPacketWindow m := by
    filter_upwards [(Ioc_ae_eq_Icc (a := (0:ℝ)) (b := 1) (μ := volume))] with t ht
    intro hmem
    exact ⟨ht.mpr (hH hmem),hPeak t hmem⟩
  rw [← sum_longPrimeBlock_parseval, Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  let F (t : ℝ) := ‖longPrimeBlock n W p t‖^2
  have hFc : Continuous F := (continuous_longPrimeBlock n W p).norm.pow 2
  have hFn (t : ℝ) : 0 ≤ F t := sq_nonneg _
  have hp₀ := (mem_filter.mp hp).2.pos
  have hPer : Function.Periodic F (1/(p : ℝ)) := fun t => by
    simp only [F, periodic_longPrimeBlock n W hp₀ t]
  have hCardR : (A.card : ℝ) ≤ 2 * (2 : ℝ)^(m+1) + 4 := by
    have hc : (A.card : ℝ) ≤ 1 + 2 * (2 : ℝ)^(m+1) := by exact_mod_cast hCard
    linarith
  have hMono : IntegrableOn F (halfPacketWindow m) := hFc.continuousOn.integrableOn_Icc.mono_set
    (fun _ ht => Set.Ioc_subset_Icc_self ht.1)
  change (∫ t in H, F t) ≤ _ * (∫ t in (0:ℝ)..1, F t)
  calc
    _ ≤ ∫ t in halfPacketWindow m, F t := setIntegral_mono_set hMono (ae_of_all _ hFn) hSub
    _ ≤ _ := periodic_mask_integral_le hp₀ hFc hFn hPer A id r
      (fun a ha => (hRange a ha).2.1.le) hDis hEq
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((add_le_add le_rfl (div_le_div_of_nonneg_right hCardR (Nat.cast_nonneg p))).trans
        (hScale p (mem_Ioc.mp (mem_filter.mp hp).1).1))
      (intervalIntegral.integral_nonneg zero_le_one (fun t _ => hFn t))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_longPrimeBlock_packet_energy
