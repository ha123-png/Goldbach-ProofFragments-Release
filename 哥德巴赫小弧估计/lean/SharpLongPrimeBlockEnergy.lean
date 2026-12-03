import LongPrimeBlocks
import PeriodicCellOccupancy
import PacketCellScale

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- On any subset of the strict half-packet in the unit interval, the sum of
the individual long-prime block energies saves the relaxed packet's measure. -/
theorem eventually_sharp_longPrimeBlock_packet_energy :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (H : Set ℝ), H ⊆ Set.Icc (0 : ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∑ p ∈ longBlockPrimes n, ∫ t in H, ‖longPrimeBlock n W p t‖ ^ 2) ≤
        (n : ℝ) ^ (-(3 / 25) : ℝ) *
          (∑ k ∈ Finset.range (n + 1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖ ^ 2) := by
  filter_upwards [eventually_halfPacket_periodic_integral_le] with n hScale
  intro W H hH hPeak
  let m := ImprovedPacketTail.length n
  have hSub : H ≤ᵐ[volume] halfPacketWindow m := by
    filter_upwards [(Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1) (μ := volume))] with t ht
    intro htH
    exact ⟨ht.mpr (hH htH), hPeak t htH⟩
  rw [← sum_longPrimeBlock_parseval, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hp
  let F (t : ℝ) := ‖longPrimeBlock n W p t‖ ^ 2
  have hFc : Continuous F := (continuous_longPrimeBlock n W p).norm.pow 2
  have hFn (t : ℝ) : 0 ≤ F t := sq_nonneg _
  have hPer : Function.Periodic F (1 / (p : ℝ)) := fun t => by
    simp only [F, periodic_longPrimeBlock n W hpPrime.pos t]
  have hInt : IntegrableOn F (halfPacketWindow m) :=
    hFc.continuousOn.integrableOn_Icc.mono_set (fun _ ht => Set.Ioc_subset_Icc_self ht.1)
  change (∫ t in H, F t) ≤ _ * (∫ t in (0 : ℝ)..1, F t)
  calc
    _ ≤ ∫ t in halfPacketWindow m, F t := setIntegral_mono_set hInt (ae_of_all _ hFn) hSub
    _ ≤ _ := hScale p (Finset.mem_Ioc.mp hpRange).1 F hFc hFn hPer

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_sharp_longPrimeBlock_packet_energy
