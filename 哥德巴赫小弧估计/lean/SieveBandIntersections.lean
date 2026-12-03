import LongPrimeBlocks
import FrequencyBandPartition
import PacketCellScale
import Mathlib.Tactic.FunProp

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Frequencies belonging to both one long-prime block and one integer band. -/
def jointSupport (n p R b : ℕ) : Finset ℕ :=
  (primeBlockSupport n p).filter (fun k => k / R = b)

noncomputable def jointBlock (n W p R b : ℕ) : ℝ → ℂ :=
  residualPolynomial (jointSupport n p R b)
    (fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ))

private theorem sum_jointSupport_over_bands {M : Type*} [AddCommMonoid M]
    (n p R : ℕ) (f : ℕ → M) :
    (∑ b ∈ range (n / R + 1), ∑ k ∈ jointSupport n p R b, f k) =
      ∑ k ∈ primeBlockSupport n p, f k := by
  have hMaps : ∀ k ∈ primeBlockSupport n p, k / R ∈ range (n / R + 1) := by
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkn))
  exact Finset.sum_fiberwise_of_maps_to hMaps f

theorem sum_jointBlock_over_bands (n W p R : ℕ) (t : ℝ) :
    (∑ b ∈ range (n / R + 1), jointBlock n W p R b t) = longPrimeBlock n W p t := by
  simp_rw [jointBlock, longPrimeBlock, residualPolynomial_eq_sum]
  exact sum_jointSupport_over_bands n p R _

theorem sum_jointBlock_over_primes (n W R b : ℕ) (t : ℝ) :
    (∑ p ∈ longBlockPrimes n, jointBlock n W p R b t) =
      residualPolynomial (frequencyBandIndices n R b)
        (fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ)) t := by
  simp_rw [jointBlock, residualPolynomial_eq_sum, jointSupport, frequencyBandIndices,
    Finset.sum_filter]
  apply sum_over_long_blocks n W
  intro k hk
  simp [hk]

theorem continuous_jointBlock (n W p R b : ℕ) : Continuous (jointBlock n W p R b) := by
  change Continuous (fun t => jointBlock n W p R b t)
  simp_rw [jointBlock, residualPolynomial_eq_sum]
  fun_prop

theorem periodic_jointBlock (n W R b : ℕ) {p : ℕ} (hp : 0 < p) :
    Function.Periodic (jointBlock n W p R b) (1 / (p : ℝ)) := by
  apply periodic_residualPolynomial_dvd _ _ hp
  intro k hk
  exact (mem_filter.mp (mem_filter.mp hk).1).2.2

theorem jointBlock_parseval (n W p R b : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖jointBlock n W p R b t‖^2) =
      ∑ k ∈ jointSupport n p R b, ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2 := by
  simp_rw [jointBlock, residualPolynomial_eq_sum, finite_polynomial_parseval]

theorem sum_jointBlock_parseval (n W R : ℕ) :
    (∑ p ∈ longBlockPrimes n, ∑ b ∈ range (n / R + 1),
      ∫ t in (0 : ℝ)..1, ‖jointBlock n W p R b t‖^2) =
      ∑ k ∈ range (n + 1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2 := by
  simp_rw [jointBlock_parseval, sum_jointSupport_over_bands]
  apply sum_over_long_blocks n W
  intro k hk
  simp [hk]

/-- The diagonal energies of the individual joint blocks retain the sharp
half-packet saving, uniformly in the sieve cutoff and band width. -/
theorem eventually_jointBlock_packet_energy :
    ∀ᶠ n : ℕ in atTop, ∀ (W R : ℕ) (H : Set ℝ), H ⊆ Set.Icc (0 : ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∑ p ∈ longBlockPrimes n, ∑ b ∈ range (n / R + 1),
        ∫ t in H, ‖jointBlock n W p R b t‖^2) ≤
        (n : ℝ)^(-(3/25) : ℝ) *
          (∑ k ∈ range (n + 1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2) := by
  filter_upwards [eventually_halfPacket_periodic_integral_le] with n hScale
  intro W R H hH hPeak
  let m := ImprovedPacketTail.length n
  have hSub : H ≤ᵐ[volume] halfPacketWindow m := by
    filter_upwards [(Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1) (μ := volume))] with t ht
    intro htH
    exact ⟨ht.mpr (hH htH), hPeak t htH⟩
  rw [← sum_jointBlock_parseval, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hp
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  let F (t : ℝ) := ‖jointBlock n W p R b t‖^2
  have hFc : Continuous F := (continuous_jointBlock n W p R b).norm.pow 2
  have hFn (t : ℝ) : 0 ≤ F t := sq_nonneg _
  have hPer : Function.Periodic F (1 / (p : ℝ)) := fun t => by
    simp only [F, periodic_jointBlock n W R b hpPrime.pos t]
  have hInt : IntegrableOn F (halfPacketWindow m) :=
    hFc.continuousOn.integrableOn_Icc.mono_set (fun _ ht => Set.Ioc_subset_Icc_self ht.1)
  change (∫ t in H, F t) ≤ _ * (∫ t in (0 : ℝ)..1, F t)
  calc
    _ ≤ ∫ t in halfPacketWindow m, F t := setIntegral_mono_set hInt (ae_of_all _ hFn) hSub
    _ ≤ _ := hScale p (Finset.mem_Ioc.mp hpRange).1 F hFc hFn hPer

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_jointBlock_over_primes
#print axioms Goldbach.PrivateResearch.sum_jointBlock_parseval
#print axioms Goldbach.PrivateResearch.eventually_jointBlock_packet_energy
