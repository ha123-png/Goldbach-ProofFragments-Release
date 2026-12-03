import DyadicPrefixTailSplit
import DyadicOrbitIntegral

open MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

/-- A one-sided bound for the high packet using complementary families of
prime differences. Only the late part is enlarged within the periodic guard. -/
theorem guarded_prefix_tail_energy {D G : Set ℝ} (hD : MeasurableSet D)
    (hG : MeasurableSet G) (hDG : D ⊆ Set.Ioc 0 1 ∩ G) {n k j : ℕ}
    (hj : 0 < j) (hjk : j ≤ k)
    (hDepth : 56 * Real.log (1 + Real.log n) ≤ (j : ℝ))
    (hHalf : ∀ t ∈ D, (k : ℝ)/2 < packet k t)
    (hPeriodic : ∀ t : ℝ, t + 1/(2 : ℝ)^(j+1) ∈ G ↔ t ∈ G) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
      (∫ t in D ∩ earlyPacketSet j, frozenPrimeCrossResidue n j t) +
      (∫ t in (0 : ℝ)..1, (G ∩ latePacketSet k j).indicator (frozenPrimeTrace n j) t) +
      (n : ℝ)/(1+Real.log n)^5 := by
  let A := D ∩ earlyPacketSet j
  have hA : MeasurableSet A := hD.inter (earlyPacketSet_measurable j)
  have hAD : A ⊆ D := Set.inter_subset_left
  have hI : D ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self (hDG ht).1
  have hLower : D \ A ⊆ Set.Ioc 0 1 ∩ (G ∩ latePacketSet k j) := by
    intro t ht
    obtain ⟨hUnit,hGuard⟩ := hDG ht.1
    exact ⟨hUnit, hGuard, latePacketSet_of_half hjk (hHalf _ ht.1) (fun he => ht.2 ⟨ht.1,he⟩)⟩
  have hper : Function.Periodic (fun t : ℝ => t ∈ G ∩ latePacketSet k j)
      (1 / ((2^(j+1) : ℕ) : ℝ)) := by
    intro t
    apply propext
    simp only [Nat.cast_pow, Nat.cast_ofNat, Set.mem_inter_iff]
    exact and_congr (hPeriodic t) (latePacketSet_step k j t)
  have hLate := integral_frozenPrimeEnergy_le_periodicTrace (hG.inter (latePacketSet_measurable k j))
    hLower n j hper
  have hf : Continuous (fun t => ‖frozenPrimeSpectrum n t‖^2) := by
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  have hi : IntegrableOn (fun t => ‖frozenPrimeSpectrum n t‖^2) D volume :=
    hf.continuousOn.integrableOn_Icc.mono_set hI
  rw [setIntegral_sdiff hA hi hAD] at hLate
  have hEarly := prefix_energy_le_cross_at_shallow_depth hD hI hj hDepth
  dsimp only [A] at hLate
  linarith only [hEarly,hLate]

/-- Any energy lost by requiring the dyadic translates to avoid the forbidden
arcs is accounted for on the original mask. -/
theorem dyadic_arc_orbit_split {D B : Set ℝ} (hD : MeasurableSet D)
    (hB : MeasurableSet B) (hI : D ⊆ Set.Ioc 0 1) {n k j : ℕ}
    (hj : 0 < j) (hjk : j ≤ k)
    (hDepth : 56 * Real.log (1 + Real.log n) ≤ (j : ℝ))
    (hHalf : ∀ t ∈ D, (k : ℝ)/2 < packet k t) :
    let G := dyadicOrbitAvoid j B
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
      (∫ t in D \ G, ‖frozenPrimeSpectrum n t‖^2) +
      (∫ t in (D ∩ G) ∩ earlyPacketSet j, frozenPrimeCrossResidue n j t) +
      (∫ t in (0 : ℝ)..1, (G ∩ latePacketSet k j).indicator (frozenPrimeTrace n j) t) +
      (n : ℝ)/(1+Real.log n)^5 := by
  dsimp only
  let G := dyadicOrbitAvoid j B
  have hG : MeasurableSet G := dyadicOrbitAvoid_measurable _ hB
  have hA : MeasurableSet (D ∩ G) := hD.inter hG
  have hGuard := guarded_prefix_tail_energy hA hG (fun t ht => ⟨hI ht.1,ht.2⟩) hj hjk hDepth
    (fun t ht => hHalf t ht.1) (dyadicOrbitAvoid_step j B)
  have hf : Continuous (fun t => ‖frozenPrimeSpectrum n t‖^2) := by
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  have hi : IntegrableOn (fun t => ‖frozenPrimeSpectrum n t‖^2) D volume :=
    hf.continuousOn.integrableOn_Icc.mono_set (hI.trans Set.Ioc_subset_Icc_self)
  have hs : D \ G = D \ (D ∩ G) := by ext t; simp only [Set.mem_sdiff,Set.mem_inter_iff]; tauto
  have hEq := setIntegral_sdiff (f := fun t => ‖frozenPrimeSpectrum n t‖^2) hA hi Set.inter_subset_left
  rw [← hs] at hEq
  change (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
    (∫ t in D \ G, ‖frozenPrimeSpectrum n t‖^2) + _ + _ + _
  linarith only [hGuard,hEq]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.dyadic_arc_orbit_split
