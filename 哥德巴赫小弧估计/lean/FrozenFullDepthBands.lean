import FrozenNestedGuardBudget
import DyadicLateTraceBand
import FrozenSignedBandScale

open Filter MeasureTheory
namespace Goldbach.PrivateResearch
open ImprovedPacketTail (length packet)

/-- The finer guard inherits every period tested by the coarser dyadic grid. -/
private theorem fine_guard_shallow_period {j k : ℕ} (hjk : j ≤ k) (B : Set ℝ) (t : ℝ) :
    t + 1/(2:ℝ)^(j+1) ∈ dyadicOrbitAvoid k B ↔ t ∈ dyadicOrbitAvoid k B := by
  have h : Function.Periodic (fun u : ℝ => u ∈ dyadicOrbitAvoid k B) (1/(2:ℝ)^(k+1)) :=
    fun u => propext (dyadicOrbitAvoid_step k B u)
  have hm := (h.nat_mul (2^(k-j))) t
  have he : ((2^(k-j) : ℕ) : ℝ)*(1/(2:ℝ)^(k+1)) = 1/(2:ℝ)^(j+1) := by
    push_cast
    have hpow : (2:ℝ)^(k+1) = (2:ℝ)^(k-j)*(2:ℝ)^(j+1) := by rw [←pow_add]; congr 1; omega
    rw [hpow]; field_simp
  simpa only [nsmul_eq_mul,he] using Iff.of_eq hm

/-- A one-sided final reduction to two disjoint types of signed prime differences,
with the absolute energy paid on the discarded rational arcs. -/
theorem eventually_frozen_full_depth_bands (hGRH : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let k := length n
      let D := Set.Ioc (0:ℝ) 1 ∩ primeRowMask n
      let H := dyadicOrbitAvoid k (smallOrbitBase n)
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
        (∫ t in (D ∩ H) ∩ earlyPacketSet j, frozenPrimeCrossResidue n j t) +
        (∫ t in (0:ℝ)..1, (H ∩ latePacketSet k j).indicator
           (fun u => frozenPrimeTrace n j u-frozenPrimeTrace n k u) t) +
        Real.exp (-((k-j : ℕ):ℝ)/8)*(((n:ℝ)+1)*(1+Real.log n)^2) +
        ε*n + (n:ℝ)/(1+Real.log n)^5 := by
  have he : 0 < ε/2 := by positivity
  filter_upwards [eventually_frozen_orbit_arc_energy hGRH he,
    eventually_full_depth_guard_difference hGRH he, eventually_shallowPacketDepth_le]
    with n hShallow hOuter hjk
  let j := shallowPacketDepth n
  let k := length n
  let D := Set.Ioc (0:ℝ) 1 ∩ primeRowMask n
  let B := smallOrbitBase n
  let G := dyadicOrbitAvoid j B
  let H := dyadicOrbitAvoid k B
  let W (t : ℝ) := ‖frozenPrimeSpectrum n t‖^2
  have hD : MeasurableSet D := measurableSet_Ioc.inter (measurable_primeRowMask n)
  have hG : MeasurableSet G := dyadicOrbitAvoid_measurable _ (smallOrbitBase_measurable n)
  have hH : MeasurableSet H := dyadicOrbitAvoid_measurable _ (smallOrbitBase_measurable n)
  have hHG : H ⊆ G := dyadicOrbitAvoid_antitone_depth hjk B
  have hW : Continuous W := by dsimp only [W]; simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]; fun_prop
  have hi (S : Set ℝ) (hS : S ⊆ Set.Icc 0 1) : IntegrableOn W S :=
    hW.continuousOn.integrableOn_Icc.mono_set hS
  have hUnit : D ⊆ Set.Icc 0 1 := Set.inter_subset_left.trans Set.Ioc_subset_Icc_self
  have hSmall : (∫ t in (D ∩ G) \ (D ∩ H), W t) ≤ (ε/2)*(n:ℝ) := by
    have hSub : (D ∩ G) \ (D ∩ H) ⊆ Set.Ioc 0 1 ∩ (G \ H) :=
      fun t ht => ⟨ht.1.1.1, ht.1.2, fun hu => ht.2 ⟨ht.1.1,hu⟩⟩
    exact (setIntegral_mono_set (hi _ (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ ht => hSub ht)).trans (hOuter j)
  have hs := setIntegral_sdiff (f := W) (hD.inter hG) (hi D hUnit) (show D ∩ G ⊆ D from Set.inter_subset_left)
  have hs' := setIntegral_sdiff (f := W) (hD.inter hH) (hi (D ∩ G) (Set.inter_subset_left.trans hUnit))
    (show D ∩ H ⊆ D ∩ G from fun _ h => ⟨h.1,hHG h.2⟩)
  have hd : D \ (D ∩ G) = D \ G := by ext t; simp only [Set.mem_sdiff,Set.mem_inter_iff]; tauto
  rw [hd] at hs
  have hEarly := guarded_prefix_tail_energy (hD.inter hH) hH (n := n) (j := j) (k := k)
    (fun t ht => ⟨ht.1.1,ht.2⟩) (shallowPacketDepth_bounds n).1 hjk (shallowPacketDepth_bounds n).2.1
    (fun t ht => by
      have hHalf := ht.1.2.1.1.2
      have hk : (0:ℝ) < length n := by exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left 1 _)
      have h := (lt_div_iff₀ hk).mp hHalf
      change ((length n:ℝ)/2) < packet (length n) t
      linarith only [h])
    (fine_guard_shallow_period hjk B)
  have hTail := guarded_lateTrace_le hH n hjk
  change (∫ t in D \ G, W t) ≤ (ε/2)*(n:ℝ) at hShallow
  change (∫ t in D, W t) ≤ _
  dsimp only [W] at hs hs' hSmall hShallow ⊢
  linarith only [hEarly,hTail,hs,hs',hSmall,hShallow]

/-- The full real prime energy is bounded by the signed early off-residue
pairs, the late intermediate band, and an arbitrarily small linear error. -/
theorem eventually_frozen_two_signed_bands (hGRH : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let k := length n
      let D := Set.Ioc (0:ℝ) 1 ∩ primeRowMask n
      let H := dyadicOrbitAvoid k (smallOrbitBase n)
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
        (∫ t in (D ∩ H) ∩ earlyPacketSet j, frozenPrimeCrossResidue n j t) +
        (∫ t in (0:ℝ)..1, (H ∩ latePacketSet k j).indicator
          (fun u => frozenPrimeTrace n j u-frozenPrimeTrace n k u) t) + ε*n := by
  have he : 0 < ε/2 := by positivity
  filter_upwards [eventually_frozen_full_depth_bands hGRH he,
    eventually_frozen_signed_band_scale he] with n hb hs
  dsimp only at hb hs ⊢
  linarith only [hb,hs]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozen_full_depth_bands
#print axioms Goldbach.PrivateResearch.eventually_frozen_two_signed_bands
