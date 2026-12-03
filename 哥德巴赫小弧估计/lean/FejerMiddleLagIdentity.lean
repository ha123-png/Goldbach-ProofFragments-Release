import WeightedProductGram
import FejerSpectrumCover
import FejerPrimeBlockBudgets
import SeparatedPrimeCorrelation
import BandDensityScale

open MeasureTheory Filter Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The signed terms with distant large primes and nonadjacent product
bands, retaining exactly the Fourier moments inside the finite bandwidth. -/
noncomputable def fejerMiddleLagSum (n W M : ℕ) (J : Finset ℕ) : ℝ :=
  let R := packetBandRadius n
  let U := longBlockPrimes n ×ˢ range (n/R+1)
  let c := fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ)
  ∑ i ∈ U, ∑ j ∈ U.filter (fun j : ℕ × ℕ =>
    (sharpPrimeCorrelationRadius n : ℤ) < |(i.1 : ℤ)-(j.1 : ℤ)| ∧
      1 < |(i.2 : ℤ)-(j.2 : ℤ)|),
    ∑ k ∈ jointSupport n i.1 R i.2, ∑ l ∈ (jointSupport n j.1 R j.2).filter
      (fun l : ℕ => |(k:ℤ)-(l:ℤ)| ≤ 64*((M:ℤ)-1)),
      (c k * conj (c l) * intervalWeightFourierMoment (shiftedFejerPowerSum M J 64)
        ((k:ℤ)-(l:ℤ))).re

private theorem card_near_integer_indices (S : Finset ℕ) (p r : ℕ) :
    (S.filter (fun j : ℕ => |(p:ℤ)-(j:ℤ)| ≤ (r:ℤ))).card ≤ 2*r+1 := by
  have hi : S.filter (fun j : ℕ => |(p:ℤ)-(j:ℤ)| ≤ (r:ℤ)) ⊆ Finset.Icc (p-r) (p+r) := by
    intro j hj
    obtain ⟨hl,hh⟩ := abs_le.mp (mem_filter.mp hj).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := card_le_card hi
  rw [Nat.card_Icc] at hc
  omega

/-- Exact removal of the prime diagonals and all coefficient lags beyond
the bandwidth, with a separate cost for correlations of adjacent bands. -/
theorem fejer_energy_le_middleLagSum (n W M : ℕ) (J : Finset ℕ) (hM : 0 < M)
    (hLarge : ∀ p ∈ longBlockPrimes n, 64*((M:ℤ)-1) < (p:ℤ)) :
    let w := shiftedFejerPowerSum M J 64
    let R := packetBandRadius n
    let c := fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ)
    energyOnPeriod w (compositePrimeSpectrum n W) ≤
      4*(2*(sharpPrimeCorrelationRadius n:ℝ)+1)*
        ((∫ t in (0:ℝ)..1, w t)*(∑ k ∈ range (n+1), ‖c k‖^2)) +
      3*(∑ b ∈ range (n/R+1), energyOnPeriod w (residualPolynomial (frequencyBandIndices n R b) c)) +
      fejerMiddleLagSum n W M J := by
  let w := shiftedFejerPowerSum M J 64
  let R := packetBandRadius n
  let S := longBlockPrimes n
  let T := range (n/R+1)
  let d := 2*sharpPrimeCorrelationRadius n+1
  let P (p r : ℕ) := |(p:ℤ)-(r:ℤ)| ≤ (sharpPrimeCorrelationRadius n:ℤ)
  let B (b c : ℕ) := |(b:ℤ)-(c:ℤ)| ≤ 1
  let F (i : ℕ × ℕ) := jointBlock n W i.1 R i.2
  have hd (p : ℕ) : (S.filter (P p)).card ≤ d := card_near_integer_indices S p _
  have hdin (p : ℕ) : (S.filter (fun r => P r p)).card ≤ d := by
    simpa only [P, abs_sub_comm (p:ℤ)] using hd p
  have hb (b : ℕ) : (T.filter (B b)).card ≤ 3 := card_adjacent_frequency_bands_le_three T b
  have hbin (b : ℕ) : (T.filter (fun c => B c b)).card ≤ 3 := by
    simpa only [B, abs_sub_comm (b:ℤ)] using hb b
  have h := weighted_product_energy_le S T P B d 3 F w (fejer_weight_continuous M J)
    (fun t => (fejer_weight_between_zero_and_grid hM J t).1) (fun i => continuous_jointBlock ..)
    (fun p _ => hd p) (fun p _ => hdin p) (fun b _ => hb b) (fun b _ => hbin b)
  have hTotal (t : ℝ) : (∑ i ∈ S ×ˢ T, F i t) = compositePrimeSpectrum n W t := by
    rw [Finset.sum_product]
    simp only [F,T,sum_jointBlock_over_bands]
    exact (compositePrimeSpectrum_eq_sum_blocks n W t).symm
  have hCross (i j : ℕ × ℕ) : gramOnPeriod w (F i) (F j) =
      ∑ k ∈ jointSupport n i.1 R i.2, ∑ l ∈ (jointSupport n j.1 R j.2).filter
        (fun l : ℕ => |(k:ℤ)-(l:ℤ)| ≤ 64*((M:ℤ)-1)),
        ((asymmetricUnitLongPrimeCoeff n W k:ℂ) * conj (asymmetricUnitLongPrimeCoeff n W l:ℂ) *
          intervalWeightFourierMoment w ((k:ℤ)-(l:ℤ))).re :=
    integral_fejerPow64_cross_residual_eq_filtered M J _ _ _ _
  simp_rw [hTotal,hCross] at h
  simp only [F,T,S,sum_jointBlock_over_bands,sum_jointBlock_over_primes,energyOnPeriod,
    w,Finset.sum_product,sum_fejerPow64_longPrimeBlock_eq_mean_mul n W M J hLarge,
    sum_fejerPow64_jointBlock_eq_mean_mul n W M R J hLarge, P, B, not_le] at h
  refine h.trans_eq ?_
  simp only [fejerMiddleLagSum,energyOnPeriod,d,R,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,Finset.sum_product]
  ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.fejer_energy_le_middleLagSum
