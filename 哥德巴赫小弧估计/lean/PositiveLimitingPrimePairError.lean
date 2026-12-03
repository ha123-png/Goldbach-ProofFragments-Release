import FejerMangoldtEulerProduct
import LimitingPrimePairCriterion

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

theorem infiniteMangoldtCorrelation_neg {h : ℤ} (hh : h ≠ 0) :
    infiniteMangoldtCorrelation (-h) = infiniteMangoldtCorrelation h := by
  rw [infiniteMangoldtCorrelation_eq_eulerProduct (neg_ne_zero.mpr hh),
    infiniteMangoldtCorrelation_eq_eulerProduct hh]
  congr 1
  funext p
  rw [hardyLittlewoodLocalFactor_eq (-h) p.property, hardyLittlewoodLocalFactor_eq h p.property,
    Int.natAbs_neg]

theorem conj_infiniteMangoldtCorrelation {h : ℤ} (hh : h ≠ 0) :
    conj (infiniteMangoldtCorrelation h) = infiniteMangoldtCorrelation h := by
  have hProd := hasProd_hardyLittlewoodLocalFactors hh
  have hConj := hProd.map (starRingEnd ℂ) Complex.continuous_conj
  have hFactor (p : {p : ℕ // p.Prime}) :
      conj (hardyLittlewoodLocalFactor h p.val) = hardyLittlewoodLocalFactor h p.val := by
    rw [hardyLittlewoodLocalFactor_eq h p.property]
    by_cases hp : p.val ∣ h.natAbs <;> simp [hp]
  have hFunction : (starRingEnd ℂ) ∘ (fun p : {p : ℕ // p.Prime} => hardyLittlewoodLocalFactor h p.val) =
      (fun p : {p : ℕ // p.Prime} => hardyLittlewoodLocalFactor h p.val) := funext hFactor
  rw [hFunction] at hConj
  exact hConj.unique hProd

private theorem conj_integerFourierPhase_for_pairing (h : ℤ) (t : ℝ) :
    conj (integerFourierPhase h t) = integerFourierPhase (-h) t := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem intervalWeightFourierMoment_neg_eq_conj (w : ℝ → ℝ) (h : ℤ) :
    intervalWeightFourierMoment w (-h) = conj (intervalWeightFourierMoment w h) := by
  symm
  simp only [intervalWeightFourierMoment, intervalIntegral, map_sub, ← integral_conj, map_mul,
    Complex.conj_ofReal, conj_integerFourierPhase_for_pairing]

/-- Positive even shifts in the medium Fejér band, as integer indices. -/
noncomputable def positiveMediumEvenPrimeShifts (n : ℕ) : Finset ℤ :=
  (mediumEvenPrimeShifts n).filter (fun h => 0 < h)

/-- Positive even shifts in the medium Fejér band, as natural indices. -/
noncomputable def positiveMediumEvenPrimeNatShifts (n : ℕ) : Finset ℕ :=
  (Ioc (packetBandRadius n / 2) (64 * (packetFejerMesh n - 1))).filter Even

theorem mem_positiveMediumEvenPrimeNatShifts_iff (n h : ℕ) :
    h ∈ positiveMediumEvenPrimeNatShifts n ↔ (h : ℤ) ∈ positiveMediumEvenPrimeShifts n := by
  have hMesh : 1 ≤ packetFejerMesh n := packetFejerMesh_pos n
  have hBandCast : ((64 * (packetFejerMesh n - 1) : ℕ) : ℤ) =
      64 * ((packetFejerMesh n : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hMesh]
    norm_num
  simp only [positiveMediumEvenPrimeNatShifts, positiveMediumEvenPrimeShifts, mediumEvenPrimeShifts,
    evenFejerShifts, mem_filter, mem_Ioc, mem_Icc, Int.even_natCast,
    abs_of_nonneg (Int.natCast_nonneg h), ← hBandCast]
  constructor
  · rintro ⟨⟨hLo, hHi⟩, hEven⟩
    exact ⟨⟨⟨⟨by omega, by exact_mod_cast hHi⟩, hEven⟩, by exact_mod_cast hLo⟩, by omega⟩
  · rintro ⟨⟨⟨⟨_, hHi⟩, hEven⟩, hLo⟩, _⟩
    exact ⟨⟨by exact_mod_cast hLo, by exact_mod_cast hHi⟩, hEven⟩

private theorem neg_mem_mediumEvenPrimeShifts_iff (n : ℕ) (h : ℤ) :
    -h ∈ mediumEvenPrimeShifts n ↔ h ∈ mediumEvenPrimeShifts n := by
  simp only [mediumEvenPrimeShifts, evenFejerShifts, mem_filter, mem_Icc, abs_neg, even_neg]
  constructor <;> rintro ⟨⟨⟨hLo, hHi⟩, hEven⟩, hCut⟩ <;>
    exact ⟨⟨⟨by omega, by omega⟩, hEven⟩, hCut⟩

private theorem ne_zero_of_mem_mediumEvenPrimeShifts {n : ℕ} {h : ℤ}
    (hh : h ∈ mediumEvenPrimeShifts n) : h ≠ 0 := by
  intro he
  have hLower := (mem_filter.mp hh).2
  rw [he, abs_zero] at hLower
  exact (not_lt_of_ge (Int.natCast_nonneg _)) hLower

private theorem limitingPairSummand_neg (n : ℕ) (J : Finset ℕ) {h : ℤ} (hh : h ≠ 0) :
    let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
    let ρ (k : ℤ) := 1 - plateauLagWeight (packetBandRadius n / 2) k
    let E (k : ℤ) := (oddPrimeLogShift n k : ℂ) -
      ((n : ℂ) - (↑|k| : ℂ)) * infiniteMangoldtCorrelation k
    ρ (-h) * (intervalWeightFourierMoment w (-h) * E (-h)).re =
      ρ h * (intervalWeightFourierMoment w h * E h).re := by
  intro w ρ E
  have hρ : ρ (-h) = ρ h := by
    simp only [ρ, plateauLagWeight, triangularLagWeight, Int.cast_neg, abs_neg]
  have hE : E (-h) = E h := by
    simp only [E, oddPrimeLogShift_neg, abs_neg, infiniteMangoldtCorrelation_neg hh]
  have hConj : conj (E h) = E h := by
    simp only [E, map_sub, map_mul, map_natCast, map_intCast, Complex.conj_ofReal,
      conj_infiniteMangoldtCorrelation hh]
  rw [hρ, hE, intervalWeightFourierMoment_neg_eq_conj]
  calc
    _ = ρ h * (conj (intervalWeightFourierMoment w h) * conj (E h)).re := by rw [hConj]
    _ = _ := by rw [← map_mul, Complex.conj_re]

/-- The two-sided signed error equals twice its restriction to positive even shifts. -/
theorem limitingPrimePairError_eq_two_mul_positive (n : ℕ) (J : Finset ℕ) :
    limitingPrimePairError n J = 2 *
      signedPrimePairErrorWithModel n (packetFejerMesh n) J (positiveMediumEvenPrimeShifts n)
        (fun h => 1 - plateauLagWeight (packetBandRadius n / 2) h) infiniteMangoldtCorrelation := by
  let S := mediumEvenPrimeShifts n
  let P := positiveMediumEvenPrimeShifts n
  let f (h : ℤ) : ℝ := (1 - plateauLagWeight (packetBandRadius n / 2) h) *
    (intervalWeightFourierMoment (shiftedFejerPowerSum (packetFejerMesh n) J 64) h *
      ((oddPrimeLogShift n h : ℂ) - ((n : ℂ) - (↑|h| : ℂ)) * infiniteMangoldtCorrelation h)).re
  change (∑ h ∈ S, f h) = 2 * ∑ h ∈ P, f h
  have hPair : (∑ h ∈ S.filter (fun h => ¬0 < h), f h) = ∑ h ∈ P, f h := by
    apply sum_bij (fun (h : ℤ) _ => -h)
    · intro h hh
      obtain ⟨hS, hNotPos⟩ := mem_filter.mp hh
      have hn := ne_zero_of_mem_mediumEvenPrimeShifts hS
      exact mem_filter.mpr ⟨(neg_mem_mediumEvenPrimeShifts_iff n h).mpr hS, by omega⟩
    · intro h _ k _ hEq
      omega
    · intro h hh
      obtain ⟨hS, hPos⟩ := mem_filter.mp hh
      refine ⟨-h, mem_filter.mpr ⟨(neg_mem_mediumEvenPrimeShifts_iff n h).mpr hS, by omega⟩, neg_neg h⟩
    · intro h hh
      exact (limitingPairSummand_neg n J (ne_zero_of_mem_mediumEvenPrimeShifts (mem_filter.mp hh).1)).symm
  rw [← sum_filter_add_sum_filter_not S (fun h => 0 < h) f, hPair]
  change (∑ h ∈ P, f h) + (∑ h ∈ P, f h) = _
  rw [two_mul]

/-- The same exact reduction with natural shift indices for rectangular prime-pair estimates. -/
theorem limitingPrimePairError_eq_two_mul_positiveNat_sum (n : ℕ) (J : Finset ℕ) :
    limitingPrimePairError n J = 2 *
      ∑ h ∈ positiveMediumEvenPrimeNatShifts n,
        (1 - plateauLagWeight (packetBandRadius n / 2) (h : ℤ)) *
          (intervalWeightFourierMoment (shiftedFejerPowerSum (packetFejerMesh n) J 64) (h : ℤ) *
            ((oddPrimeLogShift n (h : ℤ) : ℂ) - ((n : ℂ) - (h : ℂ)) * infiniteMangoldtCorrelation (h : ℤ))).re := by
  rw [limitingPrimePairError_eq_two_mul_positive]
  congr 1
  unfold signedPrimePairErrorWithModel
  symm
  apply sum_bij (fun (h : ℕ) _ => (h : ℤ))
  · intro h hh
    exact (mem_positiveMediumEvenPrimeNatShifts_iff n h).mp hh
  · intro h _ k _ hEq
    exact_mod_cast hEq
  · intro h hh
    have hPos : 0 < h := (mem_filter.mp hh).2
    have hEq : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hPos.le
    refine ⟨h.toNat, (mem_positiveMediumEvenPrimeNatShifts_iff n _).mpr ?_, hEq⟩
    rwa [hEq]
  · intro h _
    simp only [abs_of_nonneg (Int.natCast_nonneg h), Int.cast_natCast]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.infiniteMangoldtCorrelation_neg
#print axioms Goldbach.PrivateResearch.conj_infiniteMangoldtCorrelation
#print axioms Goldbach.PrivateResearch.intervalWeightFourierMoment_neg_eq_conj
#print axioms Goldbach.PrivateResearch.limitingPrimePairError_eq_two_mul_positive
#print axioms Goldbach.PrivateResearch.limitingPrimePairError_eq_two_mul_positiveNat_sum
