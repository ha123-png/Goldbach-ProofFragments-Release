import FrozenLongGaussAggregation

open Finset
open BombieriVinogradov.LargeSieve
  (additivePhase characterParseval_normSq sum_units_eq_sum_residues unitCharacterSum)
open DyadicMixedB4GaussLift (stdAddChar_mul_nat_fraction)
open DyadicMixedB4RamanujanCharacters (unit_character_expansion unit_twisted_gauss)
open DyadicMixedB4RamanujanError (norm_stdAddChar_eq_one)
open DyadicMixedB4DualCharacter (dual_parseval)

namespace Goldbach.PrivateResearch

/-- The real retained prime spectrum after removing the primes that divide the
row modulus. The other primes remain at the same rational center. -/
noncomputable def staticRetainedUnitPrimeSpectrum (n q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  ∑ p ∈ (cubeRetainedPrimes n).filter (fun p => ¬ p ∣ q),
    (Real.log p : ℂ) * ZMod.stdAddChar ((p : ZMod q) * a)

theorem frozenCubePrimeLogSeries_sub_unitSpectrum_norm_le (n : ℕ) {q : ℕ} [NeZero q] (a : ℕ) :
    ‖frozenCubePrimeLogSeries n ((a : ℝ) / q) -
      staticRetainedUnitPrimeSpectrum n q (a : ZMod q)‖ ≤ Real.log q := by
  rw [frozenCubePrimeLogSeries_eq_retained, residualPolynomial_eq_sum]
  have hphase (p : ℕ) :
      Complex.exp (((2 * Real.pi * ((p : ℝ) * ((a : ℝ) / q)) : ℝ) : ℂ) * Complex.I) =
        ZMod.stdAddChar ((p : ZMod q) * (a : ZMod q)) := by
    rw [stdAddChar_mul_nat_fraction, additivePhase, circleMap_zero, Complex.ofReal_one, one_mul]
    congr 2
    ring
  simp_rw [hphase]
  unfold staticRetainedUnitPrimeSpectrum
  have hSplit := sum_filter_add_sum_filter_not (cubeRetainedPrimes n) (fun p : ℕ => p ∣ q)
    (fun p => (Real.log p : ℂ) * ZMod.stdAddChar ((p : ZMod q) * (a : ZMod q)))
  rw [← hSplit, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, norm_stdAddChar_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg _)] using
    retainedPrime_nonunit_log_mass_le n q (NeZero.pos q)

private theorem stdAddChar_unit_product_expansion {q : ℕ} [NeZero q] (a p : (ZMod q)ˣ) :
    ZMod.stdAddChar ((p : ZMod q) * (a : ZMod q)) =
      ∑ χ : DirichletCharacter ℂ q,
        (gaussSum χ⁻¹ ZMod.stdAddChar * χ (p : ZMod q) / (q.totient : ℂ)) * χ (a : ZMod q) := by
  classical
  let _ : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  have h := unit_character_expansion
    (fun x : (ZMod q)ˣ => ZMod.stdAddChar ((a : ZMod q) * (x : ZMod q) * ((1 : (ZMod q)ˣ) : ZMod q))) p
  have hw (χ : DirichletCharacter ℂ q) :
      (∑ x : (ZMod q)ˣ, star (χ (x : ZMod q)) * ZMod.stdAddChar ((a : ZMod q) * (x : ZMod q))) =
        χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar := by
    simpa only [Units.val_one, map_one, mul_one] using unit_twisted_gauss χ a 1
  simp only [Units.val_one, mul_one, hw] at h
  rw [mul_comm (p : ZMod q), h, Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- The unit part of the real frozen prime spectrum has the exact additive
Gauss expansion with the induced character sums at the row modulus. -/
theorem staticRetainedUnitPrimeSpectrum_eq_gauss (n : ℕ) {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) :
    staticRetainedUnitPrimeSpectrum n q a =
      ∑ χ : DirichletCharacter ℂ q, (gaussSum χ⁻¹ ZMod.stdAddChar *
        retainedPrimeCharacterSum n χ / (q.totient : ℂ)) * χ (a : ZMod q) := by
  classical
  have hχ (p : ℕ) (hp : p ∈ cubeRetainedPrimes n) : ¬ p ∣ q ↔ IsUnit (p : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, (mem_filter.mp hp).2.1.coprime_iff_not_dvd]
  unfold staticRetainedUnitPrimeSpectrum retainedPrimeCharacterSum
  rw [sum_filter]
  symm
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ p ∈ cubeRetainedPrimes n,
        (Real.log p : ℂ) *
          ((gaussSum χ⁻¹ ZMod.stdAddChar * χ (p : ZMod q) / (q.totient : ℂ)) * χ (a : ZMod q)) := by
      apply sum_congr rfl
      intro χ _
      rw [mul_sum, sum_div, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = ∑ p ∈ cubeRetainedPrimes n, (Real.log p : ℂ) *
        ∑ χ : DirichletCharacter ℂ q,
          (gaussSum χ⁻¹ ZMod.stdAddChar * χ (p : ZMod q) / (q.totient : ℂ)) * χ (a : ZMod q) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      by_cases h : p ∣ q
      · have hnu : ¬ IsUnit (p : ZMod q) := (not_congr (hχ p hp)).mp (by simpa)
        simp only [ite_eq_right (not_not_intro h), MulChar.map_nonunit _ hnu, mul_zero,
          zero_div, zero_mul, sum_const_zero]
      · have hu := (hχ p hp).mp h
        have he := stdAddChar_unit_product_expansion a hu.unit
        rw [IsUnit.unit_spec] at he
        rw [← he, ite_eq_left h]

/-- The full additive synthesis from the original primitive prime character
values before the large-value cutoff. -/
noncomputable def staticRetainedPrimitiveGaussSpectrum (n : ℕ) {q : ℕ} [NeZero q]
    (a : ZMod q) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    (gaussSum χ⁻¹ ZMod.stdAddChar *
      retainedPrimeCharacterSum n χ.primitiveCharacter / (q.totient : ℂ)) * χ a

theorem staticRetainedGauss_norm_square_sum {q : ℕ} [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2) = (q.totient : ℝ) ^ 2 := by
  classical
  have h (χ : DirichletCharacter ℂ q) :
      gaussSum χ ZMod.stdAddChar = unitCharacterSum (fun x : (ZMod q)ˣ => ZMod.stdAddChar (x : ZMod q)) χ := by
    unfold gaussSum unitCharacterSum
    rw [← sum_units_eq_sum_residues χ ZMod.stdAddChar]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [DirichletCharacter.norm_gaussSum_inv, h]
  rw [characterParseval_normSq]
  simp only [norm_stdAddChar_eq_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ZMod.card_units_eq_totient, pow_two]

/-- Restoring the true primitive character coefficients on all rows costs only
logarithmic squared energy per unit, independently of the number of conductors. -/
theorem staticRetainedPrimitiveGaussSpectrum_sub_induced_row_energy_le (n : ℕ) {q : ℕ}
    [NeZero q] :
    (∑ a : ZMod q, ‖staticRetainedPrimitiveGaussSpectrum n a -
      ∑ χ : DirichletCharacter ℂ q, (gaussSum χ⁻¹ ZMod.stdAddChar *
        retainedPrimeCharacterSum n χ / (q.totient : ℂ)) * χ a‖ ^ 2) ≤
      (q.totient : ℝ) * Real.log q ^ 2 := by
  classical
  let C (χ : DirichletCharacter ℂ q) :=
    gaussSum χ⁻¹ ZMod.stdAddChar * (retainedPrimeCharacterSum n χ.primitiveCharacter -
      retainedPrimeCharacterSum n χ) / (q.totient : ℂ)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hExpand (a : ZMod q) : staticRetainedPrimitiveGaussSpectrum n a -
      (∑ χ : DirichletCharacter ℂ q, (gaussSum χ⁻¹ ZMod.stdAddChar *
        retainedPrimeCharacterSum n χ / (q.totient : ℂ)) * χ a) =
      ∑ χ : DirichletCharacter ℂ q, C χ * χ a := by
    unfold staticRetainedPrimitiveGaussSpectrum
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by dsimp [C]; ring
  simp_rw [hExpand]
  rw [dual_parseval univ C, mul_sum]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
          (‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 / (q.totient : ℝ)) * Real.log q ^ 2 := by
      apply sum_le_sum
      intro χ _
      have h := retainedPrimeCharacterSum_changeLevel_sub_norm_le n (NeZero.pos q)
        χ.conductor_dvd_level χ.primitiveCharacter
      rw [χ.changeLevel_primitiveCharacter] at h
      have he : (q.totient : ℝ) * ‖C χ‖ ^ 2 =
          (‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 / (q.totient : ℝ)) *
            ‖retainedPrimeCharacterSum n χ.primitiveCharacter - retainedPrimeCharacterSum n χ‖ ^ 2 := by
        dsimp [C]
        rw [norm_div, norm_mul, Complex.norm_natCast]
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)
    _ = _ := by
      rw [← sum_mul, ← sum_div, staticRetainedGauss_norm_square_sum]
      field_simp

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenCubePrimeLogSeries_sub_unitSpectrum_norm_le
#print axioms Goldbach.PrivateResearch.staticRetainedUnitPrimeSpectrum_eq_gauss
#print axioms Goldbach.PrivateResearch.staticRetainedPrimitiveGaussSpectrum_sub_induced_row_energy_le

