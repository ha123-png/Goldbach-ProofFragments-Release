module

public import VaughanProperPowerCoefficient
public import ProperPowerExponent
public import SharpPolynomialParseval
public import SquareDivisorEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The product coefficient of the long part of Vaughan's identity. -/
noncomputable def typeIILongCoeff (U V k : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ dm ∈ k.divisorsAntidiagonal.filter (fun dm => U < dm.1 ∧ V < dm.2),
    vaughanLongMu U dm.1 * w dm.2

noncomputable def typeIILongSpectrum (n U V : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (typeIILongCoeff U V k w : ℂ) *
    Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)

noncomputable def primeOnlyLog (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

theorem longCoeff_sub_prime (U V k : ℕ) :
    typeIILongCoeff U V k ArithmeticFunction.vonMangoldt -
      typeIILongCoeff U V k primeOnlyLog = vaughanProperPowerCoeff U V k := by
  rw [vaughanProperPowerCoeff_eq]
  unfold typeIILongCoeff
  simp only [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro dm _
  by_cases h : U < dm.1 ∧ V < dm.2
  · obtain ⟨hu,hv⟩ := h
    by_cases hp : dm.2.Prime <;> simp [hu,hv,hp,primeOnlyLog,ArithmeticFunction.vonMangoldt_apply_prime]
  · by_cases hu : U < dm.1
    · have hv : ¬ V < dm.2 := fun hv => h ⟨hu,hv⟩
      simp [hv]
    · simp [hu]

theorem typeIILong_proper_power_parseval (n U V : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖typeIILongSpectrum n U V ArithmeticFunction.vonMangoldt t -
      typeIILongSpectrum n U V primeOnlyLog t‖^2) =
        ∑ k ∈ range (n + 1), (vaughanProperPowerCoeff U V k)^2 := by
  have h (t : ℝ) :
      typeIILongSpectrum n U V ArithmeticFunction.vonMangoldt t - typeIILongSpectrum n U V primeOnlyLog t =
        ∑ k ∈ range (n+1), (vaughanProperPowerCoeff U V k : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
    unfold typeIILongSpectrum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [← sub_mul, ← Complex.ofReal_sub, longCoeff_sub_prime]
  simp_rw [h]
  rw [sharp_polynomial_parseval]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem typeIILong_prime_replacement_bound (n U V : ℕ) (hu : 1 ≤ U) (huv : U^21 ≤ V) :
    (∫ t in (0 : ℝ)..1, ‖typeIILongSpectrum n U V ArithmeticFunction.vonMangoldt t -
      typeIILongSpectrum n U V primeOnlyLog t‖^2) ≤
        (n : ℝ) * (1 + Real.log n)^3 / (U : ℝ)^5 := by
  rw [typeIILong_proper_power_parseval]
  have hu0 : 0 < (U : ℝ) := Nat.cast_pos.mpr hu
  have hzero : vaughanProperPowerCoeff U V 0 = 0 := by
    have hz := abs_vaughanProperPowerCoeff_le U V 0 hu
    simpa only [Nat.cast_zero, Real.log_zero, mul_zero, abs_nonpos_iff] using hz
  have hs := square_divisor_energy n U V (U^7) (pow_pos hu 7)
    (by simpa only [← pow_mul] using huv) (vaughanProperPowerCoeff U V) hzero
    (fun k _ => abs_vaughanProperPowerCoeff_le U V k hu)
    (fun _ _ hc => square_dvd_of_vaughanProperPowerCoeff_ne_zero hc)
  have hl := Real.log_natCast_nonneg n
  have hSq := pow_le_pow_left₀ hl (show Real.log (n : ℝ) ≤ 1 + Real.log n by linarith) 2
  calc
    _ ≤ _ := hs
    _ = (n : ℝ) * (1 + Real.log n) * (Real.log n)^2 / (U : ℝ)^5 := by
      rw [Nat.cast_pow]
      field_simp [hu0.ne']
    _ ≤ (n : ℝ) * (1 + Real.log n) * (1 + Real.log n)^2 / (U : ℝ)^5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by positivity)) (by positivity)
    _ = _ := by ring

/-- The replacement on the whole circle can pay an arbitrarily small fixed
fraction of the budget for a single residual band. -/
theorem eventually_typeIILong_prime_replacement {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let U := ⌊(n : ℝ)^(1/40 : ℝ)⌋₊
      let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
      (∫ t in (0 : ℝ)..1, ‖typeIILongSpectrum n U V ArithmeticFunction.vonMangoldt t -
        typeIILongSpectrum n U V primeOnlyLog t‖^2) ≤ ε * n / (1 + Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_properPower_log_budget hε] with n hn hBudget
  obtain ⟨hu, huv⟩ := properPower_cutoffs hn
  exact (typeIILong_prime_replacement_bound n _ _ hu huv).trans hBudget

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_typeIILong_prime_replacement
