import Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion
import NearRootConductorBound
import PrimeToMangoldt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

namespace Goldbach.PrivateResearch.NearRootConductor

open GoldbachExplicitModeledMajor (kernel phase)
open GoldbachGRHWindow (additiveModel primeLog)
open GoldbachTwistedMellin (additiveWeight)
open Goldbach.PrivateResearch.ConductorProjection (gaussWeight truncate)

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private noncomputable def modulatedPrime (β : ℝ) (k : ℕ) : ℂ :=
  primeLog k * phase ((k : ℝ) * β)

/-- The low-conductor part with the same weights and cutoff as `energy`. -/
noncomputable def lowPart {q : ℕ} [NeZero q]
    (n : ℕ) (a : ZMod q) (L β : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    truncate ((q : ℝ) / L ^ 24) (fun θ => twisted n θ β) χ * gaussWeight a χ

/-- Keep the strictly higher conductors, including the same centering term
if the principal character lies above the cutoff. -/
noncomputable def highPart {q : ℕ} [NeZero q]
    (n : ℕ) (a : ZMod q) (L β : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    (if (q : ℝ) / L ^ 24 < (χ.conductor : ℝ) then twisted n χ β else 0) * gaussWeight a χ

/-- The prime terms lost when passing to characters on the units. -/
noncomputable def nonunitPart {q : ℕ} [NeZero q]
    (n : ℕ) (a : ZMod q) (β : ℝ) : ℂ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => ¬IsUnit (k : ZMod q)),
    modulatedPrime β k * ZMod.stdAddChar (a * (k : ZMod q))

theorem energy_eq_sum_lowPart {q : ℕ} [NeZero q] (n : ℕ) (L β : ℝ) :
    energy n q L β = ∑ a : (ZMod q)ˣ, ‖lowPart n (a : ZMod q) L β‖ ^ 2 := by
  unfold energy lowPart
  rw [dite_eq_right (NeZero.ne q)]

private theorem gaussWeight_eq_additiveWeight {q : ℕ} [NeZero q]
    (a : ZMod q) (χ : DirichletCharacter ℂ q) :
    gaussWeight a χ = additiveWeight a χ := by
  rw [ConductorProjection.gaussWeight_eq_fourier, GoldbachTwistedMellin.weight_expansion]

private theorem fullPrimeLogSeries_shifted {q : ℕ} [NeZero q] (n a : ℕ) (β : ℝ) :
    fullPrimeLogSeries n ((a : ℝ) / (q : ℝ) + β) =
      ∑ k ∈ Finset.range (n + 1), modulatedPrime β k *
        ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) := by
  rw [fullPrimeLogSeries_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [GoldbachGRHWindow.stdAddChar_nat_pair]
  change primeLog k * phase ((k : ℝ) * ((a : ℝ) / q + β)) =
    (primeLog k * phase ((k : ℝ) * β)) * phase ((a : ℝ) * (k : ℝ) / q)
  rw [mul_assoc, ← phase_add]
  congr 2
  ring

private theorem twisted_eq_modulated_sub_kernel {q : ℕ} [NeZero q]
    (n : ℕ) (χ : DirichletCharacter ℂ q) (β : ℝ) :
    twisted n χ β =
      (∑ k ∈ Finset.range (n + 1), modulatedPrime β k * χ (k : ZMod q)) -
        (if χ = 1 then kernel n β else 0) := by
  unfold twisted
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    change (primeLog k * χ (k : ZMod q)) * phase ((k : ℝ) * β) =
      (primeLog k * phase ((k : ℝ) * β)) * χ (k : ZMod q)
    ring
  · unfold kernel phase
    by_cases hχ : χ = 1 <;>
      simp only [hχ, ite_true, ite_false, one_mul, zero_mul, Finset.sum_const_zero]

private theorem principal_sum {q : ℕ} [NeZero q] (a : ZMod q) (m : ℂ) :
    (∑ χ : DirichletCharacter ℂ q, (if χ = 1 then m else 0) * additiveWeight a χ) =
      additiveModel q a * m := by
  rw [← GoldbachTwistedMellin.additiveWeight_one, mul_comm (additiveWeight a 1) m]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sum_twisted_eq_low_add_high {q : ℕ} [NeZero q]
    (n : ℕ) (a : ZMod q) (L β : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, twisted n χ β * gaussWeight a χ) =
      lowPart n a L β + highPart n a L β := by
  unfold lowPart highPart
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases hχ : (χ.conductor : ℝ) ≤ (q : ℝ) / L ^ 24
  · simp [truncate, hχ, not_lt.mpr hχ]
  · simp [truncate, hχ, lt_of_not_ge hχ]

/-- The sharp prime-log series minus the full unit-model kernel is the sum of
the low and high conductor projections and the nonunit prime terms. -/
theorem fullPrimeLogSeries_sub_model_eq_parts {q : ℕ} [NeZero q]
    (n a : ℕ) (L β : ℝ) :
    fullPrimeLogSeries n ((a : ℝ) / (q : ℝ) + β) -
        additiveModel q (a : ZMod q) * kernel n β =
      lowPart n (a : ZMod q) L β + highPart n (a : ZMod q) L β +
        nonunitPart n (a : ZMod q) β := by
  rw [← sum_twisted_eq_low_add_high, fullPrimeLogSeries_shifted,
    GoldbachTwistedMellin.sum_character_transfer]
  simp_rw [twisted_eq_modulated_sub_kernel, gaussWeight_eq_additiveWeight, sub_mul]
  rw [Finset.sum_sub_distrib, principal_sum]
  simp only [nonunitPart]
  have h :
      (∑ χ : DirichletCharacter ℂ q, additiveWeight (a : ZMod q) χ *
        (∑ k ∈ Finset.range (n + 1), modulatedPrime β k * χ (k : ZMod q))) =
      ∑ χ : DirichletCharacter ℂ q,
        (∑ k ∈ Finset.range (n + 1), modulatedPrime β k * χ (k : ZMod q)) *
          additiveWeight (a : ZMod q) χ := by
    exact Finset.sum_congr rfl fun χ _ => mul_comm _ _
  rw [h]
  ring

theorem norm_nonunitPart_le {q : ℕ} [NeZero q] (n : ℕ) (a : ZMod q) (β : ℝ) :
    ‖nonunitPart n a β‖ ≤ Real.log (q : ℝ) := by
  unfold nonunitPart
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum ?_)
    (GoldbachGRHWindow.primeLog_nonunit_mass_le (q := q) (Finset.range (n + 1)))
  intro k _
  rw [modulatedPrime, norm_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [show ‖phase ((k : ℝ) * β)‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  simp only [mul_one, le_refl]

theorem nonunitPart_continuous {q : ℕ} [NeZero q] (n : ℕ) (a : ZMod q) :
    Continuous (nonunitPart n a) := by
  unfold nonunitPart modulatedPrime phase
  fun_prop

end Goldbach.PrivateResearch.NearRootConductor

#print axioms Goldbach.PrivateResearch.NearRootConductor.fullPrimeLogSeries_sub_model_eq_parts
#print axioms Goldbach.PrivateResearch.NearRootConductor.norm_nonunitPart_le
