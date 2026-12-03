import NearRootPrimeDecomposition
import NearRootPerturbationIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped Classical

namespace Goldbach.PrivateResearch.NearRootConductor

open GoldbachGRHWindow (additiveModel)
open GoldbachExplicitModeledMajor (kernel)
open Goldbach.PrivateResearch.ConductorProjection (truncate gaussWeight)

noncomputable def primeApproximationError {q : ℕ} [NeZero q]
    (n : ℕ) (a : (ZMod q)ˣ) (L β : ℝ) : ℂ :=
  fullPrimeLogSeries n (((a : ZMod q).val : ℝ) / q + β) -
    additiveModel q (a : ZMod q) * kernel n β - highPart n (a : ZMod q) L β

noncomputable def primeApproximationEnergy (n q : ℕ) (L β : ℝ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ a : (ZMod q)ˣ, ‖primeApproximationError n a L β‖^2

private theorem error_eq_parts {q : ℕ} [NeZero q] (n : ℕ) (a : (ZMod q)ˣ) (L β : ℝ) :
    primeApproximationError n a L β = lowPart n (a : ZMod q) L β + nonunitPart n (a : ZMod q) β := by
  have h := fullPrimeLogSeries_sub_model_eq_parts (q := q) n (a : ZMod q).val L β
  rw [ZMod.natCast_zmod_val] at h
  unfold primeApproximationError
  rw [h]
  abel

private theorem lowPart_continuous_local {q : ℕ} [NeZero q] (n : ℕ) (a : ZMod q) (L : ℝ) :
    Continuous (lowPart n a L) := by
  have ht (χ : DirichletCharacter ℂ q) : Continuous fun β : ℝ =>
      truncate ((q : ℝ) / L^24) (fun θ => twisted n θ β) χ := by
    by_cases hχ : (χ.conductor : ℝ) ≤ (q : ℝ) / L^24
    · simp only [truncate, ite_eq_left hχ, twisted]
      refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)
    · simp only [truncate, ite_eq_right hχ]
      exact continuous_const
  unfold lowPart
  exact continuous_finsetSum _ fun χ _ => (ht χ).mul continuous_const

private theorem local_energy_continuous {q : ℕ} [NeZero q] (n : ℕ) (L : ℝ) :
    Continuous (energy n q L) := by
  have h (β : ℝ) := energy_eq_sum_lowPart (q := q) n L β
  change Continuous (fun β => energy n q L β)
  simp_rw [h]
  exact continuous_finsetSum _ fun a _ => (lowPart_continuous_local n (a : ZMod q) L).norm.pow 2

private theorem approximation_energy_continuous {q : ℕ} [NeZero q] (n : ℕ) (L : ℝ) :
    Continuous (primeApproximationEnergy n q L) := by
  have hc (a : (ZMod q)ˣ) : Continuous (primeApproximationError n a L) := by
    change Continuous (fun β => primeApproximationError n a L β)
    simp_rw [error_eq_parts]
    exact (lowPart_continuous_local ..).add (nonunitPart_continuous ..)
  unfold primeApproximationEnergy
  simp only [dite_eq_right (NeZero.ne q)]
  exact continuous_finsetSum _ fun a _ => (hc a).norm.pow 2

theorem actual_prime_error_pointwise {q : ℕ} [NeZero q] (n : ℕ) (L β : ℝ)
    (hlog : Real.log (q : ℝ) ≤ L) :
    primeApproximationEnergy n q L β ≤ 2 * energy n q L β + 2 * q * L^2 := by
  have hlq := Real.log_natCast_nonneg q
  have hL : 0 ≤ L := hlq.trans hlog
  have hEach (a : (ZMod q)ˣ) : ‖primeApproximationError n a L β‖^2 ≤
      2 * ‖lowPart n (a : ZMod q) L β‖^2 + 2 * L^2 := by
    have hu := (norm_nonunitPart_le (q := q) n (a : ZMod q) β).trans hlog
    rw [error_eq_parts]
    have h := (norm_add_le (lowPart n (a : ZMod q) L β) (nonunitPart n (a : ZMod q) β)).trans
      (add_le_add le_rfl hu)
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [hs, sq_nonneg (‖lowPart n (a : ZMod q) L β‖ - L)]
  unfold primeApproximationEnergy
  rw [dite_eq_right (NeZero.ne q), energy_eq_sum_lowPart]
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, (2 * ‖lowPart n (a : ZMod q) L β‖^2 + 2 * L^2) :=
      Finset.sum_le_sum (fun a _ => hEach a)
    _ = 2 * (∑ a : (ZMod q)ˣ, ‖lowPart n (a : ZMod q) L β‖^2) +
        (q.totient : ℝ) * (2 * L^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (show (q.totient : ℝ) ≤ q by exact_mod_cast Nat.totient_le q) (show 0 ≤ 2 * L^2 by positivity)
      linarith only [h]

theorem actual_prime_error_integral {n : ℕ} (Q : Finset ℕ) (hQ : Q ⊆ Finset.Icc 1 n.sqrt)
    (L : ℝ) (hL : Real.log (n : ℝ) ≤ L) :
    (∑ q ∈ Q, ∫ β in -(1 / ((q : ℝ) * Real.sqrt n))..(1 / ((q : ℝ) * Real.sqrt n)),
        primeApproximationEnergy n q L β) ≤
      2 * (∑ q ∈ Q, ∫ β in -(1 / ((q : ℝ) * Real.sqrt n))..(1 / ((q : ℝ) * Real.sqrt n)),
        energy n q L β) + 4 * L^2 := by
  apply nearRootPerturbationIntegral Q hQ L
  · intro q hq
    let : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp (hQ hq)).1⟩
    exact (approximation_energy_continuous ..).intervalIntegrable ..
  · intro q hq
    let : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp (hQ hq)).1⟩
    exact (local_energy_continuous ..).intervalIntegrable ..
  · intro q hq β _
    have hpos : 0 < q := (Finset.mem_Icc.mp (hQ hq)).1
    let : NeZero q := ⟨hpos.ne'⟩
    have hqn := (Finset.mem_Icc.mp (hQ hq)).2.trans (Nat.sqrt_le_self n)
    exact actual_prime_error_pointwise n L β
      ((Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hqn)).trans hL)

/-- Uniform over all selections of near-root denominators. -/
def negligibleOnNearRootArcs (F : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ Q : Finset ℕ, Q ⊆ Finset.Icc 1 n.sqrt →
    (∀ q ∈ Q, Real.sqrt n / (1 + Real.log n)^8 ≤ (q : ℝ)) →
    (∑ q ∈ Q, ∫ β in -(1 / ((q : ℝ) * Real.sqrt n))..(1 / ((q : ℝ) * Real.sqrt n)),
      F n q (1 + Real.log n) β) ≤ ε * n / (1 + Real.log n)^2

theorem negligible_actual_prime_error (hLow : negligibleOnNearRootArcs energy) :
    negligibleOnNearRootArcs primeApproximationEnergy := by
  intro ε hε
  have h := (isLittleO_log_rpow_rpow_atTop 4 (zero_lt_one : (0 : ℝ) < 1)).bound
    (c := ε / 128) (by positivity)
  have hnNat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnNat.eventually h, (Real.tendsto_log_atTop.comp hnNat).eventually_ge_atTop 1,
    hLow (ε / 4) (by positivity)] with n hs hOne hLowN
  intro Q hQ hNear
  change 1 ≤ Real.log (n : ℝ) at hOne
  have hn := Real.log_natCast_nonneg n
  have hLog4 : (Real.log (n : ℝ))^4 ≤ (ε / 128) * n := by
    simpa [Real.rpow_ofNat, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n),
      Real.norm_of_nonneg (pow_nonneg hn 4)] using hs
  have hp := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log (n : ℝ) by positivity)
    (show 1 + Real.log (n : ℝ) ≤ 2 * Real.log n by linarith only [hOne]) 4
  have hL2 : 0 < (1 + Real.log (n : ℝ))^2 := by positivity
  have hRest : 4 * (1 + Real.log (n : ℝ))^2 ≤ (ε / 2) * n / (1 + Real.log n)^2 := by
    apply (le_div_iff₀ hL2).mpr
    calc
      _ = 4 * (1 + Real.log (n : ℝ))^4 := by ring
      _ ≤ 4 * (2 * Real.log (n : ℝ))^4 := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ _ := by
        rw [mul_pow]
        linarith only [hLog4]
  refine (actual_prime_error_integral Q hQ _ (le_add_of_nonneg_left zero_le_one)).trans ?_
  calc
    _ ≤ 2 * (((ε / 4) * (n : ℝ)) / (1 + Real.log n)^2) +
        ((ε / 2) * n / (1 + Real.log n)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hLowN Q hQ hNear) (by norm_num)) hRest
    _ = _ := by ring

end Goldbach.PrivateResearch.NearRootConductor

#print axioms Goldbach.PrivateResearch.NearRootConductor.actual_prime_error_integral
#print axioms Goldbach.PrivateResearch.NearRootConductor.negligible_actual_prime_error
