module

public import ConductorProjection
public import LowConductorArcBudget
public import PrefixPhaseAbel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory
open scoped Classical

namespace Goldbach.PrivateResearch.NearRootConductor

open Goldbach.PrivateResearch.ConductorProjection

noncomputable def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

noncomputable def twisted {q : ℕ} [NeZero q] (n : ℕ)
    (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((primeWeight k : ℂ) * χ (k : ZMod q) -
    (if χ = 1 then 1 else 0)) *
      Complex.exp (((2 * Real.pi * ((k : ℝ) * β) : ℝ) : ℂ) * Complex.I)

noncomputable def energy (n q : ℕ) (L β : ℝ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q,
      truncate ((q : ℝ) / L^24) (fun θ => twisted n θ β) χ * gaussWeight a χ‖^2

private theorem twisted_bound {n q : ℕ} [NeZero q] {L C : ℝ}
    (χ : DirichletCharacter ℂ q) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hlog : Real.log n ≤ L) (hn : 0 < n) (hq : Real.sqrt n / L^8 ≤ q)
    {β : ℝ} (hβ : |β| ≤ 1 / ((q : ℝ) * Real.sqrt n))
    (hTwist : ∀ m ≤ n,
      ‖(∑ k ∈ Finset.Icc 0 m, (primeWeight k : ℂ) * χ (k : ZMod q)) -
        (if χ = 1 then ((Finset.Icc 0 m).card : ℂ) else 0)‖ ≤
      C * Real.sqrt n * (Real.log n)^2) :
    ‖twisted n χ β‖ ≤ ((1 + 2 * Real.pi) * C) * Real.sqrt n * L^10 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hnβ : (n : ℝ) * |β| ≤ L^8 := by
    calc
      _ ≤ (n : ℝ) * (1 / ((q : ℝ) * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg n)
      _ = Real.sqrt n / q := by
        field_simp [hs.ne', hqr.ne']
        nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ ≤ _ := (div_le_iff₀ hqr).mpr (by
        simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < L^8)).mp hq)
  have hPrefix (m : ℕ) (hm : m ≤ n) :
      ‖∑ k ∈ Finset.range (m + 1), ((primeWeight k : ℂ) * χ (k : ZMod q) -
        (if χ = 1 then 1 else 0))‖ ≤ C * Real.sqrt n * (Real.log n)^2 := by
    rw [Finset.sum_sub_distrib, Nat.range_succ_eq_Icc_zero]
    by_cases hc : χ = 1 <;> simpa only [hc, ite_true, ite_false, Finset.sum_const,
      nsmul_one, smul_zero] using hTwist m hm
  have hFactor : 1 + 2 * Real.pi * (n : ℝ) * |β| ≤ (1 + 2 * Real.pi) * L^8 := by
    have h1 : 1 ≤ L^8 := one_le_pow₀ hL
    have h2 := mul_le_mul_of_nonneg_left hnβ (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith only [h1, h2]
  have hbase := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog 2)
    (show 0 ≤ C * Real.sqrt n by positivity)
  calc
    _ ≤ C * Real.sqrt n * (Real.log n)^2 * (1 + 2 * Real.pi * (n : ℝ) * |β|) :=
      norm_phase_twist_le_of_prefix _ n β hPrefix
    _ ≤ (C * Real.sqrt n * L^2) * ((1 + 2 * Real.pi) * L^8) :=
      mul_le_mul hbase hFactor (by positivity) (by positivity)
    _ = _ := by ring

/-- Here the interval hypothesis is the exact prime-weight estimate supplied by
GoldbachGRHPrimeError.twisted_prime_interval, restricted to left endpoint zero.
The Gauss-sum hypothesis is the conductor bound in Task683. -/
theorem near_root_low_conductor {n : ℕ} (hn : 0 < n) (Q : Finset ℕ)
    (hQ : Q ⊆ Finset.Icc 1 n.sqrt) {L C : ℝ}
    (hL : 1 ≤ L) (hlog : Real.log n ≤ L) (hC : 0 ≤ C)
    (hNear : ∀ q ∈ Q, Real.sqrt n / L^8 ≤ q)
    (hTwist : ∀ q ∈ Q, ∀ [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ), m ≤ n →
      ‖(∑ k ∈ Finset.Icc 0 m, (primeWeight k : ℂ) * χ (k : ZMod q)) -
        (if χ = 1 then ((Finset.Icc 0 m).card : ℂ) else 0)‖ ≤
      C * Real.sqrt n * (Real.log n)^2)
    (hGauss : ∀ q ∈ Q, ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
      ‖gaussSum χ⁻¹ (ZMod.stdAddChar (N := q))‖ ^ 2 ≤ (χ.conductor : ℝ)) :
    (∑ q ∈ Q, ∫ β in -(1 / ((q : ℝ) * Real.sqrt n))..(1 / ((q : ℝ) * Real.sqrt n)),
      energy n q L β) ≤ 2 * ((1 + 2 * Real.pi) * C)^2 * n / L^4 := by
  have hqr (q : ℕ) (hq : q ∈ Q) : 0 < q := (Finset.mem_Icc.mp (hQ hq)).1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [← Real.sq_sqrt (Nat.cast_nonneg n)] at ⊢
  conv_lhs => simp only [Real.sq_sqrt (Nat.cast_nonneg n)]
  apply integrated_low_conductor_energy Q hs hl hqr (standard_denominator_card Q n hQ)
  · intro q hq
    let : NeZero q := ⟨(hqr q hq).ne'⟩
    have ht (χ : DirichletCharacter ℂ q) : Continuous fun β : ℝ =>
        truncate ((q : ℝ) / L^24) (fun θ => twisted n θ β) χ := by
      by_cases hχ : (χ.conductor : ℝ) ≤ (q : ℝ) / L^24
      · simp only [truncate, ite_eq_left hχ, twisted]
        fun_prop
      · simp only [truncate, ite_eq_right hχ]
        exact continuous_const
    apply Continuous.intervalIntegrable
    unfold energy
    simp only [dite_eq_right (NeZero.ne q)]
    fun_prop
  · intro q hq β hβ
    let : NeZero q := ⟨(hqr q hq).ne'⟩
    unfold energy
    rw [dite_eq_right (NeZero.ne q)]
    apply energy_le_of_weighted_energy _ (fun f => gauss_energy_le f (hGauss q hq)) _
      (by positivity)
    intro χ _
    exact twisted_bound χ hC hL hlog hn (hNear q hq) (abs_le.mpr hβ) (hTwist q hq χ)

end Goldbach.PrivateResearch.NearRootConductor

#print axioms Goldbach.PrivateResearch.NearRootConductor.near_root_low_conductor
