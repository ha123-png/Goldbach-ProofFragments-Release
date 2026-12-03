import PrimitiveCovarianceProjection
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

/-- A finite-fiber averaging operator can be moved across the bilinear sum. -/
theorem sum_finiteFiberMean_mul_eq {α β R : Type*} [Fintype α] [DecidableEq β]
    [Field R] (f : α → β) (V W : α → R) :
    (∑ a : α, finiteFiberMean f V (f a) * W a) =
      ∑ a : α, V a * finiteFiberMean f W (f a) := by
  classical
  simp only [finiteFiberMean, Finset.sum_filter, div_eq_mul_inv, ← mul_assoc,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = f b
  · simp [h]
    ring
  · simp [h, Ne.symm h]

/-- Möbius inversion of primitive fiber averages, with arbitrary data on the units. -/
noncomputable def primitiveExactConductorMean {q : ℕ} [NeZero q]
    (c : ℕ) (hc : c ∣ q) (V : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ s ∈ c.divisors.attach,
    letI : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
    let hs := (Nat.dvd_of_mem_divisors s.property).trans hc
    (μ (c / s.val) : ℂ) * finiteFiberMean (ZMod.unitsMap hs) V (ZMod.unitsMap hs a)

/-- The inverted average isolates precisely the characters of conductor c. -/
theorem primitiveExactConductorMean_dirichletCharacter {q : ℕ} [NeZero q] (c : ℕ) (hc : c ∣ q)
    (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    primitiveExactConductorMean c hc (fun u : (ZMod q)ˣ => χ (u : ZMod q)) a =
      if χ.conductor = c then χ (a : ZMod q) else 0 := by
  classical
  let F (d : ℕ) : ℂ := if χ.conductor = d then χ (a : ZMod q) else 0
  let G (d : ℕ) : ℂ := if χ.conductor ∣ d then χ (a : ZMod q) else 0
  have hSum : ∀ d > 0, ∑ i ∈ d.divisors, F i = G d := by
    intro d hd
    dsimp only [F, G]
    rw [sum_ite_eq]
    have hmem : χ.conductor ∈ d.divisors ↔ χ.conductor ∣ d := by
      exact Nat.mem_divisors.trans (and_iff_left (Nat.ne_of_gt hd))
    by_cases h : χ.conductor ∣ d
    · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hmem.mp h')), ite_eq_right h]
  have hcPos : 0 < c := Nat.pos_of_dvd_of_pos hc (NeZero.pos q)
  have hInv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).mp hSum c hcPos
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℂ) * G y)] at hInv
  calc
    _ = ∑ s ∈ c.divisors.attach, (μ (c / s.val) : ℂ) * G s.val := by
      unfold primitiveExactConductorMean
      apply Finset.sum_congr rfl
      intro s _
      let : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
      let hs := (Nat.dvd_of_mem_divisors s.property).trans hc
      change (μ (c / s.val) : ℂ) *
        finiteFiberMean (ZMod.unitsMap hs) (fun u : (ZMod q)ˣ => χ (u : ZMod q))
          (ZMod.unitsMap hs a) = _
      rw [primitiveUnitFiberMean_dirichletCharacter]
    _ = _ := (Finset.sum_attach c.divisors (fun s => (μ (c / s) : ℂ) * G s)).trans hInv

/-- The complete low-conductor projection, with the principal character omitted. -/
noncomputable def primitiveShortConductorMean {q : ℕ} [NeZero q] (R : ℝ)
    (V : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ c ∈ (q.divisors.filter (fun c : ℕ => 1 < c ∧ (c : ℝ) ≤ R)).attach,
    primitiveExactConductorMean c.val (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) V a

theorem primitiveShortConductorMean_dirichletCharacter {q : ℕ} [NeZero q] (R : ℝ)
    (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    primitiveShortConductorMean R (fun u : (ZMod q)ˣ => χ (u : ZMod q)) a =
      if 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ R then χ (a : ZMod q) else 0 := by
  classical
  unfold primitiveShortConductorMean
  simp_rw [primitiveExactConductorMean_dirichletCharacter]
  rw [Finset.sum_attach _ (fun c => if χ.conductor = c then χ (a : ZMod q) else 0),
    Finset.sum_ite_eq]
  have hmem : χ.conductor ∈ (q.divisors.filter (fun c : ℕ => 1 < c ∧ (c : ℝ) ≤ R)) ↔
      1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ R := by
    simp [Nat.mem_divisors, χ.conductor_dvd_level, NeZero.ne q]
  by_cases h : 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ R
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hmem.mp h')), ite_eq_right h]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_finiteFiberMean_mul_eq
#print axioms Goldbach.PrivateResearch.primitiveExactConductorMean_dirichletCharacter
#print axioms Goldbach.PrivateResearch.primitiveShortConductorMean_dirichletCharacter
