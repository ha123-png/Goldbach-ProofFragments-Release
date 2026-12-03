module

public import PrimeToMangoldt
public import SparseNumeratorEnergy
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

public section

open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The sharp finite polynomial, with no convention about the support of its weight. -/
noncomputable def residualPolynomial (I : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ I, w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)

theorem residualPolynomial_eq_sum (I : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) :
    residualPolynomial I w t =
      ∑ k ∈ I, w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- The modulated sum of a weight on a single residue class. -/
noncomputable def modulatedResidueCoeff {q : ℕ} [NeZero q] (I : Finset ℕ)
    (w : ℕ → ℂ) (β : ℝ) (r : ZMod q) : ℂ :=
  ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), w k * e ((k : ℝ) * β)

/-- The Fourier transform of the unit-uniform distribution on `ZMod q`. -/
noncomputable def unitUniformAdditiveModel {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  (∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q))) / (q.totient : ℂ)

theorem unitUniformAdditiveModel_eq_sum {q : ℕ} [NeZero q] (a : ZMod q) :
    unitUniformAdditiveModel a =
      (∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q))) / (q.totient : ℂ) := by
  rfl

/-- Subtract the modulated unit-uniform model at each residue. -/
noncomputable def modulatedResidueError {q : ℕ} [NeZero q] (I : Finset ℕ)
    (w : ℕ → ℂ) (β : ℝ) (r : ZMod q) : ℂ :=
  modulatedResidueCoeff I w β r -
    if IsUnit r then residualPolynomial I (fun _ => 1) β / (q.totient : ℂ) else 0

private theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem stdAddChar_eq_e {q : ℕ} [NeZero q] (a k : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) = e ((a : ℝ) * k / q) := by
  have h := ZMod.stdAddChar_coe (N := q) (a * k : ℤ)
  push_cast at h
  rw [h]
  unfold e
  congr 1
  push_cast
  ring

theorem modulatedResidueCoeff_fourier {q : ℕ} [NeZero q] (I : Finset ℕ)
    (w : ℕ → ℂ) (a : ℕ) (β : ℝ) :
    (∑ r : ZMod q, modulatedResidueCoeff I w β r * ZMod.stdAddChar ((a : ZMod q) * r)) =
      residualPolynomial I w ((a : ℝ) / (q : ℝ) + β) := by
  calc
    _ = ∑ r : ZMod q, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r),
          (w k * e ((k : ℝ) * β)) * ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [modulatedResidueCoeff, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [(Finset.mem_filter.mp hk).2]
    _ = ∑ k ∈ I, (w k * e ((k : ℝ) * β)) *
          ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) :=
      Finset.sum_fiberwise I (fun k => (k : ZMod q)) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [stdAddChar_eq_e, mul_assoc, ← e_add]
      change w k * e ((k : ℝ) * β + (a : ℝ) * k / q) =
        w k * e ((k : ℝ) * ((a : ℝ) / q + β))
      congr 2
      ring

private theorem unitUniformAdditiveModel_fourier {q : ℕ} [NeZero q]
    (a : ZMod q) (m : ℂ) :
    (∑ r : ZMod q, (if IsUnit r then m / (q.totient : ℂ) else 0) *
        ZMod.stdAddChar (a * r)) = unitUniformAdditiveModel a * m := by
  calc
    _ = (m / (q.totient : ℂ)) * (∑ r : ZMod q, if IsUnit r then ZMod.stdAddChar (a * r) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : IsUnit r <;> simp only [hr, ite_true, ite_false, zero_mul, mul_zero]
    _ = _ := by
      classical
      have hUnits :
          (∑ r : ZMod q, if IsUnit r then ZMod.stdAddChar (a * r) else 0) =
            ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q)) := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ ?_
        · intro u _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
        · intro u _ v _ huv
          exact Units.val_injective huv
        · intro r hr
          obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hr).2
          exact ⟨u, Finset.mem_univ _, hu⟩
        · intros
          rfl
      rw [hUnits, unitUniformAdditiveModel]
      simp only [div_eq_mul_inv]
      ring

/-- Modulating the progression coefficient also modulates the total mass of the model. -/
theorem modulatedResidueError_fourier {q : ℕ} [NeZero q] (I : Finset ℕ)
    (w : ℕ → ℂ) (a : ℕ) (β : ℝ) :
    (∑ r : ZMod q, modulatedResidueError I w β r * ZMod.stdAddChar ((a : ZMod q) * r)) =
      residualPolynomial I w ((a : ℝ) / (q : ℝ) + β) -
        unitUniformAdditiveModel (a : ZMod q) * residualPolynomial I (fun _ => 1) β := by
  simp only [modulatedResidueError, sub_mul, Finset.sum_sub_distrib,
    modulatedResidueCoeff_fourier, unitUniformAdditiveModel_fourier]

/-- The full prime-log residual coefficients, including the endpoint `n`. -/
noncomputable def primeResidueError {q : ℕ} [NeZero q] (n : ℕ) (β : ℝ) (r : ZMod q) : ℂ :=
  modulatedResidueError (Finset.range (n + 1))
    (fun k => Complex.ofReal (if k.Prime then Real.log (k : ℝ) else 0)) β r

theorem primeResidueError_eq_sum {q : ℕ} [NeZero q] (n : ℕ) (β : ℝ) (r : ZMod q) :
    primeResidueError n β r =
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ZMod q) = r),
        Complex.ofReal (if k.Prime then Real.log (k : ℝ) else 0) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * β) : ℝ) : ℂ) * Complex.I)) -
        if IsUnit r then
          residualPolynomial (Finset.range (n + 1)) (fun _ => 1) β / (q.totient : ℂ)
        else 0 := by
  rfl

theorem primeResidueError_fourier {q : ℕ} [NeZero q] (n a : ℕ) (β : ℝ) :
    (∑ r : ZMod q, primeResidueError n β r * ZMod.stdAddChar ((a : ZMod q) * r)) =
      fullPrimeLogSeries n ((a : ℝ) / (q : ℝ) + β) -
        unitUniformAdditiveModel (a : ZMod q) *
          residualPolynomial (Finset.range (n + 1)) (fun _ => 1) β := by
  rw [fullPrimeLogSeries_eq_sum]
  exact modulatedResidueError_fourier _ _ a β

/-- The exact sparse second moment of the sharp prime-log residual at a common displacement. -/
theorem sparsePrimeResidualEnergy {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (n : ℕ) (β : ℝ) :
    (∑ a ∈ A, ‖fullPrimeLogSeries n ((a.val : ℝ) / (q : ℝ) + β) -
        unitUniformAdditiveModel a * residualPolynomial (Finset.range (n + 1)) (fun _ => 1) β‖ ^ 2) =
      (A.card : ℝ) * (∑ r : ZMod q, ‖primeResidueError n β r‖ ^ 2) +
        (∑ r : ZMod q, ∑ s ∈ (Finset.univ : Finset (ZMod q)).erase r,
          primeResidueError n β r * conj (primeResidueError n β s) *
            (∑ a ∈ A, ZMod.stdAddChar (a * (r - s)))).re := by
  have h (a : ZMod q) := primeResidueError_fourier (q := q) n a.val β
  simp only [ZMod.natCast_zmod_val] at h
  simp_rw [← h]
  exact sparseNumeratorEnergy A (primeResidueError n β)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sparsePrimeResidualEnergy
