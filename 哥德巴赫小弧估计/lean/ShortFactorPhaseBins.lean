module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

open Finset
open scoped BigOperators ComplexConjugate Classical

namespace Goldbach.PrivateResearch

private theorem characters_on_distinct_units {ι : Type*} [DecidableEq ι]
    {q : ℕ} [NeZero q] (s : Finset ι) (v : ι → ZMod q) (c : ι → ℂ)
    (hUnit : ∀ i ∈ s, IsUnit (v i)) (hInj : Set.InjOn v (s : Set ι)) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ i ∈ s, c i * χ (v i)‖ ^ 2) =
      (q.totient : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) := by
  have hOrth (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      (∑ χ : DirichletCharacter ℂ q, conj (χ (v i)) * χ (v j)) =
        if i = j then (q.totient : ℂ) else 0 := by
    have hConj (χ : DirichletCharacter ℂ q) : conj (χ (v i)) = χ ((v i)⁻¹) := by
      have hnz : χ (v i) ≠ 0 := ((hUnit i hi).map χ).ne_zero
      have hInv : χ ((v i)⁻¹) = (χ (v i))⁻¹ := calc
        _ = χ ((v i)⁻¹) * (χ (v i) * (χ (v i))⁻¹) := by rw [mul_inv_cancel₀ hnz, mul_one]
        _ = _ := by rw [← mul_assoc, ← map_mul, ZMod.inv_mul_of_unit _ (hUnit i hi), map_one, one_mul]
      exact (MulChar.star_apply' χ (v i)).trans ((MulChar.inv_apply_eq_inv' χ (v i)).trans hInv.symm)
    simp_rw [hConj]
    have heq : v i = v j ↔ i = j := ⟨hInj hi hj, congrArg v⟩
    simpa only [heq] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hUnit i hi) (v j)
  have hExpand (χ : DirichletCharacter ℂ q) :
      conj (∑ i ∈ s, c i * χ (v i)) * (∑ j ∈ s, c j * χ (v j)) =
        ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j) * (conj (χ (v i)) * χ (v j)) := by
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.conj_mul', hExpand]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j) *
        (∑ χ : DirichletCharacter ℂ q, conj (χ (v i)) * χ (v j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      calc
        _ = ∑ j ∈ s, if i = j then (conj (c i) * c j) * (q.totient : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hOrth i j hi hj, mul_ite, mul_zero]
        _ = _ := by rw [Finset.sum_ite_eq, ite_eq_left hi, mul_comm]

/-- A Fejér statistic in the phase of the character at two. -/
noncomputable def shortFactorPhaseWeight {q : ℕ} (J : ℕ) (z : ℂ)
    (χ : DirichletCharacter ℂ q) : ℝ :=
  ‖∑ j ∈ range J, z ^ j * χ (2 : ZMod q) ^ j‖ ^ 2 / (J : ℝ) ^ 2

theorem shortFactorPhaseWeight_eq {q : ℕ} (J : ℕ) (z : ℂ)
    (χ : DirichletCharacter ℂ q) :
    shortFactorPhaseWeight J z χ =
      ‖∑ j ∈ range J, z ^ j * χ (2 : ZMod q) ^ j‖ ^ 2 / (J : ℝ) ^ 2 := by
  rfl

/-- Doubling a single dyadic shell through (J) steps gives distinct residues
before reaching the modulus. A Fejér weight in any phase therefore selects an
exact (1/J) of the character second moment. -/
theorem shortFactorPhaseBin_isometry {q M J : ℕ} [NeZero q]
    (hTwo : IsUnit (2 : ZMod q)) (hJ : 0 < J) (hRange : 2 ^ J * M < q)
    (A : Finset ℕ) (hA : A ⊆ Ioc M (2 * M)) (c : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ χ : DirichletCharacter ℂ q, shortFactorPhaseWeight J z χ *
        ‖∑ m ∈ A, c m * χ (m : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) / (J : ℝ) *
        (∑ m ∈ A.filter (fun m : ℕ => IsUnit (m : ZMod q)), ‖c m‖ ^ 2) := by
  let A₀ := A.filter (fun m : ℕ => IsUnit (m : ZMod q))
  let s := (range J) ×ˢ A₀
  let v (p : ℕ × ℕ) : ZMod q := ((2 ^ p.1 * p.2 : ℕ) : ZMod q)
  let f (p : ℕ × ℕ) : ℂ := z ^ p.1 * c p.2
  have hShell (p : ℕ × ℕ) (hp : p ∈ s) : M < p.2 ∧ p.2 ≤ 2 * M :=
    mem_Ioc.mp (hA (mem_filter.mp (mem_product.mp hp).2).1)
  have hUpper (p : ℕ × ℕ) (hp : p ∈ s) : 2 ^ p.1 * p.2 ≤ 2 ^ (p.1 + 1) * M := by
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (hShell p hp).2
  have hLower (p : ℕ × ℕ) (hp : p ∈ s) : 2 ^ p.1 * M < 2 ^ p.1 * p.2 :=
    Nat.mul_lt_mul_of_pos_left (hShell p hp).1 (pow_pos (by decide) _)
  have hVal (p : ℕ × ℕ) (hp : p ∈ s) : (v p).val = 2 ^ p.1 * p.2 :=
    ZMod.val_natCast_of_lt ((hUpper p hp).trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_right M
      (pow_le_pow_right₀ (by decide) (mem_range.mp (mem_product.mp hp).1))) hRange))
  have hOrder (p p' : ℕ × ℕ) (hp : p ∈ s) (hp' : p' ∈ s)
      (h : p.1 < p'.1) : 2 ^ p.1 * p.2 < 2 ^ p'.1 * p'.2 :=
    ((hUpper p hp).trans (Nat.mul_le_mul_right M (pow_le_pow_right₀ (by decide) h))).trans_lt
      (hLower p' hp')
  have hInj : Set.InjOn v (s : Set (ℕ × ℕ)) := by
    intro p hp p' hp' h
    have hv := congrArg ZMod.val h
    rw [hVal p hp, hVal p' hp'] at hv
    have hfst : p.1 = p'.1 := le_antisymm
      (le_of_not_gt (fun hl => (hOrder p' p hp' hp hl).ne hv.symm))
      (le_of_not_gt (fun hl => (hOrder p p' hp hp' hl).ne hv))
    rw [hfst] at hv
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hv)
  have hUnit (p : ℕ × ℕ) (hp : p ∈ s) : IsUnit (v p) := by
    simpa only [v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (hTwo.pow p.1).mul (mem_filter.mp (mem_product.mp hp).2).2
  let W (χ : DirichletCharacter ℂ q) := ∑ j ∈ range J, z ^ j * χ (2 : ZMod q) ^ j
  let D (χ : DirichletCharacter ℂ q) := ∑ m ∈ A, c m * χ (m : ZMod q)
  have hProd (χ : DirichletCharacter ℂ q) : W χ * D χ = ∑ p ∈ s, f p * χ (v p) := by
    have hD : (∑ m ∈ A₀, c m * χ (m : ZMod q)) = D χ := by
      apply Finset.sum_subset (filter_subset _ _)
      intro m hm hm₀
      rw [MulChar.map_nonunit χ (fun hu => hm₀ (mem_filter.mpr ⟨hm, hu⟩)), mul_zero]
    unfold W
    dsimp only [s]
    rw [← hD, Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [f, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
    exact mul_mul_mul_comm _ _ _ _
  have hMass : (∑ p ∈ s, ‖f p‖ ^ 2) = (J : ℝ) * (∑ m ∈ A₀, ‖c m‖ ^ 2) := by
    dsimp only [s]
    rw [Finset.sum_product]
    simp only [f, norm_mul, norm_pow, hz, one_pow, one_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    _ = (∑ χ : DirichletCharacter ℂ q, ‖W χ * D χ‖ ^ 2) / (J : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro χ _
      simp only [shortFactorPhaseWeight, D, W, norm_mul, mul_pow, div_mul_eq_mul_div₀]
    _ = (q.totient : ℝ) * ((J : ℝ) * (∑ m ∈ A₀, ‖c m‖ ^ 2)) / (J : ℝ) ^ 2 := by
      simp_rw [hProd]
      rw [characters_on_distinct_units s v f hUnit hInj, hMass]
    _ = _ := by
      dsimp only [A₀]
      field_simp [Nat.cast_ne_zero.mpr hJ.ne']

/-- The phase window can be centered at an arbitrary real angle. -/
theorem shortFactorPhaseBin_isometry_angle {q M J : ℕ} [NeZero q]
    (hq : Odd q) (hJ : 0 < J) (hRange : 2 ^ J * M < q)
    (A : Finset ℕ) (hA : A ⊆ Ioc M (2 * M)) (c : ℕ → ℂ) (θ : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, shortFactorPhaseWeight J
        (Complex.exp (((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I)) χ *
          ‖∑ m ∈ A, c m * χ (m : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) / (J : ℝ) *
        (∑ m ∈ A.filter (fun m : ℕ => IsUnit (m : ZMod q)), ‖c m‖ ^ 2) :=
  shortFactorPhaseBin_isometry ((ZMod.isUnit_iff_coprime 2 q).mpr hq.coprime_two_left)
    hJ hRange A hA c _ (Complex.norm_exp_ofReal_mul_I _)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shortFactorPhaseBin_isometry_angle
