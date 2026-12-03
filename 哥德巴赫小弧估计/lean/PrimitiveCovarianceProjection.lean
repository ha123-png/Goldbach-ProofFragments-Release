import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

namespace Goldbach.PrivateResearch

/-- The arithmetic mean over the fiber of a finite map. -/
noncomputable def finiteFiberMean {α β R : Type*} [Fintype α] [DecidableEq β] [DivisionRing R]
    (f : α → β) (V : α → R) (b : β) : R :=
  (∑ a ∈ univ.filter (fun a => f a = b), V a) /
    ((univ.filter (fun a => f a = b)).card : R)

/-- If the selected set has small relative density in every fiber, then so does
its contribution to the conditional mean of an arbitrary nonnegative energy. -/
theorem selected_finiteFiberMean_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Surjective f) (A : Finset α) (V : α → ℝ) (hV : ∀ a, 0 ≤ V a)
    (δ : ℝ) (hDensity : ∀ b : β,
      ((A.filter (fun a => f a = b)).card : ℝ) ≤
        δ * ((univ.filter (fun a => f a = b)).card : ℝ)) :
    (∑ a ∈ A, finiteFiberMean f V (f a)) ≤ δ * ∑ a : α, V a := by
  let C (b : β) := univ.filter (fun a => f a = b)
  let D (b : β) := A.filter (fun a => f a = b)
  have hPos (b : β) : 0 < ((C b).card : ℝ) := by
    obtain ⟨a, ha⟩ := hf b
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
  have hM (b : β) : 0 ≤ finiteFiberMean f V b :=
    div_nonneg (Finset.sum_nonneg (fun a _ => hV a)) (Nat.cast_nonneg _)
  calc
    _ = ∑ b : β, ∑ _a ∈ D b, finiteFiberMean f V b := by
      symm
      exact Finset.sum_fiberwise_of_maps_to' (fun _ _ => mem_univ _) _
    _ ≤ ∑ b : β, δ * ∑ a ∈ C b, V a := by
      apply Finset.sum_le_sum
      intro b _
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hDensity b) (hM b)).trans_eq ?_
      change (δ * ((C b).card : ℝ)) * ((∑ a ∈ C b, V a) / ((C b).card : ℝ)) = _
      field_simp [(hPos b).ne']
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (δ * ·) (Finset.sum_fiberwise (univ : Finset α) f V)

/-- Averaging a multiplicative character over one fiber kills it exactly when
its restriction to the kernel of the group map is nontrivial. -/
theorem finiteFiberMean_mulCharacter {G H : Type*} [Group G] [Group H]
    [Fintype G] [DecidableEq H] (f : G →* H) (χ : G →* ℂ) (a : G) :
    finiteFiberMean f χ (f a) =
      if ∀ h : f.ker, χ (h : G) = 1 then χ a else 0 := by
  classical
  let U : Finset G := univ.filter (fun b => f b = f a)
  let e : {b : G // f b = f a} ≃ f.ker := f.fiberEquivKer a
  have hCard : U.card = Fintype.card f.ker :=
    ((Fintype.card_of_subtype U (fun b => by simp [U])).symm).trans (Fintype.card_congr e)
  have hSum : (∑ b ∈ U, χ b) = ∑ h : f.ker, χ (a * (h : G)) := by
    calc
      _ = ∑ b : {b : G // f b = f a}, χ b :=
        Finset.sum_subtype U (fun b => by simp [U]) (fun b : G => χ b)
      _ = _ := (Equiv.sum_comp e.symm (fun b : {b : G // f b = f a} => χ b)).symm
  change (∑ b ∈ U, χ b) / (U.card : ℂ) = _
  rw [hSum, hCard]
  simp only [map_mul, ← Finset.mul_sum, mul_div_assoc]
  by_cases h : ∀ k : f.ker, χ (k : G) = 1
  · have hNe : (Fintype.card f.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ite_eq_left h]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, div_self hNe]
  · obtain ⟨k, hk⟩ := not_forall.mp h
    have hShift := Equiv.sum_comp (Equiv.mulLeft k) (fun j : f.ker => χ (j : G))
    change (∑ j : f.ker, χ ((k * j : f.ker) : G)) = _ at hShift
    simp only [Subgroup.coe_mul, map_mul, ← Finset.mul_sum] at hShift
    have hZero : (∑ j : f.ker, χ (j : G)) = 0 := by
      have hProd : (χ (k : G) - 1) * (∑ j : f.ker, χ (j : G)) = 0 := by
        rw [sub_mul, one_mul, hShift, sub_self]
      exact (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hk)
    rw [ite_eq_right h, hZero, zero_div, mul_zero]

/-- Each primitive fiber of reduction modulo s has the same cardinality. -/
theorem primitiveUnitFiber_card_mul_totient {q s : ℕ} [NeZero q] [NeZero s] (hs : s ∣ q)
    (b : (ZMod s)ˣ) :
    (univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b)).card * s.totient = q.totient := by
  let f := ZMod.unitsMap hs
  have hf : Function.Surjective f := ZMod.unitsMap_surjective hs
  have hCard : (univ.filter (fun a : (ZMod q)ˣ => f a = b)).card = Fintype.card f.ker :=
    ((Fintype.card_of_subtype _ (fun a => by simp)).symm).trans
      (Fintype.card_congr (f.fiberEquivKerOfSurjective hf b))
  change (univ.filter (fun a : (ZMod q)ˣ => f a = b)).card * s.totient = q.totient
  rw [hCard]
  simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using
    Subgroup.card_ker_mul_card_of_surjective hf

/-- The genuine reduction fiber on primitive numerators projects a Dirichlet
character onto its conductor-divisibility component. -/
theorem primitiveUnitFiberMean_dirichletCharacter {q s : ℕ} [NeZero q] [NeZero s] (hs : s ∣ q)
    (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    finiteFiberMean (ZMod.unitsMap hs)
      (fun b : (ZMod q)ˣ => χ (b : ZMod q)) (ZMod.unitsMap hs a) =
      if χ.conductor ∣ s then χ (a : ZMod q) else 0 := by
  let ψ : (ZMod q)ˣ →* ℂ := (Units.coeHom ℂ).comp χ.toUnitHom
  have hψ (b : (ZMod q)ˣ) : ψ b = χ (b : ZMod q) := MulChar.coe_toUnitHom _ _
  have hCond : (∀ h : (ZMod.unitsMap hs).ker, ψ (h : (ZMod q)ˣ) = 1) ↔ χ.conductor ∣ s := by
    rw [← χ.mem_conductorSet_iff_conductor_dvd hs, χ.mem_conductorSet_iff,
      DirichletCharacter.factorsThrough_iff_ker_unitsMap hs]
    constructor
    · intro h x hx
      exact MonoidHom.mem_ker.mpr (Units.ext (h ⟨x, hx⟩))
    · intro h x
      change ((χ.toUnitHom (x : (ZMod q)ˣ)) : ℂ) = 1
      rw [MonoidHom.mem_ker.mp (h x.2), Units.val_one]
  have hProj := finiteFiberMean_mulCharacter (ZMod.unitsMap hs) ψ a
  rw [show (if ∀ h : (ZMod.unitsMap hs).ker, ψ (h : (ZMod q)ˣ) = 1 then ψ a else 0) =
    (if χ.conductor ∣ s then ψ a else 0) from if_congr hCond rfl rfl] at hProj
  simpa only [hψ, show (ψ : (ZMod q)ˣ → ℂ) = _ from funext hψ] using hProj

/-- Each primitive reduction fiber is sampled by a translated complete grid
with denominator q/s, with some points possibly omitted by the unit restriction. -/
theorem primitiveUnitFiber_filter_card_le_grid {q s : ℕ} [NeZero q] [NeZero s]
    (hs : s ∣ q) (b : (ZMod s)ˣ) (β : ℝ) (P : ℝ → Prop) :
    (univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b ∧
      P (((a : ZMod q).val : ℝ) / q + β))).card ≤
      ((range (q / s)).filter (fun k : ℕ =>
        P ((k : ℝ) / (q / s : ℕ) + ((b : ZMod s).val : ℝ) / q + β))).card := by
  classical
  let aVal (a : (ZMod q)ˣ) := (a : ZMod q).val
  let coord (a : (ZMod q)ˣ) := aVal a / s
  have hd : 0 < q / s := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hs) (NeZero.pos s)
  have hqd : (s : ℝ) * ((q / s : ℕ) : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hs
  have hDecomp (a : (ZMod q)ˣ) (ha : ZMod.unitsMap hs a = b) :
      (b : ZMod s).val + s * coord a = aVal a := by
    have he : (ZMod.unitsMap hs a : ZMod s) = (aVal a : ZMod s) := by
      rw [ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (a : ZMod q), ZMod.cast_natCast hs]
    have hrem : aVal a % s = (b : ZMod s).val := by rw [← ZMod.val_natCast, ← he, ha]
    rw [← hrem]
    exact Nat.mod_add_div _ _
  have hGrid (a : (ZMod q)ˣ) (ha : ZMod.unitsMap hs a = b) :
      (aVal a : ℝ) / q + β =
        (coord a : ℝ) / (q / s : ℕ) + ((b : ZMod s).val : ℝ) / q + β := by
    have h : ((b : ZMod s).val : ℝ) + (s : ℝ) * (coord a : ℝ) = (aVal a : ℝ) := by
      exact_mod_cast hDecomp a ha
    rw [← h, ← hqd]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s), Nat.cast_ne_zero.mpr hd.ne']
    ring
  apply Finset.card_le_card_of_injOn coord
  · intro a ha
    obtain ⟨_, hab, hPa⟩ := mem_filter.mp ha
    have hk : coord a < q / s := (Nat.div_lt_iff_lt_mul (NeZero.pos s)).mpr (by
      calc
        aVal a < q := ZMod.val_lt _
        _ = q / s * s := by rw [Nat.mul_comm _ s, Nat.mul_div_cancel' hs])
    exact mem_filter.mpr ⟨mem_range.mpr hk, (hGrid a hab) ▸ hPa⟩
  · intro a ha a' ha' h
    apply Units.val_injective
    apply ZMod.val_injective q
    change aVal a = aVal a'
    rw [← hDecomp a (mem_filter.mp ha).2.1, h, hDecomp a' (mem_filter.mp ha').2.1]
end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.selected_finiteFiberMean_le
#print axioms Goldbach.PrivateResearch.primitiveUnitFiber_card_mul_totient
#print axioms Goldbach.PrivateResearch.primitiveUnitFiberMean_dirichletCharacter
#print axioms Goldbach.PrivateResearch.primitiveUnitFiber_filter_card_le_grid
