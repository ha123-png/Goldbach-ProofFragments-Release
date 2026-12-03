import FrozenPrimitiveHighConductor
import PrimitiveExactConductor

open Finset

namespace Goldbach.PrivateResearch

/-- The selection indicator on the actual primitive numerator row. -/
noncomputable def primitiveUnitSelection {q : ℕ} (D : Set ℝ) (β : ℝ)
    (a : (ZMod q)ˣ) : ℂ := by
  classical
  exact if ((a : ZMod q).val : ℝ) / q + β ∈ D then 1 else 0

theorem ofReal_primitiveFiberSelectionRatio_eq {q s : ℕ} [NeZero q] [NeZero s]
    (hs : s ∣ q) (D : Set ℝ) (β : ℝ) (b : (ZMod s)ˣ) :
    (primitiveFiberSelectionRatio hs D β b : ℂ) =
      finiteFiberMean (ZMod.unitsMap hs) (primitiveUnitSelection D β) b := by
  classical
  unfold primitiveFiberSelectionRatio finiteFiberMean
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  congr 1
  let U : Finset (ZMod q)ˣ := univ.filter (fun a => ZMod.unitsMap hs a = b)
  let P (a : (ZMod q)ˣ) := ((a : ZMod q).val : ℝ) / q + β ∈ D
  have hFilter : U.filter P = univ.filter (fun a => ZMod.unitsMap hs a = b ∧ P a) := by
    ext a
    simp only [U, mem_filter, mem_univ, true_and]
  change ((univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b ∧ P a)).card : ℂ) =
    ∑ a ∈ U, (if P a then (1 : ℂ) else 0)
  rw [← sum_filter, hFilter, sum_const, nsmul_eq_mul, mul_one]

theorem ofReal_primitiveConductorSelectionWeight_eq {q : ℕ} [NeZero q]
    (c : ℕ) (hc : c ∣ q) (D : Set ℝ) (β : ℝ) (a : (ZMod q)ˣ) :
    (primitiveConductorSelectionWeight c hc D β a : ℂ) =
      primitiveExactConductorMean c hc (primitiveUnitSelection D β) a := by
  classical
  unfold primitiveConductorSelectionWeight primitiveExactConductorMean
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro s _
  let : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
  let hs := (Nat.dvd_of_mem_divisors s.property).trans hc
  change (((ArithmeticFunction.moebius (c / s.val) : ℝ) *
    primitiveFiberSelectionRatio hs D β (ZMod.unitsMap hs a) : ℝ) : ℂ) =
    (ArithmeticFunction.moebius (c / s.val) : ℂ) *
      finiteFiberMean (ZMod.unitsMap hs) (primitiveUnitSelection D β) (ZMod.unitsMap hs a)
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, ofReal_primitiveFiberSelectionRatio_eq]

/-- The weight removed in the frozen integral is exactly the short-conductor
projection of the actual numerator selection indicator. -/
theorem ofReal_primitiveLowConductorSelectionWeight_eq {q : ℕ} [NeZero q]
    (n a : ℕ) (ha : a.Coprime q) (D : Set ℝ) (β : ℝ) :
    (primitiveLowConductorSelectionWeight n D q a β : ℂ) =
      primitiveShortConductorMean ((n : ℝ) ^ (23 / 100 : ℝ))
        (primitiveUnitSelection D β) (ZMod.unitOfCoprime a ha) := by
  classical
  simp only [primitiveLowConductorSelectionWeight, dite_eq_left (NeZero.pos q), dite_eq_left ha,
    Complex.ofReal_sum, ofReal_primitiveConductorSelectionWeight_eq, primitiveShortConductorMean]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.ofReal_primitiveLowConductorSelectionWeight_eq
