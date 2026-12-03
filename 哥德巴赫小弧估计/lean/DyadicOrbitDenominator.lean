module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Rat.Cast.CharZero

public section

namespace Goldbach.PrivateResearch

/-- Translate a rational center by a dyadic shift, with an optional integer
adjustment for the choice of representative modulo one. -/
def dyadicOrbitCenter (center : ℚ) (numerator : ℤ) (depth : ℕ) (wrap : ℤ) : ℚ :=
  center + Rat.divInt numerator ((2 ^ depth : ℕ) : ℤ) - (wrap : ℚ)

theorem dyadicOrbitCenter_den_dvd (center : ℚ) (numerator : ℤ) (depth : ℕ) (wrap : ℤ) :
    (dyadicOrbitCenter center numerator depth wrap).den ∣ (2 : ℕ) ^ depth * center.den := by
  have hShift : (Rat.divInt numerator ((2 ^ depth : ℕ) : ℤ)).den ∣ (2 : ℕ) ^ depth :=
    Int.natCast_dvd_natCast.mp (Rat.den_dvd numerator ((2 ^ depth : ℕ) : ℤ))
  rw [dyadicOrbitCenter, Rat.sub_intCast_den]
  exact (Rat.add_den_dvd center _).trans
    (by simpa only [Nat.mul_comm center.den] using Nat.mul_dvd_mul_left center.den hShift)

/-- The displayed denominator of a reduced input is the denominator used in the divisibility
bound. -/
theorem dyadicOrbitCenter_den_dvd_of_reduced {a : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hReduced : a.natAbs.Coprime q) (numerator : ℤ) (depth : ℕ) (wrap : ℤ) :
    (dyadicOrbitCenter (Rat.divInt a (q : ℤ)) numerator depth wrap).den ∣ (2 : ℕ) ^ depth * q := by
  let center : ℚ := ⟨a, q, hq, hReduced⟩
  have hCenter : center = Rat.divInt a (q : ℤ) := Rat.mk_eq_divInt
  rw [← hCenter]
  exact dyadicOrbitCenter_den_dvd center numerator depth wrap

theorem dyadicOrbitCenter_den_dvd_two_mul {center : ℚ} {numerator : ℤ} {depth : ℕ}
    {wrap : ℤ} (hSquarefree : Squarefree (dyadicOrbitCenter center numerator depth wrap).den) :
    (dyadicOrbitCenter center numerator depth wrap).den ∣ 2 * center.den := by
  apply (hSquarefree.dvd_pow_iff_dvd (Nat.succ_ne_zero depth)).mp
  apply (dyadicOrbitCenter_den_dvd center numerator depth wrap).trans
  refine ⟨2 * center.den ^ depth, ?_⟩
  rw [mul_pow, pow_succ (2 : ℕ), pow_succ center.den]
  ac_rfl

theorem dyadicOrbitCenter_den_le_two_mul {center : ℚ} {numerator : ℤ} {depth : ℕ}
    {wrap : ℤ} (hSquarefree : Squarefree (dyadicOrbitCenter center numerator depth wrap).den) :
    (dyadicOrbitCenter center numerator depth wrap).den ≤ 2 * center.den :=
  Nat.le_of_dvd (Nat.mul_pos Nat.two_pos center.pos)
    (dyadicOrbitCenter_den_dvd_two_mul hSquarefree)

/-- A shifted center with nonzero Möbius weight stays below the cutoff when the
original denominator is at most half the cutoff. -/
theorem dyadicOrbitCenter_den_le_of_moebius_ne_zero {center : ℚ} {numerator : ℤ} {depth : ℕ}
    {wrap : ℤ} {cutoff : ℕ} (hCenter : center.den ≤ cutoff / 2)
    (hMoebius : ArithmeticFunction.moebius (dyadicOrbitCenter center numerator depth wrap).den ≠ 0) :
    (dyadicOrbitCenter center numerator depth wrap).den ≤ cutoff := by
  apply (dyadicOrbitCenter_den_le_two_mul
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hMoebius)).trans
  simpa only [Nat.mul_comm center.den] using (Nat.le_div_iff_mul_le Nat.two_pos).mp hCenter

theorem cast_dyadicOrbitCenter (center : ℚ) (numerator : ℤ) (depth : ℕ) (wrap : ℤ) :
    (dyadicOrbitCenter center numerator depth wrap : ℝ) =
      (center : ℝ) + ((numerator : ℝ) / (2 : ℝ) ^ depth - (wrap : ℝ)) := by
  have hPower : (((2 ^ depth : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ depth := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [dyadicOrbitCenter, Rat.cast_sub, Rat.cast_add, Rat.cast_divInt, Rat.cast_intCast,
    hPower, add_sub_assoc]

/-- Simultaneously translating the point and the center preserves the distance,
including when both are moved by the same integer to choose the representative. -/
theorem abs_sub_dyadicOrbitCenter (point : ℝ) (center : ℚ) (numerator : ℤ)
    (depth : ℕ) (wrap : ℤ) :
    |point + ((numerator : ℝ) / (2 : ℝ) ^ depth - (wrap : ℝ)) -
      (dyadicOrbitCenter center numerator depth wrap : ℝ)| = |point - (center : ℝ)| := by
  rw [cast_dyadicOrbitCenter, add_sub_add_right_eq_sub]

theorem dyadicOrbitCenter_arc_iff (point radius : ℝ) (center : ℚ) (numerator : ℤ)
    (depth : ℕ) (wrap : ℤ) :
    |point + ((numerator : ℝ) / (2 : ℝ) ^ depth - (wrap : ℝ)) -
      (dyadicOrbitCenter center numerator depth wrap : ℝ)| ≤ radius ↔
      |point - (center : ℝ)| ≤ radius := by
  rw [abs_sub_dyadicOrbitCenter]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.dyadicOrbitCenter_den_dvd_of_reduced
#print axioms Goldbach.PrivateResearch.dyadicOrbitCenter_den_dvd_two_mul
#print axioms Goldbach.PrivateResearch.dyadicOrbitCenter_den_le_of_moebius_ne_zero
#print axioms Goldbach.PrivateResearch.dyadicOrbitCenter_arc_iff
