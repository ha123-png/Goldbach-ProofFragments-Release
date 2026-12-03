import DyadicOrbitDenominator
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Goldbach.PrivateResearch

private theorem rational_num_div_den (c : ℚ) : c = (c.num : ℚ) / (c.den : ℚ) := by
  nth_rw 1 [← Rat.num_divInt_den c]
  rw [Rat.divInt_eq_div, Int.cast_natCast]

private theorem reduced_nat_fraction (c : ℚ) (h0 : 0 ≤ c.num) (h1 : c.num ≤ (c.den : ℤ)) :
    ∃ a : ℕ, a ≤ c.den ∧ a.Coprime c.den ∧ (c : ℝ) = (a : ℝ) / (c.den : ℝ) := by
  have hCast : (c.num.natAbs : ℤ) = c.num := Int.natAbs_of_nonneg h0
  have hCastR : (c.num.natAbs : ℝ) = c.num := calc
    _ = ((c.num.natAbs : ℤ) : ℝ) := by simp
    _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hCast
  have hLe : c.num.natAbs ≤ c.den := by
    rw [← hCast] at h1
    exact_mod_cast h1
  exact ⟨c.num.natAbs, hLe, c.reduced, by rw [Rat.cast_def, hCastR]⟩

private theorem squarefree_half_shift_small_denominator (c : ℚ) {q : ℕ}
    (hq : 0 < q) (hdv : c.den ∣ 2 * q) (hs : Squarefree c.den) :
    ∃ b : ℤ, (c + (b : ℚ) / 2).den ≤ q := by
  by_cases hEven : 2 ∣ c.den
  · obtain ⟨a, ha⟩ := hEven
    have ha0 : 0 < a := by have h := c.pos; omega
    have had : a ∣ q := Nat.dvd_of_mul_dvd_mul_left Nat.two_pos (by simpa only [ha] using hdv)
    have haOdd : Odd a := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro haEven
      have hu := hs 2 (ha ▸ Nat.mul_dvd_mul_left 2 haEven)
      have hu' : (2 : ℕ) = 1 := Nat.isUnit_iff.mp hu
      omega
    have haOddZ : Odd (a : ℤ) := by exact_mod_cast haOdd
    have hcOdd : Odd c.num := Int.natAbs_odd.mp
      (Nat.coprime_two_right.mp (c.reduced.coprime_dvd_right ⟨a, ha⟩))
    obtain ⟨u, hu⟩ := hcOdd.add_odd haOddZ
    have huQ : (c.num : ℚ) + (a : ℚ) = (u : ℚ) + (u : ℚ) := by exact_mod_cast hu
    have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha0.ne'
    have he : c + (1 : ℚ) / 2 = Rat.divInt u (a : ℤ) := by
      calc
        c + (1 : ℚ) / 2 = (c.num : ℚ) / (c.den : ℚ) + 1 / 2 :=
          congrArg (fun x : ℚ => x + 1 / 2) (rational_num_div_den c)
        _ = Rat.divInt u (a : ℤ) := by
          rw [ha, Rat.divInt_eq_div]
          push_cast
          field_simp [haQ]
          linarith only [huQ]
    have heu : (Rat.divInt u (a : ℤ)).den ∣ a :=
      Int.natCast_dvd_natCast.mp (Rat.den_dvd u (a : ℤ))
    refine ⟨1, ?_⟩
    rw [Int.cast_one, he]
    exact (Nat.le_of_dvd ha0 heu).trans (Nat.le_of_dvd hq had)
  · have hcOdd : Odd c.den := by
      rwa [← Nat.not_even_iff_odd, even_iff_two_dvd]
    have hd : c.den ∣ q := hcOdd.coprime_two_right.dvd_of_dvd_mul_left hdv
    exact ⟨0, by simpa using Nat.le_of_dvd hq hd⟩

private theorem squarefree_center_hits_shallow_guard
    {j W q : ℕ} {r t : ℝ} {B : Set ℝ} {center : ℚ}
    (hB : ∀ u : ℝ, u ∈ B ↔ ∃ q' a : ℕ, 0 < q' ∧ q' ≤ W / 2 ∧
      a ≤ q' ∧ a.Coprime q' ∧ |u - (a : ℝ) / q'| ≤ r)
    (hq : 0 < q) (hqW : q ≤ W / 2) (hdv : center.den ∣ 2 * q)
    (hs : Squarefree center.den) (hClose : |t - (center : ℝ)| ≤ r) :
    ∃ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ (j + 1) ∈ B := by
  obtain ⟨b, hb⟩ := squarefree_half_shift_small_denominator center hq hdv hs
  let c := center + (b : ℚ) / 2
  let w : ℤ := ⌊c⌋
  let e := c - (w : ℚ)
  have hDen : e.den = c.den := Rat.sub_intCast_den c w
  have hE0 : 0 ≤ e := sub_nonneg.mpr (Int.floor_le c)
  have hE1 : e < 1 := sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using Int.lt_floor_add_one c)
  have hPos : 0 < (e.den : ℚ) := Nat.cast_pos.mpr e.pos
  have hQ : (e.num : ℚ) ≤ e.den := by
    rw [rational_num_div_den e] at hE1
    exact ((div_lt_iff₀ hPos).mp hE1).le.trans_eq (one_mul _)
  have hNum : e.num ≤ (e.den : ℤ) := by exact_mod_cast hQ
  obtain ⟨a, ha, hCoprime, hReal⟩ := reduced_nat_fraction e (Rat.num_nonneg.mpr hE0) hNum
  let z : ℤ := b * ((2 ^ j : ℕ) : ℤ) - w * ((2 ^ (j + 1) : ℕ) : ℤ)
  have hz : (z : ℝ) / (2 : ℝ) ^ (j + 1) = (b : ℝ) / 2 - (w : ℝ) := by
    dsimp only [z]
    push_cast
    rw [pow_succ]
    have hp : (2 : ℝ)^j ≠ 0 := by positivity
    field_simp [hp]
  have hc : (e : ℝ) = (center : ℝ) + ((b : ℝ) / 2 - (w : ℝ)) := by
    dsimp only [e, c]
    push_cast
    ring
  refine ⟨z, (hB _).2 ⟨e.den, a, e.pos, ?_, ha, hCoprime, ?_⟩⟩
  · rw [hDen]
    exact hb.trans hqW
  · rw [← hReal, hc, hz, add_sub_add_right_eq_sub]
    exact hClose

/-- A point admitted by the shallow orbit and rejected by the deeper orbit
has a nearby reduced center whose Möbius coefficient vanishes. Its denominator
divides the deeper grid size times an original denominator. -/
theorem dyadicNestedGuard_zero_model_divisor_center
    {j d W : ℕ} {r t : ℝ} {B : Set ℝ}
    (hB : ∀ u : ℝ, u ∈ B ↔ ∃ q a : ℕ, 0 < q ∧ q ≤ W / 2 ∧
      a ≤ q ∧ a.Coprime q ∧ |u - (a : ℝ) / q| ≤ r)
    (ht : t ∈ Set.Icc 0 1) (hGap : r * ((2 ^ (d + 1) * W : ℕ) : ℝ) < 1)
    (hShallow : ∀ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ (j + 1) ∉ B)
    (hDeep : ¬ ∀ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ (d + 1) ∉ B) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ 2 ^ (d + 1) * W ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ r ∧ ArithmeticFunction.moebius q = 0 ∧
      ∃ q₀ : ℕ, 0 < q₀ ∧ q₀ ≤ W / 2 ∧ q ∣ 2 ^ (d + 1) * q₀ := by
  simp only [not_forall, not_not] at hDeep
  obtain ⟨z, hz⟩ := hDeep
  obtain ⟨q, a, hq, hqW, _, hcop, hArc⟩ := (hB _).mp hz
  let original : ℚ := Rat.mk' (a : ℤ) q hq.ne' (by simpa only [Int.natAbs_natCast] using hcop)
  let center := dyadicOrbitCenter original (-z) (d + 1) 0
  have hOriginalDen : original.den = q := rfl
  have hOriginal : (original : ℝ) = (a : ℝ) / q := by
    rw [Rat.cast_def]
    simp [original]
  have hClose : |t - (center : ℝ)| ≤ r := by
    have hShift : t - (center : ℝ) = t + (z : ℝ) / (2 : ℝ) ^ (d + 1) - (original : ℝ) := by
      dsimp only [center]
      rw [cast_dyadicOrbitCenter, Int.cast_neg, Int.cast_zero, sub_zero, neg_div]
      ring
    rwa [hShift, hOriginal]
  have hZero : ArithmeticFunction.moebius center.den = 0 := by
    by_contra hμ
    have hs := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
    have hdv : center.den ∣ 2 * q := by
      simpa only [hOriginalDen] using dyadicOrbitCenter_den_dvd_two_mul hs
    obtain ⟨u, hu⟩ := squarefree_center_hits_shallow_guard hB hq hqW hdv hs hClose
    exact hShallow u hu
  have hDvd : center.den ∣ 2 ^ (d + 1) * q := by
    simpa only [hOriginalDen] using dyadicOrbitCenter_den_dvd original (-z) (d + 1) 0
  have hBound : center.den ≤ 2 ^ (d + 1) * W :=
    (Nat.le_of_dvd (Nat.mul_pos (by positivity) hq) hDvd).trans
      (Nat.mul_le_mul_left _ (hqW.trans (Nat.div_le_self _ _)))
  have hqr : 0 < (center.den : ℝ) := Nat.cast_pos.mpr center.pos
  have hr : 0 ≤ r := (abs_nonneg _).trans hClose
  have hScaled : |t * (center.den : ℝ) - center.num| < 1 := by
    rw [Rat.cast_def] at hClose
    have h := mul_le_mul_of_nonneg_right hClose hqr.le
    rw [← abs_of_pos hqr, ← abs_mul, abs_of_pos hqr, sub_mul,
      div_mul_cancel₀ _ hqr.ne'] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hBound) hr)).trans_lt hGap
  obtain ⟨hl, hu⟩ := abs_lt.mp hScaled
  have ht0 : 0 ≤ t * (center.den : ℝ) := mul_nonneg ht.1 hqr.le
  have ht1 : t * (center.den : ℝ) ≤ center.den := by
    simpa using mul_le_mul_of_nonneg_right ht.2 hqr.le
  have hLower : (-1 : ℤ) < center.num := by
    exact_mod_cast (show (-1 : ℝ) < center.num by linarith only [ht0, hu])
  have hUpper : center.num < (center.den : ℤ) + 1 := by
    exact_mod_cast (show (center.num : ℝ) < center.den + 1 by linarith only [ht1, hl])
  obtain ⟨b, hb, hbCop, hbR⟩ := reduced_nat_fraction center (by omega) (by omega)
  exact ⟨center.den, b, center.pos, hBound, hb, hbCop,
    by simpa only [hbR] using hClose, hZero, q, hq, hqW, hDvd⟩

/-- The reduced zero-model center within the uniform denominator cutoff. -/
theorem dyadicNestedGuard_zero_model_center
    {j d W : ℕ} {r t : ℝ} {B : Set ℝ}
    (hB : ∀ u : ℝ, u ∈ B ↔ ∃ q a : ℕ, 0 < q ∧ q ≤ W / 2 ∧
      a ≤ q ∧ a.Coprime q ∧ |u - (a : ℝ) / q| ≤ r)
    (ht : t ∈ Set.Icc 0 1) (hGap : r * ((2 ^ (d + 1) * W : ℕ) : ℝ) < 1)
    (hShallow : ∀ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ (j + 1) ∉ B)
    (hDeep : ¬ ∀ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ (d + 1) ∉ B) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ 2 ^ (d + 1) * W ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ r ∧ ArithmeticFunction.moebius q = 0 := by
  obtain ⟨q, a, hq, hqW, ha, hCoprime, hNear, hZero, _⟩ :=
    dyadicNestedGuard_zero_model_divisor_center hB ht hGap hShallow hDeep
  exact ⟨q, a, hq, hqW, ha, hCoprime, hNear, hZero⟩

/-- Every translate tested at the shallow depth also occurs at the deeper depth. -/
theorem dyadicOrbitAvoid_antitone_depth {j d : ℕ} (hjd : j ≤ d) (B : Set ℝ) :
    {t : ℝ | ∀ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ (d + 1) ∉ B} ⊆
      {t : ℝ | ∀ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ (j + 1) ∉ B} := by
  intro t ht z
  have hPow : (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (d - j) := by
    rw [← pow_add]
    congr 1
    omega
  have h := ht (z * ((2 ^ (d - j) : ℕ) : ℤ))
  have he : ((z * ((2 ^ (d - j) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (d + 1) =
      (z : ℝ) / (2 : ℝ) ^ (j + 1) := by
    push_cast
    rw [hPow]
    exact mul_div_mul_right _ _ (by positivity)
  rw [he] at h
  exact h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.dyadicNestedGuard_zero_model_center
#print axioms Goldbach.PrivateResearch.dyadicNestedGuard_zero_model_divisor_center
#print axioms Goldbach.PrivateResearch.dyadicOrbitAvoid_antitone_depth
