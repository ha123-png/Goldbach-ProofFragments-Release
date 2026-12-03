import NearRootRationalModel
import VaughanTypeIOriginalSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Goldbach.PrivateResearch

-- The phase and geometric-sum estimates come from the narrow local copy of
-- the verified UnconditionalMinorFiveSixths source in VaughanTypeIOriginalSections.
private theorem sharpUnitExpSum_le_reciprocal (n : ℕ) {β : ℝ}
    (hβ : 0 < |β|) (hHalf : |β| ≤ 1 / 2) :
    ‖sharpUnitExpSum n β‖ ≤ 1 / (2 * |β|) := by
  have hArg : Real.pi * |β| ≤ Real.pi / 2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hHalf Real.pi_pos.le
  have hSin := Real.mul_le_sin (x := Real.pi * |β|)
    (mul_nonneg Real.pi_pos.le (abs_nonneg β)) hArg
  rw [show 2 / Real.pi * (Real.pi * |β|) = 2 * |β| by
    field_simp [Real.pi_ne_zero]] at hSin
  have hCompare : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    have hAbsSin : |Real.sin (Real.pi * |β|)| = |Real.sin (Real.pi * β)| := by
      rcases le_or_gt 0 β with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h.le, mul_neg, Real.sin_neg, abs_neg]
    exact (hSin.trans (le_abs_self _)).trans_eq hAbsSin
  have hSinPos : 0 < |Real.sin (Real.pi * β)| :=
    (mul_pos (by norm_num : (0 : ℝ) < 2) hβ).trans_le hCompare
  have hPhase (k : ℕ) :
      Complex.exp (((2 * Real.pi * ((k : ℝ) * β) : ℝ) : ℂ) * Complex.I) =
        OAI.Problem337.RealPhase.phase ((k : ℝ) * β) := by
    rw [OAI.Problem337.RealPhase.phase, mul_comm Complex.I]
  calc
    ‖sharpUnitExpSum n β‖ ≤ 1 / |Real.sin (Real.pi * β)| := by
      unfold sharpUnitExpSum
      simp_rw [hPhase, OAI.Problem337.RealPhase.phase_nat_mul]
      exact OAI.Problem337.norm_geometric_phase_sum_le (abs_pos.mp hSinPos) (n + 1)
    _ ≤ 1 / (2 * |β|) := one_div_le_one_div_of_le (by positivity) hCompare

/-- The sharp Möbius–totient model is dominated by the positive rational peak
profile at every displacement between one inverse cutoff and half a period. -/
theorem twice_norm_nearRootRationalModel_sq_le_envelope {n q : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hq : 0 < q) (hHalf : |β| ≤ 1 / 2)
    (hFar : 1 ≤ (n : ℝ) * |β|) :
    2 * ‖nearRootRationalModel n q β‖ ^ 2 ≤
      4 * (n : ℝ) ^ 2 / ((q.totient : ℝ) ^ 2 * (1 + ((n : ℝ) * β) ^ 2)) := by
  let x := (n : ℝ) * |β|
  have hx : 1 ≤ x := hFar
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hβ : 0 < |β| := pos_of_mul_pos_right hx0 hnR.le
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hMu : (|ArithmeticFunction.moebius q| : ℝ) ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hModel : ‖nearRootRationalModel n q β‖ ≤ (n : ℝ) / ((q.totient : ℝ) * x) := by
    rw [nearRootRationalModel, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
    calc
      _ ≤ (1 / (q.totient : ℝ)) * (1 / (2 * |β|)) :=
        mul_le_mul (div_le_div_of_nonneg_right hMu hφ.le)
          (sharpUnitExpSum_le_reciprocal n hβ hHalf) (norm_nonneg _) (by positivity)
      _ ≤ (1 / (q.totient : ℝ)) * (1 / |β|) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hβ (le_mul_of_one_le_left hβ.le (by norm_num))) (by positivity)
      _ = _ := by
        dsimp only [x]
        field_simp [hφ.ne', hβ.ne', hnR.ne']
  have hSquare : ((n : ℝ) * β) ^ 2 = x ^ 2 := by
    dsimp only [x]
    rw [mul_pow, mul_pow, sq_abs]
  have hWidth : 1 + x ^ 2 ≤ 2 * x ^ 2 := by
    nlinarith only [hx, sq_nonneg (x - 1)]
  calc
    _ ≤ 2 * ((n : ℝ) / ((q.totient : ℝ) * x)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hModel 2) (by norm_num)
    _ = 4 * (n : ℝ) ^ 2 / (2 * (q.totient : ℝ) ^ 2 * x ^ 2) := by
      field_simp [hφ.ne', hx0.ne']
      ring
    _ ≤ _ := by
      rw [hSquare]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc
        _ ≤ (q.totient : ℝ) ^ 2 * (2 * x ^ 2) :=
          mul_le_mul_of_nonneg_left hWidth (sq_nonneg _)
        _ = _ := by ring

theorem nearRootRationalModel_eq_zero_of_moebius_eq_zero (n : ℕ) {q : ℕ} (β : ℝ)
    (hμ : ArithmeticFunction.moebius q = 0) : nearRootRationalModel n q β = 0 := by
  simp [nearRootRationalModel, hμ]

theorem nearRootRationalModel_eq_zero_of_not_squarefree (n : ℕ) {q : ℕ} (β : ℝ)
    (hq : ¬ Squarefree q) : nearRootRationalModel n q β = 0 :=
  nearRootRationalModel_eq_zero_of_moebius_eq_zero n β
    (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.twice_norm_nearRootRationalModel_sq_le_envelope
#print axioms Goldbach.PrivateResearch.nearRootRationalModel_eq_zero_of_moebius_eq_zero
#print axioms Goldbach.PrivateResearch.nearRootRationalModel_eq_zero_of_not_squarefree
