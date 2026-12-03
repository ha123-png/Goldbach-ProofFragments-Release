import MinorArcNotchMask
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset OAI.Problem337

namespace Goldbach.PrivateResearch

theorem normalizedFejer_add_int (M : ℕ) (x : ℝ) (z : ℤ) :
    normalizedFejer M (x+(z:ℝ)) = normalizedFejer M x := by
  have hPhase (j : ℕ) : RealPhase.phase ((j : ℝ) * (z : ℝ)) = 1 := by
    have he : RealPhase.phase ((j : ℝ) * (z : ℝ)) =
        Complex.exp ((((j : ℤ)*z : ℤ):ℂ)*(2*Real.pi*Complex.I)) := by
      unfold RealPhase.phase
      congr 1
      push_cast
      ring
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
  simp only [normalizedFejer, mul_add, RealPhase.phase_add, hPhase, mul_one]

private theorem twice_abs_le_sin_pi {y : ℝ} (hy : |y| ≤ 1/2) :
    2*|y| ≤ |Real.sin (Real.pi*y)| := by
  have h {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2) : 2*u ≤ |Real.sin (Real.pi*u)| :=
    (sin_pi_mul_lower_on_middle hu le_rfl (by linarith)).trans (le_abs_self _)
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg] at hy ⊢
    simpa only [mul_neg, Real.sin_neg, abs_neg] using h (neg_pos.mpr hneg) hy
  · norm_num
  · rw [abs_of_pos hpos] at hy ⊢
    exact h hpos hy

/-- The squared normalized kernel dominates one quarter everywhere within
half a mesh spacing, including either endpoint of the cell. -/
theorem normalizedFejer_ge_quarter {M : ℕ} (hM : 0 < M) {x : ℝ}
    (hx : |x| ≤ 1/(2*(M:ℝ))) : (1/4 : ℝ) ≤ normalizedFejer M x := by
  by_cases h0 : x = 0
  · subst x
    simpa only [Int.cast_zero, normalizedFejer_intCast hM (0:ℤ)] using
      (show (1/4:ℝ) ≤ normalizedFejer M ((0:ℤ):ℝ) by rw [normalizedFejer_intCast hM]; norm_num)
  let D := ∑ j ∈ range M, RealPhase.phase ((j:ℝ)*x)
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hSin : ‖D‖ * (2 * |Real.sin (Real.pi*x)|) = 2 * |Real.sin (Real.pi*((M:ℝ)*x))| := by
    have h := congrArg norm (geom_sum_mul (RealPhase.phase x) M)
    rw [norm_mul, ← RealPhase.phase_nat_mul] at h
    have he : D = ∑ j ∈ range M, RealPhase.phase x ^ j := by
      simp only [D, RealPhase.phase_nat_mul]
    rw [he]
    simpa only [RealPhase.phase, norm_exp_phase_sub_one] using h
  have hMx : |(M:ℝ)*x| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos hm]
    have h := (le_div_iff₀ (show 0 < 2*(M:ℝ) by positivity)).mp hx
    nlinarith only [h]
  have hLo := twice_abs_le_sin_pi hMx
  rw [abs_mul, abs_of_pos hm] at hLo
  have hUp : |Real.sin (Real.pi*x)| ≤ 4*|x| := calc
    _ ≤ |Real.pi*x| := Real.abs_sin_le_abs
    _ = Real.pi*|x| := by rw [abs_mul,abs_of_pos Real.pi_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg x)
  have hD : (M:ℝ)/2 ≤ ‖D‖ := by
    apply (mul_le_mul_iff_of_pos_right (abs_pos.mpr h0)).mp
    nlinarith only [hSin,hLo,mul_le_mul_of_nonneg_left hUp (norm_nonneg D)]
  change _ ≤ (‖D‖/(M:ℝ))^2
  have hRatio : (1/2:ℝ) ≤ ‖D‖/(M:ℝ) := (le_div_iff₀ hm).mpr (by linarith)
  simpa only [show (1/2:ℝ)^2=1/4 by norm_num] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hRatio 2

theorem normalizedFejer_ge_quarter_of_near_integer {M : ℕ} (hM : 0 < M) {x : ℝ} (z : ℤ)
    (hx : |x-z| ≤ 1/(2*(M:ℝ))) : (1/4:ℝ) ≤ normalizedFejer M x := by
  have h := normalizedFejer_ge_quarter hM hx
  rwa [sub_eq_add_neg, ← Int.cast_neg, normalizedFejer_add_int] at h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.normalizedFejer_ge_quarter_of_near_integer
