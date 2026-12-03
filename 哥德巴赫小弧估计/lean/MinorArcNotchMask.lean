module

public import VaughanTypeIOriginalSections
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Finset OAI.Problem337

namespace Goldbach.PrivateResearch

/-- The normalized Fejér polynomial, with value one at integer arguments
when the number of terms is positive. -/
noncomputable def normalizedFejer (M : ℕ) (x : ℝ) : ℝ :=
  (‖∑ j ∈ range M, RealPhase.phase ((j : ℝ) * x)‖ / (M : ℝ))^2

/-- Product of the small-denominator Fejér factors. -/
noncomputable def minorArcNotchMask (M Q : ℕ) (t : ℝ) : ℝ :=
  ∏ r ∈ Icc 1 Q, (1 - normalizedFejer M ((r : ℝ) * t))

theorem normalizedFejer_nonneg (M : ℕ) (x : ℝ) : 0 ≤ normalizedFejer M x :=
  sq_nonneg _

theorem normalizedFejer_le_one {M : ℕ} (hM : 0 < M) (x : ℝ) :
    normalizedFejer M x ≤ 1 := by
  have hEnv : RealPhase.envelope M x ≤ (M : ℝ) := by
    unfold RealPhase.envelope
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have h := (div_le_one hm).mpr ((RealPhase.norm_sum_phase_le_envelope x M).trans hEnv)
  simpa only [normalizedFejer, one_pow] using
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hm.le) h 2

theorem normalizedFejer_intCast {M : ℕ} (hM : 0 < M) (z : ℤ) :
    normalizedFejer M (z : ℝ) = 1 := by
  have hPhase (j : ℕ) : RealPhase.phase ((j : ℝ) * (z : ℝ)) = 1 := by
    have he : RealPhase.phase ((j : ℝ) * (z : ℝ)) =
        Complex.exp ((((j : ℤ) * z : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      unfold RealPhase.phase
      congr 1
      push_cast
      ring
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
  have hm : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  simp only [normalizedFejer, hPhase, sum_const, card_range, nsmul_one,
    Complex.norm_natCast, div_self hm, one_pow]

theorem minorArcNotchMask_nonneg_le_one {M : ℕ} (hM : 0 < M) (Q : ℕ) (t : ℝ) :
    0 ≤ minorArcNotchMask M Q t ∧ minorArcNotchMask M Q t ≤ 1 := by
  have hFactors (r : ℕ) : 0 ≤ 1 - normalizedFejer M ((r : ℝ) * t) :=
    sub_nonneg.mpr (normalizedFejer_le_one hM _)
  refine ⟨prod_nonneg (fun r _ => hFactors r),
    prod_le_one₀ (fun r _ => hFactors r) (fun r _ => ?_)⟩
  exact sub_le_self _ (normalizedFejer_nonneg M _)

theorem continuous_minorArcNotchMask (M Q : ℕ) : Continuous (minorArcNotchMask M Q) := by
  unfold minorArcNotchMask normalizedFejer RealPhase.phase
  fun_prop

theorem minorArcNotchMask_rat_eq_zero {M Q r : ℕ} (hM : 0 < M)
    (hr : 0 < r) (hrQ : r ≤ Q) (a : ℤ) :
    minorArcNotchMask M Q ((a : ℝ) / (r : ℝ)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hr, hrQ⟩)
  have hrR : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  rw [mul_comm, div_mul_cancel₀ _ hrR, normalizedFejer_intCast hM, sub_self]

theorem normalizedFejer_le_of_rational_approx {M q r : ℕ} (hM : 0 < M)
    (hq : 0 < q) (hr : 0 < r) (hrq : 2*r ≤ q) {a : ℤ} {t : ℝ}
    (hCop : IsCoprime a (q : ℤ)) (hApprox : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)^2) :
    normalizedFejer M ((r : ℝ)*t) ≤ ((q : ℝ)/(M : ℝ))^2 := by
  have hSmall : (2 : ℤ) * |(r : ℤ)| ≤ q := by
    rw [abs_of_nonneg (Int.natCast_nonneg r)]
    exact_mod_cast hrq
  have hRne : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hDist : 1 / (2 * (q : ℝ)) ≤ RealPhase.integerDistance ((r : ℝ)*t) := by
    simpa only [RationalPhaseSpacing.intDistance_eq_abs_sub_round, RealPhase.integerDistance,
      Int.cast_natCast, mul_comm] using
      RationalPhaseSpacing.intDistance_lower_bound t a q hq hCop hApprox r hRne hSmall
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hDpos : 0 < RealPhase.integerDistance ((r : ℝ)*t) :=
    (by positivity : 0 < 1 / (2 * (q : ℝ))).trans_le hDist
  have hRecip : 1 / (2 * RealPhase.integerDistance ((r : ℝ)*t)) ≤ (q : ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hDpos)).mpr
    have h := (div_le_iff₀ (mul_pos (by norm_num) hqR)).mp hDist
    nlinarith only [h]
  have hEnv : RealPhase.envelope M ((r : ℝ)*t) ≤ (q : ℝ) := by
    rw [RealPhase.envelope, ite_eq_right hDpos.ne']
    exact (min_le_right _ _).trans hRecip
  have hSum := (RealPhase.norm_sum_phase_le_envelope ((r : ℝ)*t) M).trans hEnv
  have hMreal : 0 ≤ (M : ℝ) := (Nat.cast_pos.mpr hM).le
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hMreal)
    (div_le_div_of_nonneg_right hSum hMreal) 2

private theorem one_sub_sum_le_prod_sub {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (h0 : ∀ r ∈ S, 0 ≤ f r) (h1 : ∀ r ∈ S, f r ≤ 1) :
    1 - (∑ r ∈ S, f r) ≤ ∏ r ∈ S, (1 - f r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    have h0S : ∀ u ∈ S, 0 ≤ f u := fun u hu => h0 u (mem_insert_of_mem hu)
    have h1S : ∀ u ∈ S, f u ≤ 1 := fun u hu => h1 u (mem_insert_of_mem hu)
    have hNonneg : 0 ≤ 1 - f r := sub_nonneg.mpr (h1 r (mem_insert_self _ _))
    have hMult := mul_le_mul_of_nonneg_left (ih h0S h1S) hNonneg
    have hCross := mul_nonneg (h0 r (mem_insert_self _ _)) (sum_nonneg h0S)
    rw [sum_insert hr, prod_insert hr]
    nlinarith only [hMult, hCross]

theorem minorArcNotchMask_leakage {M Q q : ℕ} (hM : 0 < M) (hq : 0 < q)
    (hQq : 2*Q ≤ q) {a : ℤ} {t : ℝ} (hCop : IsCoprime a (q : ℤ))
    (hApprox : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)^2) :
    1 - (Q : ℝ) * ((q : ℝ)/(M : ℝ))^2 ≤ minorArcNotchMask M Q t := by
  let f (r : ℕ) := normalizedFejer M ((r : ℝ)*t)
  have hSmall : (∑ r ∈ Icc 1 Q, f r) ≤ (Q : ℝ) * ((q : ℝ)/(M : ℝ))^2 := calc
    _ ≤ ∑ r ∈ Icc 1 Q, ((q : ℝ)/(M : ℝ))^2 := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
      exact normalizedFejer_le_of_rational_approx hM hq hr₁ (by omega) hCop hApprox
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  exact (sub_le_sub_left hSmall 1).trans
    (one_sub_sum_le_prod_sub (Icc 1 Q) f
      (fun r _ => normalizedFejer_nonneg M _) (fun r _ => normalizedFejer_le_one hM _))

end Goldbach.PrivateResearch

/- The signed frequencies of one factor are r(j-k), with 0 ≤ j,k < M.
The product therefore has absolute frequencies at most
(M-1) * (1+2+...+Q) = (M-1)*Q*(Q+1)/2.
For a uniform lower bound 1-η up to denominator qMax, it suffices that
M ≥ qMax * sqrt(Q/η), in addition to q ≥ 2*Q.
These bandwidth and parameter observations are mathematical consequences
of the expansion and are not used in the checked Lean estimates. -/

#print axioms Goldbach.PrivateResearch.minorArcNotchMask_rat_eq_zero
#print axioms Goldbach.PrivateResearch.minorArcNotchMask_leakage
