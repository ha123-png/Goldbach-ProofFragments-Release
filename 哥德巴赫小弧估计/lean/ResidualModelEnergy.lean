module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

public section

open Finset Set MeasureTheory

namespace Goldbach.PrivateResearch

/-- Charge a high spectral residual to the integrated energy of its covering models.
The cover may overlap, and a different model may witness each point. -/
theorem residual_cost_from_cover
    (Q : Finset ℕ) (A : ℕ → Finset ℕ) (R : Set ℝ) (U : ℕ → ℕ → Set ℝ)
    (M : ℝ → ℂ) (P : ℕ → ℕ → ℝ → ℂ) (y : ℝ)
    (hIntegrable : ∀ q ∈ Q, ∀ a ∈ A q, IntervalIntegrable
      ((U q a).indicator (fun t => ‖P q a t‖ ^ 2)) volume 0 1)
    (hSmall : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ R → 256 * ‖M t‖ ^ 2 ≤ y)
    (hCover : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ R →
      ∃ q ∈ Q, ∃ a ∈ A q, t ∈ U q a ∧ y / 64 < ‖M t - P q a t‖ ^ 2) :
    y * (∫ t in (0 : ℝ)..1, R.indicator (fun _ => (1 : ℝ)) t) ≤
      256 * ∑ q ∈ Q, ∑ a ∈ A q, ∫ t in (0 : ℝ)..1,
        (U q a).indicator (fun u => ‖P q a u‖ ^ 2) t := by
  classical
  let p (q a : ℕ) := (U q a).indicator (fun t => ‖P q a t‖ ^ 2)
  let g (t : ℝ) := ∑ q ∈ Q, ∑ a ∈ A q, p q a t
  have hp (q a : ℕ) (t : ℝ) : 0 ≤ p q a t :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hg₀ (t : ℝ) : 0 ≤ g t :=
    Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => hp q a t
  have hqInt (q : ℕ) (hq : q ∈ Q) :
      IntervalIntegrable (fun t => ∑ a ∈ A q, p q a t) volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (A q) (hIntegrable q hq)
  have hg : IntervalIntegrable g volume 0 1 := by
    simpa only [g, Finset.sum_fn] using IntervalIntegrable.sum Q hqInt
  have hgEq : (∫ t in (0 : ℝ)..1, g t) =
      ∑ q ∈ Q, ∑ a ∈ A q, ∫ t in (0 : ℝ)..1, p q a t := by
    unfold g
    rw [intervalIntegral.integral_finsetSum hqInt]
    exact Finset.sum_congr rfl fun q hq => intervalIntegral.integral_finsetSum (hIntegrable q hq)
  rw [← hgEq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  let f (t : ℝ) := y * R.indicator (fun _ => (1 : ℝ)) t
  change (∫ t in (0 : ℝ)..1, f t) ≤ ∫ t in (0 : ℝ)..1, 256 * g t
  by_cases hf : IntervalIntegrable f volume 0 1
  · apply intervalIntegral.integral_mono_on zero_le_one hf (hg.const_mul 256)
    intro t ht
    by_cases hr : t ∈ R
    · obtain ⟨q, hq, a, ha, hu, hres⟩ := hCover t ht hr
      have hP : ‖P q a t‖ ^ 2 ≤ g t := by
        have heq : p q a t = ‖P q a t‖ ^ 2 := Set.indicator_of_mem hu _
        rw [← heq]
        exact (Finset.single_le_sum (fun a _ => hp q a t) ha).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hp i j t)) hq)
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (M t) (P q a t)) 2
      simp only [f, Set.indicator_of_mem hr, mul_one]
      nlinarith only [htri, hres, hSmall t ht hr, hP, sq_nonneg (‖M t‖ - ‖P q a t‖)]
    · simpa [f, Set.indicator_of_notMem hr] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) (hg₀ t)
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun t => mul_nonneg (by norm_num) (hg₀ t))

end Goldbach.PrivateResearch
