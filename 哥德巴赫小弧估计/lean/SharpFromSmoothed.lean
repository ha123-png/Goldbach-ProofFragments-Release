module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open MeasureTheory AddCircle

namespace Goldbach.PrivateResearch

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Finite Fourier multiplication, with the sharp endpoint included. -/
theorem finite_multiplier (n : ℕ) (w : ℕ → ℂ) (F : AddCircle (1 : ℝ) → ℂ)
    (hF : Integrable F haarAddCircle) (x : AddCircle (1 : ℝ)) :
    (∫ t, (∑ k ∈ Finset.range (n + 1),
      w k * fourier (k : ℤ) x * fourier (-(k : ℤ)) t) * F t ∂haarAddCircle) =
       ∑ k ∈ Finset.range (n + 1), w k * fourier (k : ℤ) x * fourierCoeff F (k : ℤ) := by
  simp_rw [Finset.sum_mul, mul_assoc (w _ * _)]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, fourierCoeff]
    rfl
  · intro k _
    simpa only [smul_eq_mul] using
      (hF.fourier_smul (-(k : ℤ))).const_mul (w k * fourier (k : ℤ) x)

/-- Undo exponential damping exactly; inputs only need their nonnegative Fourier coefficients. -/
theorem remove_exponential_weight (n : ℕ) (X : ℝ) (a : ℕ → ℂ)
    (F : AddCircle (1 : ℝ) → ℂ) (hF : Integrable F haarAddCircle)
    (hcoeff : ∀ k ≤ n, fourierCoeff F (k : ℤ) = a k * (Real.exp (-(k : ℝ) / X) : ℂ))
    (x : AddCircle (1 : ℝ)) :
    (∫ t, (∑ k ∈ Finset.range (n + 1), (Real.exp ((k : ℝ) / X) : ℂ) *
       fourier (k : ℤ) x * fourier (-(k : ℤ)) t) * F t ∂haarAddCircle) =
       ∑ k ∈ Finset.range (n + 1), a k * fourier (k : ℤ) x := by
  rw [finite_multiplier _ _ _ hF]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hcoeff k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), neg_div, Real.exp_neg,
      Complex.ofReal_inv]
  have h : (Real.exp ((k : ℝ) / X) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  field_simp

/-- A regularized inverse-distance envelope on the circle or any pseudometric space. -/
def distanceEnvelope {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (x y : E) : ℝ :=
  (δ + dist x y)⁻¹

theorem envelope_product {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    (hδ : 0 < δ) (x t z : E) :
    distanceEnvelope δ x t * distanceEnvelope δ t z ≤
      distanceEnvelope δ x z * (distanceEnvelope δ x t + distanceEnvelope δ t z) := by
  have hxt := add_pos_of_pos_of_nonneg hδ (dist_nonneg (x := x) (y := t))
  have htz := add_pos_of_pos_of_nonneg hδ (dist_nonneg (x := t) (y := z))
  have hxz := add_pos_of_pos_of_nonneg hδ (dist_nonneg (x := x) (y := z))
  unfold distanceEnvelope
  field_simp
  linarith [dist_triangle x t z]

/-- Convolving two inverse-distance envelopes costs at most the sum of their
individual integral bounds. This retains the distance to the rational centre. -/
theorem integrated_envelope {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {δ L : ℝ} (hδ : 0 < δ) (x z : E)
    (hx : Integrable (distanceEnvelope δ x) μ)
    (hz : Integrable (fun t => distanceEnvelope δ t z) μ)
    (hLx : ∫ t, distanceEnvelope δ x t ∂μ ≤ L)
    (hLz : ∫ t, distanceEnvelope δ t z ∂μ ≤ L) :
    ∫ t, distanceEnvelope δ x t * distanceEnvelope δ t z ∂μ ≤
      2 * L * distanceEnvelope δ x z := by
  have nn (u v : E) : 0 ≤ distanceEnvelope δ u v :=
    inv_nonneg.mpr (add_nonneg hδ.le dist_nonneg)
  have hsum := (hx.add hz).const_mul (distanceEnvelope δ x z)
  have hp : Integrable (fun t => distanceEnvelope δ x t * distanceEnvelope δ t z) μ := by
    apply hsum.mono' (hx.aestronglyMeasurable.mul hz.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nn x t) (nn t z))]
    exact envelope_product hδ x t z
  calc
    _ ≤ ∫ t, distanceEnvelope δ x z *
        (distanceEnvelope δ x t + distanceEnvelope δ t z) ∂μ :=
      integral_mono hp hsum (fun t => envelope_product hδ x t z)
    _ = distanceEnvelope δ x z *
        ((∫ t, distanceEnvelope δ x t ∂μ) + ∫ t, distanceEnvelope δ t z ∂μ) := by
      rw [integral_const_mul, integral_add hx hz]
    _ ≤ 2 * L * distanceEnvelope δ x z := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hLx hLz) (nn x z)
      linarith

end
end Goldbach.PrivateResearch
