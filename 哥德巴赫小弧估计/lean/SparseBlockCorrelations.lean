import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

private theorem sum_correlations_le_of_degree {ι : Type*} (S : Finset ι)
    (adj : ι → ι → Prop) [DecidableRel adj] (Δ : ℕ) (A : ι → ℝ) (C : ι → ι → ℝ)
    (hOut : ∀ i ∈ S, (S.filter (adj i)).card ≤ Δ)
    (hIn : ∀ i ∈ S, (S.filter (fun j => adj j i)).card ≤ Δ)
    (hA : ∀ i ∈ S, 0 ≤ A i)
    (hC : ∀ i ∈ S, ∀ j ∈ S.filter (adj i), C i j ≤ (A i + A j) / 2) :
    (∑ i ∈ S, ∑ j ∈ S.filter (adj i), C i j) ≤ (Δ : ℝ) * ∑ i ∈ S, A i := by
  have hOutgoing (rel : ι → ι → Prop) [DecidableRel rel]
      (hDeg : ∀ i ∈ S, (S.filter (rel i)).card ≤ Δ) :
      (∑ i ∈ S, ∑ _j ∈ S.filter (rel i), A i) ≤ (Δ : ℝ) * ∑ i ∈ S, A i := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hDeg i hi)) (hA i hi))
  have hIncoming :
      (∑ i ∈ S, ∑ j ∈ S.filter (adj i), A j) ≤ (Δ : ℝ) * ∑ i ∈ S, A i := by
    calc
      _ = ∑ j ∈ S, ∑ _i ∈ S.filter (fun i => adj i j), A j := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ _ := hOutgoing (fun j i => adj i j) hIn
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S.filter (adj i), (A i + A j) / 2 :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hC i hi))
    _ = ((∑ i ∈ S, ∑ _j ∈ S.filter (adj i), A i) +
        (∑ i ∈ S, ∑ j ∈ S.filter (adj i), A j)) / 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ((Δ : ℝ) * (∑ i ∈ S, A i) + (Δ : ℝ) * (∑ i ∈ S, A i)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add (hOutgoing adj hOut) hIncoming) (by norm_num)
    _ = _ := by ring

private theorem integral_norm_mul_conj_le_half_energy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℂ) (hf : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    (∫ x, ‖f x * conj (g x)‖ ∂μ) ≤ ((∫ x, ‖f x‖ ^ 2 ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ)) / 2 := by
  calc
    _ ≤ ∫ x, (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2 ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg (f x * conj (g x))))
        ((hf.add hg).div_const 2)
      exact ae_of_all _ (fun x => by
        change ‖f x * conj (g x)‖ ≤ (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2
        rw [norm_mul, Complex.norm_conj]
        nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖)])
    _ = _ := by rw [integral_div, integral_add hf hg]

/-- On any measure, all cross terms selected by a graph of incoming and
outgoing degree at most `Δ` cost at most `Δ` times the sum of the block energies.
Use a restricted measure for a chosen time set. -/
theorem sum_norm_integral_mul_conj_le_of_degree {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ι) (adj : ι → ι → Prop) [DecidableRel adj] (Δ : ℕ)
    (F : ι → α → ℂ) (hOut : ∀ i ∈ S, (S.filter (adj i)).card ≤ Δ)
    (hIn : ∀ i ∈ S, (S.filter (fun j => adj j i)).card ≤ Δ)
    (hF : ∀ i ∈ S, Integrable (fun x => ‖F i x‖ ^ 2) μ) :
    (∑ i ∈ S, ∑ j ∈ S.filter (adj i), ‖∫ x, F i x * conj (F j x) ∂μ‖) ≤
      (Δ : ℝ) * ∑ i ∈ S, ∫ x, ‖F i x‖ ^ 2 ∂μ := by
  apply sum_correlations_le_of_degree S adj Δ _ _ hOut hIn
  · intro i _
    exact integral_nonneg (fun x => sq_nonneg ‖F i x‖)
  · intro i hi j hj
    exact (norm_integral_le_integral_norm _).trans
      (integral_norm_mul_conj_le_half_energy _ _ (hF i hi) (hF j (Finset.mem_filter.mp hj).1))

/-- The bound also applies to the absolute real parts of the cross integrals. -/
theorem sum_abs_re_integral_mul_conj_le_of_degree {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ι) (adj : ι → ι → Prop) [DecidableRel adj] (Δ : ℕ)
    (F : ι → α → ℂ) (hOut : ∀ i ∈ S, (S.filter (adj i)).card ≤ Δ)
    (hIn : ∀ i ∈ S, (S.filter (fun j => adj j i)).card ≤ Δ)
    (hF : ∀ i ∈ S, Integrable (fun x => ‖F i x‖ ^ 2) μ) :
    (∑ i ∈ S, ∑ j ∈ S.filter (adj i), |(∫ x, F i x * conj (F j x) ∂μ).re|) ≤
      (Δ : ℝ) * ∑ i ∈ S, ∫ x, ‖F i x‖ ^ 2 ∂μ := by
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_)))
    (sum_norm_integral_mul_conj_le_of_degree μ S adj Δ F hOut hIn hF)
  exact Complex.abs_re_le_norm _

/-- Each index has at most `2 * R` other natural indices within distance `R`. -/
theorem card_nat_neighbors_abs_sub_le (S : Finset ℕ) (i R : ℕ) :
    (S.filter (fun j => i ≠ j ∧ |(i : ℤ) - (j : ℤ)| ≤ (R : ℤ))).card ≤ 2 * R := by
  refine (Finset.card_le_card (t := (Finset.Icc (i - R) (i + R)).erase i) ?_).trans ?_
  · intro j hj
    obtain ⟨_, hne, hnear⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl, hu⟩ := abs_le.mp hnear
    exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · have hi : i ∈ Finset.Icc (i - R) (i + R) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem hi, Nat.card_Icc]
    omega

/-- Removing all distinct pairs of indices separated by at most `R` costs
at most `2 * R` times the sum of the block energies. -/
theorem sum_abs_re_integral_mul_conj_le_of_nat_gap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ℕ) (R : ℕ) (F : ℕ → α → ℂ)
    (hF : ∀ i ∈ S, Integrable (fun x => ‖F i x‖ ^ 2) μ) :
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j ∧ |(i : ℤ) - (j : ℤ)| ≤ (R : ℤ)),
      |(∫ x, F i x * conj (F j x) ∂μ).re|) ≤ (2 * R : ℝ) * ∑ i ∈ S, ∫ x, ‖F i x‖ ^ 2 ∂μ := by
  let adj (i j : ℕ) := i ≠ j ∧ |(i : ℤ) - (j : ℤ)| ≤ (R : ℤ)
  have hOut : ∀ i ∈ S, (S.filter (adj i)).card ≤ 2 * R :=
    fun i _ => card_nat_neighbors_abs_sub_le S i R
  have hIn : ∀ i ∈ S, (S.filter (fun j => adj j i)).card ≤ 2 * R := by
    intro i _
    have hSymm : S.filter (fun j => adj j i) = S.filter (adj i) := by
      ext j
      simp only [Finset.mem_filter, adj, abs_sub_comm (j : ℤ) (i : ℤ), ne_comm]
    rw [hSymm]
    exact card_nat_neighbors_abs_sub_le S i R
  simpa only [Nat.cast_mul, Nat.cast_ofNat, adj] using
    sum_abs_re_integral_mul_conj_le_of_degree μ S adj (2 * R) F hOut hIn hF

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_norm_integral_mul_conj_le_of_degree
#print axioms Goldbach.PrivateResearch.sum_abs_re_integral_mul_conj_le_of_nat_gap
