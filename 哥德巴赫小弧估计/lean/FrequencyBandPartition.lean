import SharpPolynomialParseval
import SparsePrimeResidual
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Goldbach.PrivateResearch

/-- Frequencies in block `b`, including the final shortened block. -/
def frequencyBandIndices (n R b : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun k => k / R = b)

/-- Offsets of the frequencies in block `b` after removing `b * R`. -/
def frequencyBandOffsets (n R b : ℕ) : Finset ℕ :=
  (Finset.range R).filter (fun s => b * R + s ≤ n)

theorem frequencyBandIndices_eq_image (n R b : ℕ) (hR : 0 < R) :
    frequencyBandIndices n R b = (frequencyBandOffsets n R b).image (fun s => b * R + s) := by
  ext k
  constructor
  · intro hk
    obtain ⟨hkn, hquot⟩ := Finset.mem_filter.mp hk
    have hEq : b * R + k % R = k := by
      rw [← hquot, Nat.div_add_mod']
    refine Finset.mem_image.mpr ⟨k % R, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt k hR), ?_⟩, hEq⟩
    rw [hEq]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hkn)
  · intro hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hsR, hsn⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsn), ?_⟩
    rw [Nat.mul_comm b R, Nat.mul_add_div hR, Nat.div_eq_of_lt (Finset.mem_range.mp hsR), Nat.add_zero]

theorem sum_frequencyBandIndices_eq_offsets {A : Type*} [AddCommMonoid A]
    (n R b : ℕ) (hR : 0 < R) (F : ℕ → A) :
    (∑ k ∈ frequencyBandIndices n R b, F k) =
      ∑ s ∈ frequencyBandOffsets n R b, F (b * R + s) := by
  rw [frequencyBandIndices_eq_image n R b hR, Finset.sum_image]
  intro s _ u _ h
  exact Nat.add_left_cancel h

theorem sum_frequencyBandIndices_eq {A : Type*} [AddCommMonoid A]
    (n R : ℕ) (F : ℕ → A) :
    (∑ b ∈ Finset.range (n / R + 1), ∑ k ∈ frequencyBandIndices n R b, F k) =
      ∑ k ∈ Finset.range (n + 1), F k := by
  have hMaps : ∀ k ∈ Finset.range (n + 1), k / R ∈ Finset.range (n / R + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  exact Finset.sum_fiberwise_of_maps_to hMaps F

theorem sum_frequencyBandOffsets_eq {A : Type*} [AddCommMonoid A]
    (n R : ℕ) (hR : 0 < R) (F : ℕ → A) :
    (∑ b ∈ Finset.range (n / R + 1), ∑ s ∈ frequencyBandOffsets n R b, F (b * R + s)) =
      ∑ k ∈ Finset.range (n + 1), F k := by
  simp_rw [← sum_frequencyBandIndices_eq_offsets n R _ hR F]
  exact sum_frequencyBandIndices_eq n R F

/-- The same block with all frequencies shifted down to the interval `[0, R)`. -/
noncomputable def frequencyBandBasePolynomial (n R b : ℕ) (F : ℕ → ℂ) (t : ℝ) : ℂ :=
  residualPolynomial (frequencyBandOffsets n R b) (fun s => F (b * R + s)) t

theorem frequencyBandBasePolynomial_eq_range (n R b : ℕ) (F : ℕ → ℂ) (t : ℝ) :
    frequencyBandBasePolynomial n R b F t = residualPolynomial (Finset.range R)
      (fun s => if b * R + s ≤ n then F (b * R + s) else 0) t := by
  rw [frequencyBandBasePolynomial, frequencyBandOffsets, residualPolynomial_eq_sum,
    residualPolynomial_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

private theorem frequency_phase_add (k s : ℕ) (t : ℝ) :
    Complex.exp (((2 * Real.pi * ((((k + s : ℕ) : ℝ)) * t) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * ((s : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

/-- Moving a frequency block to zero changes its polynomial by a phase of
unit modulus. -/
theorem frequencyBandPolynomial_eq_phase_mul_base (n R b : ℕ) (hR : 0 < R)
    (F : ℕ → ℂ) (t : ℝ) :
    residualPolynomial (frequencyBandIndices n R b) F t =
      Complex.exp (((2 * Real.pi * (((b * R : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
        frequencyBandBasePolynomial n R b F t := by
  unfold frequencyBandBasePolynomial
  rw [residualPolynomial_eq_sum, residualPolynomial_eq_sum, sum_frequencyBandIndices_eq_offsets n R b hR,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [frequency_phase_add]
  ring

theorem norm_frequencyBandPolynomial_eq_norm_base (n R b : ℕ) (hR : 0 < R)
    (F : ℕ → ℂ) (t : ℝ) :
    ‖residualPolynomial (frequencyBandIndices n R b) F t‖ =
      ‖frequencyBandBasePolynomial n R b F t‖ := by
  rw [frequencyBandPolynomial_eq_phase_mul_base n R b hR, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem residualPolynomial_eq_sum_frequencyBands (n R : ℕ) (hR : 0 < R)
    (F : ℕ → ℂ) (t : ℝ) :
    residualPolynomial (Finset.range (n + 1)) F t =
      ∑ b ∈ Finset.range (n / R + 1),
        Complex.exp (((2 * Real.pi * (((b * R : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
          frequencyBandBasePolynomial n R b F t := by
  calc
    _ = ∑ b ∈ Finset.range (n / R + 1), residualPolynomial (frequencyBandIndices n R b) F t := by
      simp only [residualPolynomial_eq_sum]
      exact (sum_frequencyBandIndices_eq n R _).symm
    _ = _ := Finset.sum_congr rfl (fun b _ => frequencyBandPolynomial_eq_phase_mul_base n R b hR F t)

theorem frequencyBandBase_parseval (n R b : ℕ) (F : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖frequencyBandBasePolynomial n R b F t‖ ^ 2) =
      ∑ s ∈ frequencyBandOffsets n R b, ‖F (b * R + s)‖ ^ 2 := by
  simpa only [frequencyBandBasePolynomial, residualPolynomial_eq_sum] using
    finite_polynomial_parseval (frequencyBandOffsets n R b) (fun s => F (b * R + s))

/-- The total of the disjoint block energies is exactly full coefficient mass. -/
theorem sum_frequencyBandBase_parseval (n R : ℕ) (hR : 0 < R) (F : ℕ → ℂ) :
    (∑ b ∈ Finset.range (n / R + 1), ∫ t in (0 : ℝ)..1,
      ‖frequencyBandBasePolynomial n R b F t‖ ^ 2) = ∑ k ∈ Finset.range (n + 1), ‖F k‖ ^ 2 := by
  simp_rw [frequencyBandBase_parseval]
  exact sum_frequencyBandOffsets_eq n R hR (fun k => ‖F k‖ ^ 2)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.residualPolynomial_eq_sum_frequencyBands
#print axioms Goldbach.PrivateResearch.sum_frequencyBandBase_parseval
