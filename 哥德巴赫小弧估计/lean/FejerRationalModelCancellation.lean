import FejerCompositeGram
import Mathlib.Tactic.Ring

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem neg_mem_fourier_interval {B h : ℤ} (hh : h ∈ Finset.Icc (-B) B) :
    -h ∈ Finset.Icc (-B) B := by
  simp only [Finset.mem_Icc] at hh ⊢
  omega

/-- Fourier inversion on one period with the positive testing phase. -/
theorem intervalWeightFourierMoment_inversion {w : ℝ → ℝ} {B : ℤ}
    (hBand : HasIntegerFourierBand (fun t => (w t : ℂ)) B) (x : ℝ) :
    (∑ h ∈ Finset.Icc (-B) B, intervalWeightFourierMoment w h * integerFourierPhase (-h) x) =
      (w x : ℂ) := by
  obtain ⟨c,hc⟩ := hBand
  have hCoeff (h : ℤ) (hh : h ∈ Finset.Icc (-B) B) :
      intervalWeightFourierMoment w h = c (-h) := by
    unfold intervalWeightFourierMoment
    simp_rw [hc, integral_finite_fourier_sum_mul_phase]
    rw [ite_eq_left (neg_mem_fourier_interval hh)]
  calc
    _ = ∑ h ∈ Finset.Icc (-B) B, c (-h) * integerFourierPhase (-h) x :=
      Finset.sum_congr rfl (fun h hh => by rw [hCoeff h hh])
    _ = ∑ h ∈ Finset.Icc (-B) B, c h * integerFourierPhase h x := by
      apply Finset.sum_nbij' (fun h : ℤ => -h) (fun h : ℤ => -h)
      · exact fun _ hh => neg_mem_fourier_interval hh
      · exact fun _ hh => neg_mem_fourier_interval hh
      · exact fun h _ => neg_neg h
      · exact fun h _ => neg_neg h
      · exact fun _ _ => rfl
    _ = _ := (hc x).symm

/-- A finite linear combination of rational-center phases. The formula
also makes sense for arbitrary real centers. -/
noncomputable def finiteRationalPhaseModel {ι : Type*}
    (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) (h : ℤ) : ℂ :=
  ∑ i ∈ I, α i * integerFourierPhase (-h) (x i)

/-- Pairing the moments with a finite phase model evaluates the original
weight at the centers of that model. -/
theorem intervalWeightFourierMoment_pair_model_eq {w : ℝ → ℝ} {B : ℤ}
    (hBand : HasIntegerFourierBand (fun t => (w t : ℂ)) B)
    {ι : Type*} (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) :
    (∑ h ∈ Finset.Icc (-B) B, intervalWeightFourierMoment w h * finiteRationalPhaseModel I x α h) =
      ∑ i ∈ I, α i * (w (x i) : ℂ) := by
  simp only [finiteRationalPhaseModel, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← intervalWeightFourierMoment_inversion hBand (x i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem norm_intervalWeightFourierMoment_pair_model_le {w : ℝ → ℝ} {B : ℤ}
    (hBand : HasIntegerFourierBand (fun t => (w t : ℂ)) B)
    {ι : Type*} (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) {η : ℝ}
    (h0 : ∀ i ∈ I, 0 ≤ w (x i)) (hSmall : ∀ i ∈ I, w (x i) ≤ η) :
    ‖∑ h ∈ Finset.Icc (-B) B, intervalWeightFourierMoment w h * finiteRationalPhaseModel I x α h‖ ≤
      η * ∑ i ∈ I, ‖α i‖ := by
  rw [intervalWeightFourierMoment_pair_model_eq hBand, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  calc
    ‖α i * (w (x i) : ℂ)‖ = w (x i) * ‖α i‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i hi), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hSmall i hi) (norm_nonneg _)

theorem fejerPow64_weight_fourier_inversion (M : ℕ) (J : Finset ℕ) (x : ℝ) :
    (∑ h ∈ Finset.Icc (-(64*((M : ℤ)-1))) (64*((M : ℤ)-1)),
      intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * integerFourierPhase (-h) x) =
        (shiftedFejerPowerSum M J 64 x : ℂ) :=
  intervalWeightFourierMoment_inversion (shiftedFejerPowerSum_hasFourierBand M J 64) x

theorem fejerPow64_pair_model_eq (M : ℕ) (J : Finset ℕ) {ι : Type*}
    (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) :
    (∑ h ∈ Finset.Icc (-(64*((M : ℤ)-1))) (64*((M : ℤ)-1)),
      intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h) =
        ∑ i ∈ I, α i * (shiftedFejerPowerSum M J 64 (x i) : ℂ) :=
  intervalWeightFourierMoment_pair_model_eq (shiftedFejerPowerSum_hasFourierBand M J 64) I x α

theorem norm_fejerPow64_pair_model_le (M : ℕ) (J : Finset ℕ) {ι : Type*}
    (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) {η : ℝ}
    (hSmall : ∀ i ∈ I, shiftedFejerPowerSum M J 64 (x i) ≤ η) :
    ‖∑ h ∈ Finset.Icc (-(64*((M : ℤ)-1))) (64*((M : ℤ)-1)),
      intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h‖ ≤
        η * ∑ i ∈ I, ‖α i‖ := by
  apply norm_intervalWeightFourierMoment_pair_model_le
    (shiftedFejerPowerSum_hasFourierBand M J 64) I x α _ hSmall
  intro i _
  exact Finset.sum_nonneg (fun j _ => pow_nonneg (normalizedFejer_nonneg M _) 64)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.fejerPow64_weight_fourier_inversion
#print axioms Goldbach.PrivateResearch.fejerPow64_pair_model_eq
#print axioms Goldbach.PrivateResearch.norm_fejerPow64_pair_model_le
