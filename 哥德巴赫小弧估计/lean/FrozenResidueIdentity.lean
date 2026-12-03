import SelectedPrimeTransfer
import SparsePrimeResidual
import RamanujanCoprimeEvaluation

open Finset
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

theorem shifted_packet_residue_count_le_of_odd_factor {n b r : ℕ} [NeZero (b*r)]
    (hb : 0 < b) (hr : 2^48 ≤ r) (hrn : r ≤ n) (hc : r.Coprime 2)
    (A : Finset (ZMod (b*r))) (β : ℝ)
    (hHigh : ∀ a ∈ A, (length n:ℝ)/2-2 < packet (length n) ((a.val:ℝ)/(↑(b*r:ℕ):ℝ)+β)) :
    (A.card:ℝ) ≤ 24 * Real.exp 1 * (↑(b*r:ℕ):ℝ) * (r:ℝ)^(-(1/12000):ℝ) := by
  let e : ZMod (b*r) ↪ ℕ := ⟨ZMod.val,ZMod.val_injective _⟩
  let w (t : ℝ) : ℝ := if (length n:ℝ)/2-2 < packet (length n) t then 1 else 0
  have hw₀ (t : ℝ) : 0 ≤ w t := by dsimp only [w]; split <;> norm_num
  have hw₁ (t : ℝ) : w t ≤ 1 := by dsimp only [w]; split <;> norm_num
  have hlow (t : ℝ) (ht : packet (length n) t ≤ (length n:ℝ)/2-2) : w t ≤ 0 := by
    simp only [w,not_lt_of_ge ht,ite_false,le_refl]
  have hA : A.map e ⊆ range (b*r) := by
    intro k hk
    obtain ⟨a,_,rfl⟩ := mem_map.mp hk
    exact mem_range.mpr (ZMod.val_lt a)
  calc
    _ = ∑ a ∈ A.map e, w ((a:ℝ)/(↑(b*r:ℕ):ℝ)+β) := by
      rw [sum_map]
      calc
        _ = ∑ _a ∈ A, (1:ℝ) := by simp
        _ = _ := by
          apply sum_congr rfl
          intro a ha
          change 1 = w ((a.val:ℝ)/(↑(b*r:ℕ):ℝ)+β)
          simp only [w,hHigh a ha,ite_true]
    _ ≤ ∑ a ∈ range (b*r), w ((a:ℝ)/(↑(b*r:ℕ):ℝ)+β) :=
      sum_le_sum_of_subset_of_nonneg hA (fun a _ _ => hw₀ _)
    _ ≤ _ := shifted_packet_grid_count_le_of_odd_factor hb hr hrn hc w hw₁ hlow β

private theorem unit_uniform_additive_model_eq_moebius {q : ℕ} [NeZero q]
    (a : ℕ) (ha : a.Coprime q) :
    unitUniformAdditiveModel (a : ZMod q) = (μ q : ℂ)/(q.totient:ℂ) := by
  classical
  unfold unitUniformAdditiveModel
  congr 1
  rw [← coprime_ramanujan_eval q a (NeZero.pos q) ha]
  symm
  let A := (range q).filter (fun b => b.Coprime q)
  let u (b : ℕ) (hb : b ∈ A) : (ZMod q)ˣ :=
    ((ZMod.isUnit_iff_coprime b q).mpr (mem_filter.mp hb).2).unit
  have hu (b : ℕ) (hb : b ∈ A) : (u b hb : ZMod q) = b := by
    dsimp [u]
  apply sum_bij u
  · intro b hb
    exact mem_univ _
  · intro b hb c hc h
    have heq := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q).val) h
    simpa only [hu, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hc).1)] using heq
  · intro v hv
    let b := (v : ZMod q).val
    have hb : (b : ZMod q) = v := ZMod.natCast_zmod_val _
    have hunit : IsUnit (b : ZMod q) := hb.symm ▸ v.isUnit
    have hbA : b ∈ A := mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      (ZMod.isUnit_iff_coprime b q).mp hunit⟩
    exact ⟨b, hbA, Units.ext ((hu b hbA).trans hb)⟩
  · intro b hb
    rw [hu b hb]
    have h := ZMod.stdAddChar_coe (N:=q) (a*b:ℤ)
    push_cast at h
    rw [h]
    congr 1
    push_cast
    ring

/-- The modulated progression discrepancy on exactly the frozen index set. -/
noncomputable def frozenPrimeResidueCoeff {q : ℕ} [NeZero q]
    (n : ℕ) (β : ℝ) (r : ZMod q) : ℂ :=
  modulatedResidueError (frozenRamanujanIndices n)
    (fun k => (↑(if k.Prime then Real.log (k:ℝ) else 0) : ℂ)) β r

/-- Every numerator, including the nonunits, uses the Fourier transform of the
same unit-uniform progression main term. -/
theorem frozen_prime_residue_full_fourier {q : ℕ} [NeZero q]
    (n : ℕ) (a : ZMod q) (β : ℝ) :
    (∑ r : ZMod q, frozenPrimeResidueCoeff n β r * ZMod.stdAddChar (a*r)) =
      frozenShiftedPrimeSeries n q a.val β -
        unitUniformAdditiveModel a * ramanujanPhaseSum (frozenRamanujanIndices n) β := by
  unfold frozenPrimeResidueCoeff
  have h := modulatedResidueError_fourier (q:=q) (frozenRamanujanIndices n)
    (fun k => (↑(if k.Prime then Real.log (k:ℝ) else 0) : ℂ)) a.val β
  simpa only [frozenShiftedPrimeSeries, residualPolynomial, ramanujanPhaseSum, one_mul,
    ZMod.natCast_zmod_val] using h

/-- At every reduced numerator the actual frozen residual equals the finite Fourier
transform of the progression discrepancy, with the unit-uniform term subtracted exactly. -/
theorem frozen_shifted_prime_residual_fourier {q : ℕ} [NeZero q]
    (n a : ℕ) (ha : a.Coprime q) (β : ℝ) :
    (∑ r : ZMod q, frozenPrimeResidueCoeff n β r * ZMod.stdAddChar ((a:ZMod q)*r)) =
      frozenShiftedPrimeResidual n q a β := by
  unfold frozenPrimeResidueCoeff
  rw [modulatedResidueError_fourier, unit_uniform_additive_model_eq_moebius a ha]
  simp only [frozenShiftedPrimeResidual, frozenShiftedPrimeSeries, shiftedRamanujanModel,
    residualPolynomial, ramanujanPhaseSum, one_mul]

/-- The exact diagonal and off-diagonal split for any reduced numerator subset. -/
theorem frozen_selected_residual_energy_eq {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (hA : ∀ a ∈ A, IsUnit a) (n : ℕ) (β : ℝ) :
    (∑ a ∈ A, ‖frozenShiftedPrimeResidual n q a.val β‖^2) =
      (A.card:ℝ)*(∑ r : ZMod q, ‖frozenPrimeResidueCoeff n β r‖^2) +
      (∑ r : ZMod q, ∑ u ∈ (univ : Finset (ZMod q)).erase r,
        frozenPrimeResidueCoeff n β r * conj (frozenPrimeResidueCoeff n β u) *
          (∑ a ∈ A, ZMod.stdAddChar (a*(r-u)))).re := by
  calc
    _ = ∑ a ∈ A, ‖∑ r : ZMod q, frozenPrimeResidueCoeff n β r * ZMod.stdAddChar (a*r)‖^2 := by
      apply sum_congr rfl
      intro a ha
      have hu : IsUnit (a.val : ZMod q) := by simpa only [ZMod.natCast_zmod_val] using hA a ha
      have h := frozen_shifted_prime_residual_fourier n a.val ((ZMod.isUnit_iff_coprime _ _).mp hu) β
      rw [ZMod.natCast_zmod_val] at h
      rw [h]
    _ = _ := sparseNumeratorEnergy A (frozenPrimeResidueCoeff n β)

/-- The contribution of the diagonal is exactly the selected fraction of the full row
of unit-uniform model residuals. -/
theorem frozen_selected_residual_energy_eq_of_full {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (hA : ∀ a ∈ A, IsUnit a) (n : ℕ) (β : ℝ) :
    (∑ a ∈ A, ‖frozenShiftedPrimeResidual n q a.val β‖^2) =
      ((A.card:ℝ)/q)*(∑ a : ZMod q,
        ‖frozenShiftedPrimeSeries n q a.val β -
          unitUniformAdditiveModel a * ramanujanPhaseSum (frozenRamanujanIndices n) β‖^2) +
      (∑ r : ZMod q, ∑ u ∈ (univ : Finset (ZMod q)).erase r,
        frozenPrimeResidueCoeff n β r * conj (frozenPrimeResidueCoeff n β u) *
          (∑ a ∈ A, ZMod.stdAddChar (a*(r-u)))).re := by
  have hSelected (a : ZMod q) (ha : a ∈ A) :
      frozenShiftedPrimeResidual n q a.val β =
        ∑ r : ZMod q, frozenPrimeResidueCoeff n β r * ZMod.stdAddChar (a*r) := by
    have hu : IsUnit (a.val : ZMod q) := by simpa only [ZMod.natCast_zmod_val] using hA a ha
    have h := frozen_shifted_prime_residual_fourier n a.val ((ZMod.isUnit_iff_coprime _ _).mp hu) β
    simpa only [ZMod.natCast_zmod_val] using h.symm
  calc
    _ = ∑ a ∈ A, ‖∑ r : ZMod q, frozenPrimeResidueCoeff n β r * ZMod.stdAddChar (a*r)‖^2 :=
      sum_congr rfl (fun a ha => by rw [hSelected a ha])
    _ = _ := by
      rw [sparseNumeratorEnergy_of_full]
      simp_rw [frozen_prime_residue_full_fourier n]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozen_prime_residue_full_fourier
#print axioms Goldbach.PrivateResearch.shifted_packet_residue_count_le_of_odd_factor
#print axioms Goldbach.PrivateResearch.frozen_shifted_prime_residual_fourier
#print axioms Goldbach.PrivateResearch.frozen_selected_residual_energy_eq
#print axioms Goldbach.PrivateResearch.frozen_selected_residual_energy_eq_of_full
