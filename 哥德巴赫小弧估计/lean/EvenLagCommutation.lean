import DyadicPairCommutatorBudget
import LocalEvenDeletedPeakMass

open Finset

namespace Goldbach.PrivateResearch

noncomputable def evenLagKernelSupport (n : ℕ) : Finset ℤ :=
  let R := (localLagPower n : ℤ) * ((localLagWidth n : ℤ) - 1)
  Icc (-R) R

noncomputable def evenLagKernel (n : ℕ) : ℤ → ℝ :=
  centeredFejerPowerCoeff (localLagWidth n) (localLagPower n)

noncomputable def evenLagIndices (n : ℕ) : Finset ℤ :=
  (mediumEvenPrimeShifts n).image (fun h => h / 2)

noncomputable def evenLagTestIndices (n : ℕ) : Finset ℤ :=
  evenLagIndices n ∪ (evenLagKernelSupport n).biUnion
    (fun v => (evenLagIndices n).image (fun a => a + v))

noncomputable def bareLocalPairDifference (n k : ℕ) (h : ℤ) : ℂ :=
  rectangularDyadicPrimePairDeviation n h k -
    ∑ v ∈ evenLagKernelSupport n, (evenLagKernel n v : ℂ) *
      rectangularDyadicPrimePairDeviation n (h - 2 * v) k

theorem evenLagWidth_pos (n : ℕ) : 0 < localLagWidth n := by
  have hH : 1 ≤ halfIntegerHeight n :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg n))
  exact Nat.ceil_pos.mpr (by positivity)

theorem evenLagKernel_mass (n : ℕ) :
    ∑ v ∈ evenLagKernelSupport n, evenLagKernel n v = 1 :=
  centeredFejerPowerCoeff_sum (evenLagWidth_pos n) _

private theorem even_recover {n : ℕ} {h : ℤ} (hh : h ∈ mediumEvenPrimeShifts n) :
    2 * (h / 2) = h := by
  obtain ⟨a, ha⟩ := (mem_filter.mp (mem_filter.mp hh).1).2
  omega

theorem mem_evenLagIndices (n : ℕ) (u : ℤ) :
    u ∈ evenLagIndices n ↔ 2*u ∈ mediumEvenPrimeShifts n := by
  constructor
  · rintro hu
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hu
    rwa [even_recover hh]
  · intro hh
    exact mem_image.mpr ⟨2*u, hh, by omega⟩

theorem evenLagTestIndices_near {n : ℕ} {u : ℤ} (hu : u ∈ evenLagTestIndices n) :
    ∃ a : ℤ, 2*a ∈ mediumEvenPrimeShifts n ∧
      |u-a| ≤ (localLagPower n : ℤ) * ((localLagWidth n : ℤ)-1) := by
  have hR : 0 ≤ (localLagPower n : ℤ) * ((localLagWidth n : ℤ)-1) := mul_nonneg (Int.natCast_nonneg _)
    (by have h := evenLagWidth_pos n; omega)
  rcases mem_union.mp hu with h | h
  · exact ⟨u,(mem_evenLagIndices _ _).mp h, by simpa using hR⟩
  · obtain ⟨v,hv,h⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨a,(mem_evenLagIndices _ _).mp ha, by
      rw [add_sub_cancel_left]
      exact abs_le.mpr (mem_Icc.mp hv)⟩

private theorem weight_zero_off_band {n : ℕ} (hr : 0 < packetBandRadius n / 2)
    {u : ℤ} (hu : u ∉ evenLagIndices n) : dyadicPairLagWeight n u = 0 := by
  have hout := fun h => hu ((mem_evenLagIndices n u).mpr h)
  by_cases hc : |2*u| ≤ ((packetBandRadius n / 2 : ℕ) : ℤ)
  · simp [dyadicPairLagWeight, plateauLagWeight_eq_one hr hc]
  · have hl : 64 * ((packetFejerMesh n : ℤ) - 1) < |2*u| := by
      by_contra! hi
      exact hout (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hi),
        ⟨u, by ring⟩⟩,lt_of_not_ge hc⟩)
    rw [dyadicPairLagWeight, centeredFejerPowerCoeff_zero_outside _ _ _ (by exact hl),
      zero_mul]

private theorem sum_evenLagIndices (n : ℕ) (f : ℤ → ℂ) :
    ∑ u ∈ evenLagIndices n, f (2*u) = ∑ h ∈ mediumEvenPrimeShifts n, f h := by
  unfold evenLagIndices
  rw [sum_image]
  · exact sum_congr rfl fun h hh => congrArg f (even_recover hh)
  · intro a ha b hb he
    change a / 2 = b / 2 at he
    rw [← even_recover ha, ← even_recover hb, he]

/-- Reindex the translated term on the union of the original and translated
supports. The defect has the sign corresponding to convolution minus
multiplication followed by convolution. -/
private theorem finite_lag_commute (S U I : Finset ℤ) (A κ : ℤ → ℝ)
    (E phase : ℤ → ℂ) (hA : ∀ u ∉ S, A u = 0) (hS : S ⊆ I)
    (hShift : ∀ v ∈ U, S.image (fun u => u+v) ⊆ I)
    (hMass : ∑ v ∈ U, κ v = 1) :
    (∑ u ∈ S, (A u : ℂ) * E u *
      ∑ v ∈ U, (κ v : ℂ) * (phase u - phase (u+v))) =
    (∑ u ∈ S, (A u : ℂ) * (E u - ∑ v ∈ U, (κ v : ℂ) * E (u-v)) * phase u) -
      ∑ u ∈ I, localWeightCommutator A E U κ u * phase u := by
  have hM : ∑ v ∈ U, (κ v : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hMass, Complex.ofReal_one]
  have ht (v : ℤ) (hv : v ∈ U) :
      ∑ u ∈ S, (κ v : ℂ) * (A u : ℂ) * E u * phase (u+v) =
        ∑ u ∈ I, (κ v : ℂ) * (A (u-v) : ℂ) * E (u-v) * phase u := by
    let f (u : ℤ) := (κ v : ℂ) * (A (u-v) : ℂ) * E (u-v) * phase u
    calc
      _ = ∑ u ∈ S.image (fun a => a+v), f u := by
        rw [sum_image (fun a _ b _ he => add_right_cancel he)]
        simp [f]
      _ = _ := by
        apply sum_subset (hShift v hv)
        intro u _ hu
        have h : u-v ∉ S := fun hi => hu (mem_image.mpr ⟨u-v,hi,sub_add_cancel ..⟩)
        simp [f, hA _ h]
  have hfirst (u : ℤ) :
      (∑ v ∈ U, (κ v : ℂ) * (phase u - phase (u+v))) =
        phase u - ∑ v ∈ U, (κ v : ℂ) * phase (u+v) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hM, one_mul]
  have hext :
      ∑ u ∈ S, (A u : ℂ) * (E u - ∑ v ∈ U, (κ v : ℂ) * E (u-v)) * phase u =
      ∑ u ∈ I, (A u : ℂ) * (E u - ∑ v ∈ U, (κ v : ℂ) * E (u-v)) * phase u := by
    apply sum_subset hS
    intro u _ hu
    simp [hA u hu]
  have hbase : ∑ u ∈ S, (A u : ℂ) * E u * phase u =
      ∑ u ∈ I, (A u : ℂ) * E u * phase u := by
    apply sum_subset hS
    intro u _ hu
    simp [hA u hu]
  have hreindex :
      ∑ u ∈ S, (A u : ℂ) * E u * ∑ v ∈ U, (κ v : ℂ) * phase (u+v) =
        ∑ u ∈ I, ∑ v ∈ U, (κ v : ℂ) * (A (u-v) : ℂ) * E (u-v) * phase u := by
    simp_rw [mul_sum]
    rw [sum_comm (s := S), sum_comm (s := I)]
    apply sum_congr rfl
    intro v hv
    rw [← ht v hv]
    exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [hfirst]
  conv_lhs => simp only [mul_sub, sum_sub_distrib]
  rw [hreindex, hbase, hext, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  simp only [localWeightCommutator, Complex.ofReal_sub, sub_mul, mul_sub,
    sum_sub_distrib, sum_mul, mul_sum]
  have hd : (∑ v ∈ U, (κ v : ℂ) * (A u : ℂ) * E (u-v) * phase u) =
      ∑ v ∈ U, (A u : ℂ) * ((κ v : ℂ) * E (u-v)) * phase u :=
    sum_congr rfl (fun _ _ => by ring)
  rw [hd]
  ring

private theorem lagMoment_grid (n : ℕ) (J : Finset ℕ) (Z : ℤ → ℂ) :
    taperedGridLagTest n J (mediumEvenPrimeShifts n) Z =
      ∑ j ∈ J, (∑ u ∈ evenLagIndices n, (dyadicPairLagWeight n u : ℂ) * Z (2*u) *
        integerFourierPhase (2*u) ((j : ℝ)/packetFejerMesh n)).re := by
  let f (h : ℤ) (j : ℕ) : ℂ := ((1 - plateauLagWeight (packetBandRadius n/2) h : ℝ) : ℂ) *
    (centeredFejerPowerCoeff (packetFejerMesh n) 64 h : ℂ) * Z h *
    integerFourierPhase h ((j : ℝ)/packetFejerMesh n)
  have hrow (j : ℕ) : (∑ u ∈ evenLagIndices n, (dyadicPairLagWeight n u : ℂ) * Z (2*u) *
      integerFourierPhase (2*u) ((j : ℝ)/packetFejerMesh n)) =
      ∑ h ∈ mediumEvenPrimeShifts n, f h j := by
    rw [← sum_evenLagIndices n (fun h => f h j)]
    apply sum_congr rfl
    intro _ _
    simp only [f, dyadicPairLagWeight, Complex.ofReal_mul]
    ring
  simp only [hrow, taperedGridLagTest, intervalWeightFourierMoment_shiftedFejerPower_eq_coeff,
    Complex.re_sum]
  rw [Finset.sum_comm (s := J)]
  apply sum_congr rfl
  intro h _
  rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  dsimp only [f]
  ring

noncomputable def gridEvenLagCommutator (n k : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, (∑ u ∈ evenLagTestIndices n,
    localWeightCommutator (dyadicPairLagWeight n)
      (fun a => rectangularDyadicPrimePairDeviation n (2*a) k)
      (evenLagKernelSupport n) (evenLagKernel n) u *
        integerFourierPhase (2*u) ((j : ℝ)/packetFejerMesh n)).re

/-- The local multiplier on the original row equals the grid moment of the
bare arithmetic difference minus the explicitly tested weight commutator. -/
theorem localEvenLagError_eq_bare_sub_commutator {n : ℕ} (hr : 0 < packetBandRadius n/2)
    (J : Finset ℕ) :
    localEvenLagError n J =
      taperedGridLagTest n J (mediumEvenPrimeShifts n)
        (bareLocalPairDifference n (logCutoffDyadicDepth n)) -
      gridEvenLagCommutator n (logCutoffDyadicDepth n) J := by
  rw [lagMoment_grid, localEvenLagError, gridEvenLagCommutator, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  let S := evenLagIndices n
  let U := evenLagKernelSupport n
  let I := evenLagTestIndices n
  let A := dyadicPairLagWeight n
  let E (u : ℤ) := rectangularDyadicPrimePairDeviation n (2*u) (logCutoffDyadicDepth n)
  let φ (u : ℤ) := integerFourierPhase (2*u) ((j : ℝ)/packetFejerMesh n)
  have hp (u : ℤ) : ((1-localEvenLagMultiplier n j : ℝ) : ℂ) * φ u =
      ∑ v ∈ U, (evenLagKernel n v : ℂ) * (φ u - φ (u+v)) := by
    have hx := localEvenLag_phase_difference n (2*u) ⟨u,by ring⟩ ((j:ℝ)/packetFejerMesh n)
    simpa only [localEvenLagMultiplier, φ, mul_add, U, evenLagKernelSupport, evenLagKernel] using hx
  have hrow : dyadicLagRow n (logCutoffDyadicDepth n) j = ∑ u ∈ S, (A u : ℂ)*E u*φ u := by
    let f (h : ℤ) : ℂ := ((1-plateauLagWeight (packetBandRadius n/2) h : ℝ):ℂ) *
      (centeredFejerPowerCoeff (packetFejerMesh n) 64 h : ℂ) *
      rectangularDyadicPrimePairDeviation n h (logCutoffDyadicDepth n) *
      integerFourierPhase h ((j : ℝ)/packetFejerMesh n)
    change ∑ h ∈ mediumEvenPrimeShifts n, f h = _
    rw [← sum_evenLagIndices n f]
    apply sum_congr rfl
    intro _ _
    simp only [A,E,φ,f,dyadicPairLagWeight,Complex.ofReal_mul]
    ring
  have h := finite_lag_commute S U I A (evenLagKernel n) E φ
    (fun _ hu => weight_zero_off_band hr hu) Finset.subset_union_left
    (fun v hv => (subset_biUnion_of_mem (fun w => S.image (fun u => u+w)) hv).trans
      Finset.subset_union_right) (evenLagKernel_mass n)
  have hd (u : ℤ) : bareLocalPairDifference n (logCutoffDyadicDepth n) (2*u) =
      E u - ∑ v ∈ U, (evenLagKernel n v : ℂ)*E (u-v) := by
    simp only [bareLocalPairDifference, E, mul_sub, U]
  simp_rw [hd]
  rw [hrow, ← Complex.re_ofReal_mul, ← Complex.sub_re]
  apply congrArg Complex.re
  rw [← h, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← hp]
  ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.localEvenLagError_eq_bare_sub_commutator
