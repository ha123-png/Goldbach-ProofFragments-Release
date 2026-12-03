import EvenLagCommutation
import LagWeightVariation
import InnerLagSignedBound

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The two deletions restrict the output lags. Each average still samples
the actual arithmetic sequence at every even translation of its output lag. -/
noncomputable def centeredInnerPrimePairError (n k : ℕ) (J : Finset ℕ) : ℝ :=
  taperedGridLagTest n J (innerNondivisibleDyadicPrimePairShifts n)
    (bareLocalPairDifference n k)

theorem eventually_bareLocalPairDifference_bound :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (h : ℤ), h ∈ mediumEvenPrimeShifts n →
      ‖bareLocalPairDifference n k h‖ ≤ 6 * (n : ℝ) * (1 + Real.log n)^2 := by
  filter_upwards [eventually_localEvenLag_extended_shift_range,
    eventually_dyadicPairDeviation_le_on_extended_shifts,
    eventually_dyadic_prime_pair_deviation_bound] with n hRange hE hBand k h hh
  obtain ⟨a,ha⟩ := (mem_filter.mp (mem_filter.mp hh).1).2
  have he : h = 2*a := by omega
  let K := 3 * (n:ℝ) * (1+Real.log n)^2
  have hv (v : ℤ) (hmem : v ∈ evenLagKernelSupport n) :
      ‖rectangularDyadicPrimePairDeviation n (h-2*v) k‖ ≤ K := by
    obtain ⟨hne,hwidth⟩ := hRange a a v (he ▸ hh)
      (by simpa only [sub_self,abs_zero] using localEvenLagRadius_nonneg n)
      (abs_le.mpr (mem_Icc.mp hmem))
    rw [he, ← mul_sub]
    exact hE k _ hne hwidth
  have havg : ‖∑ v ∈ evenLagKernelSupport n, (evenLagKernel n v : ℂ) *
      rectangularDyadicPrimePairDeviation n (h-2*v) k‖ ≤ K := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ v ∈ evenLagKernelSupport n, evenLagKernel n v * K := by
        apply sum_le_sum
        intro v hmem
        have hpos : 0 ≤ evenLagKernel n v := centeredFejerPowerCoeff_nonneg ..
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left (hv v hmem) hpos
      _ = K := by rw [← sum_mul, evenLagKernel_mass, one_mul]
  exact (norm_sub_le ..).trans ((add_le_add (hBand k h hh) havg).trans_eq
    (by dsimp only [K]; ring))

theorem eventually_localEvenLagError_sub_centeredInner_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ),
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n:ℝ)^(-(3/25):ℝ) →
      |localEvenLagError n J - centeredInnerPrimePairError n (logCutoffDyadicDepth n) J| ≤
        ε * (n:ℝ)/(1+Real.log n)^2 := by
  filter_upwards [eventually_packetBand_halfRadius_scale, eventually_bareLocalPairDifference_bound,
    eventually_dyadicPair_local_weight_commutator_le (half_pos hε),
    eventually_abs_taperedGridLagTest_sub_inner_le (half_pos hε)]
    with n hr hBare hC hD J hJ hMean
  let k := logCutoffDyadicDepth n
  let Q := ε*n/(1+Real.log n)^2
  have hq : ε/2*n/(1+Real.log n)^2 = Q/2 := by dsimp only [Q]; ring
  have hc : |gridEvenLagCommutator n k J| ≤ Q/2 := by
    rw [← hq]
    exact hC J (evenLagTestIndices n) k
      (fun j u => integerFourierPhase (2*u) ((j:ℝ)/packetFejerMesh n)) hJ hMean
      (fun _ hu => evenLagTestIndices_near hu)
      (fun _ _ _ _ => by simp only [integerFourierPhase, Complex.norm_exp_ofReal_mul_I, le_refl])
  have hd := hD J (bareLocalPairDifference n k) hJ hMean (hBare k)
  rw [hq] at hd
  rw [localEvenLagError_eq_bare_sub_commutator hr.1 J]
  change |taperedGridLagTest n J (mediumEvenPrimeShifts n) (bareLocalPairDifference n k) -
    gridEvenLagCommutator n k J - centeredInnerPrimePairError n k J| ≤ Q
  rw [abs_le] at hd hc ⊢
  change _ ≤ _ - centeredInnerPrimePairError n k J ∧
    _ - centeredInnerPrimePairError n k J ≤ _ at hd
  constructor <;> linarith only [hd.1, hd.2, hc.1, hc.2]

/-- On selected centers separated from the half-integer arcs, the original
signed arithmetic sum and the retained centered sum agree to logarithmic
accuracy. This comparison also gives the upper bound in either direction. -/
theorem eventually_rectangularError_sub_centeredInner_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ),
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n:ℝ)^(-(3/25):ℝ) →
      (∀ j ∈ J, localEvenLagMultiplier n j ≤ (n:ℝ)^(-2:ℝ)) →
      |rectangularDyadicWeightedPrimePairError n J (logCutoffDyadicDepth n) -
        centeredInnerPrimePairError n (logCutoffDyadicDepth n) J| ≤ ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_abs_dyadicPairError_sub_grid_filter_le (half_pos hε),
    eventually_localEvenLagError_sub_centeredInner_le (half_pos hε)] with n hF hC J hJ hMean hSmall
  let k := logCutoffDyadicDepth n
  have hf := hF J k (localEvenLagMultiplier n) hJ (fun j hj =>
    ⟨pow_nonneg (normalizedFejer_nonneg ..) _, hSmall j hj⟩)
  change |rectangularDyadicWeightedPrimePairError n J k - localEvenLagError n J| ≤ _ at hf
  exact (abs_sub_le _ (localEvenLagError n J) _).trans
    ((add_le_add hf (hC J hJ hMean)).trans_eq (by ring))

theorem eventually_centeredInnerPrimePairError_controls_peak_mass
    (hOfficial : LateStepOfficialArcEnergy) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1+2601/20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D \ halfIntegerArc (halfIntegerHeight n), ∃ z : ℤ,
          |x - ((j:ℝ)/packetFejerMesh n + (z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        (1/4:ℝ)^64 * (y*volume.real D) ≤ 512*(ε*n/(1+Real.log n)^2 +
          centeredInnerPrimePairError n (logCutoffDyadicDepth n) J) := by
  filter_upwards [eventually_localEvenLagError_controls_peak_mass hOfficial (half_pos hε),
    eventually_localEvenLagError_sub_centeredInner_le (half_pos hε)]
    with n hP hErr y D hy hm hw hp
  obtain ⟨J,hJ,hBack,hMean,h⟩ := hP y D hy hm hw hp
  refine ⟨J,hJ,hBack,hMean,?_⟩
  have he := (abs_le.mp (hErr J hJ hMean)).2
  linarith only [h,he,show ε*n/(1+Real.log n)^2 = 2*(ε/2*n/(1+Real.log n)^2) by ring]

private theorem signed_le_budget_add_sqrt {s t e v : ℝ}
    (hst : s - t ≤ e) (htv : (max 0 t)^2 ≤ v) :
    s ≤ e + Real.sqrt v := by
  have ht : t ≤ Real.sqrt v := (le_max_right 0 t).trans (Real.le_sqrt_of_sq_le htv)
  linarith only [hst,ht]

/-- Direct upper estimate of the original signed sum on the separated grid. -/
theorem eventually_rectangularError_le_centered_positive_sqrt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ,
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n:ℝ)^(-(3/25):ℝ) →
      (∀ j ∈ J, localEvenLagMultiplier n j ≤ (n:ℝ)^(-2:ℝ)) →
      rectangularDyadicWeightedPrimePairError n J (logCutoffDyadicDepth n) ≤
        ε*n/(1+Real.log n)^2 + Real.sqrt (2*(n:ℝ)^(-(3/25):ℝ) *
          innerLagPositiveProjectionSquareSum n J (bareLocalPairDifference n (logCutoffDyadicDepth n))) := by
  filter_upwards [eventually_rectangularError_sub_centeredInner_le hε,
    eventually_packetBand_halfRadius_scale] with n hC hr J hJ hM hSep
  let k := logCutoffDyadicDepth n
  apply signed_le_budget_add_sqrt (t := centeredInnerPrimePairError n k J)
  · exact (abs_le.mp (hC J hJ hM hSep)).2
  · exact taperedGridLagTest_inner_positive_part_sq_le n J (bareLocalPairDifference n k)
      hr.1 hJ hM

/-- A one-sided threshold on the positive arithmetic projections pays for
the original signed test, with epsilon covering the three transfers. -/
theorem eventually_rectangularError_le_of_centered_positive_square
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ,
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n:ℝ)^(-(3/25):ℝ) →
      (∀ j ∈ J, localEvenLagMultiplier n j ≤ (n:ℝ)^(-2:ℝ)) →
      innerLagPositiveProjectionSquareSum n J (bareLocalPairDifference n (logCutoffDyadicDepth n)) ≤
        (η^2/2)*(n:ℝ)^(53/25:ℝ)/(1+Real.log n)^4 →
      rectangularDyadicWeightedPrimePairError n J (logCutoffDyadicDepth n) ≤
        (ε+η)*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_rectangularError_sub_centeredInner_le hε,
    eventually_packetBand_halfRadius_scale, eventually_ge_atTop (1 : ℕ)]
    with n hC hr hn J hJ hM hSep hSq
  have h1 := (abs_le.mp (hC J hJ hM hSep)).2
  have h2 : centeredInnerPrimePairError n (logCutoffDyadicDepth n) J ≤ _ :=
    taperedGridLagTest_inner_le_of_positive_projection_square_sum hn J _ hη hr.1 hJ hM hSq
  linarith only [h1,h2,show (ε+η)*n/(1+Real.log n)^2 =
    ε*n/(1+Real.log n)^2 + η*n/(1+Real.log n)^2 by ring]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_rectangularError_sub_centeredInner_le
#print axioms Goldbach.PrivateResearch.eventually_centeredInnerPrimePairError_controls_peak_mass
#print axioms Goldbach.PrivateResearch.eventually_rectangularError_le_centered_positive_sqrt
#print axioms Goldbach.PrivateResearch.eventually_rectangularError_le_of_centered_positive_square
