import TaperedPrimePairError
import FejerTaperedModelBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The residual for genuine primes at any polynomial model cutoff. The
remaining shifts carry a common coefficient depending only on h. -/
theorem eventually_tapered_primePair_error_controls_peak_mass (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000:ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        ∀ Q : ℕ, (Q:ℝ) ≤ (n:ℝ)^A →
          (1/4:ℝ)^64 * (y * volume.real D) ≤
            256*(ε*n/(1+Real.log n)^2 +
              taperedPrimePairError n (packetFejerMesh n) Q (packetBandRadius n/2) J) := by
  let η := ε/3
  have hη : 0 < η := div_pos hε (by norm_num)
  filter_upwards [eventually_exists_fejer_oddPrime_peak_cover,
    eventually_nearRoot_mangoldt_center_model_parity_budget A hη,
    eventually_abs_oddPrime_plateauFejerGram_le hη,
    eventually_plateau_fejer_mangoldt_model_budget A hη,eventually_packetBand_halfRadius_scale]
    with n hSet hModel hPr hTri hScale
  intro y D hy hD hWin hPeak
  obtain ⟨J,hJ,hBack,hMean,hE⟩ := hSet y D hy hD hWin hPeak
  refine ⟨J,hJ,hBack,hMean,?_⟩
  intro Q hQ
  let M := packetFejerMesh n
  let r := packetBandRadius n/2
  let K := η*n/(1+Real.log n)^2
  let w := shiftedFejerPowerSum M J 64
  let F := weightedSmallCenterModel n M Q J
  have hPacket := fun t (ht:t∈D) => (hWin ht).2
  have hBound := (hModel D J Q hQ hJ hPacket (fun t ht => by
    obtain ⟨a,q,hq,hLo,hHi,hC,hA,_⟩ := hPeak t ht
    exact ⟨a,q,hq,hLo,hHi,hC,hA⟩) hBack hMean).2
  have hMain : (∑ h ∈ evenFejerShifts M, F h).re ≤ K := (Complex.re_le_norm _).trans hBound
  have hReal : plateauGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n)) ≤ K :=
    (le_abs_self _).trans (hPr D J hJ hPacket hBack r hScale.1 hScale.2.2)
  have ht := (hTri D J hJ hPacket hBack r Q hScale.1 hScale.2.2 hQ).2.2
  let Z := fejerTaperedMangoldtModelPair n M Q J (plateauLagWeight r) Even
  have hZ : Z.re = ∑ h ∈ evenFejerShifts M, plateauLagWeight r h * (F h).re := by
    simp only [Z,fejerTaperedMangoldtModelPair,evenFejerShifts,F,weightedSmallCenterModel,
      Complex.re_sum,Complex.re_ofReal_mul]
  have hNeg : - (∑ h ∈ evenFejerShifts M, plateauLagWeight r h * (F h).re) ≤ K :=
    hZ ▸ (neg_le_abs Z.re).trans ((Complex.abs_re_le_norm Z).trans ht)
  apply hE.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [oddPrime_energy_eq_tapered_error n M Q r hScale.1 J]
  refine add_le_add ?_ le_rfl
  have hs : ε*n/(1+Real.log n)^2 = K+K+K := by dsimp only [K,η]; ring
  rw [hs,sub_eq_add_neg]
  exact add_le_add (add_le_add hReal hMain) hNeg

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_tapered_primePair_error_controls_peak_mass
