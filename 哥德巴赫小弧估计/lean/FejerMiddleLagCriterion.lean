import FejerMiddleLagIdentity
import WeightedFejerFrequencyBands
import FejerPowerLeakage
import NearRootFejerSeparation
import CompositeOffDiagonalCriterion

open MeasureTheory Filter Finset

namespace Goldbach.PrivateResearch

/-- For each measurable half-packet set a common finite weight transfers
its composite energy to one signed sum of genuinely intermediate lags. -/
theorem eventually_exists_fejer_middleLag_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ), MeasurableSet H →
      H ⊆ Set.Icc (0:ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ)/2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        ∀ W : ℕ, (1/4:ℝ)^64 * (∫ t in H, ‖compositePrimeSpectrum n W t‖^2) ≤
          ε*n/(1+Real.log n)^2 + fejerMiddleLagSum n W (packetFejerMesh n) J := by
  let η := ε/7
  have hη : 0 < η := by dsimp [η]; positivity
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<11/100)).comp hNat).eventually_ge_atTop 3
  filter_upwards [eventually_packetFejerMesh_scale, eventually_relaxedHalfPacket_measure_le,
    eventually_shiftedFejerPow64_packet_leakage, eventually_weighted_fejer_frequencyBand_energy_sum_le,
    eventually_fejerPow64_primeBlock_budgets hη, eventually_asymmetricUnitLongPrime_diagonal_le
      (by norm_num : (0:ℝ)<1/20000) hη, hGrow] with n hs hVol hLeak hBands hPrime hDiag hGrowN
  intro H hH hUnit hPacket
  let M := packetFejerMesh n
  let R := packetBandRadius n
  let d := 2*sharpPrimeCorrelationRadius n+1
  have hM := packetFejerMesh_pos n
  obtain ⟨J,hJ,hBack,hMean,hCover⟩ :=
    exists_fejer_weight_cover _ M hM hs.1 H hH hUnit hPacket
  let w := shiftedFejerPowerSum M J 64
  have hμ := hMean.trans (mul_le_mul_of_nonneg_left hVol (by norm_num))
  refine ⟨J,hJ,hBack,hμ,?_⟩
  intro W
  let c := fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ)
  have hLarge : ∀ p ∈ longBlockPrimes n, 64*((M:ℤ)-1) < (p:ℤ) := by
    intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hn := Nat.lt_floor_add_one ((n:ℝ)^(21/40:ℝ))
    have hp' : (n:ℝ)^(21/40:ℝ) < (p:ℝ) := hn.trans_le (by exact_mod_cast h)
    have hB := hs.2.1.trans hp'
    exact_mod_cast hB
  have hd : (d:ℝ) ≤ (n:ℝ)^(11/100:ℝ) := by
    have h := Nat.floor_le (show 0 ≤ (n:ℝ)^(11/100:ℝ)/3 by positivity)
    change (3:ℝ) ≤ (n:ℝ)^(11/100:ℝ) at hGrowN
    dsimp [d,sharpPrimeCorrelationRadius]
    push_cast
    linarith only [h,hGrowN]
  have hRow := (hPrime W M R d J hLarge hd hμ).1
  rw [sum_fejerPow64_longPrimeBlock_eq_mean_mul n W M J hLarge] at hRow
  change ((2*sharpPrimeCorrelationRadius n+1:ℕ):ℝ) * _ ≤ _ at hRow
  push_cast at hRow
  have hw (t : ℝ) : 0 ≤ w t ∧ w t ≤ 1 :=
    ⟨(fejer_weight_between_zero_and_grid hM J t).1, (fejer_weight_between_zero_and_grid hM J t).2.trans
      (normalizedFejer_grid_partial_nonneg_le_one hM J hJ t).2⟩
  have hb := hBands w (fejer_weight_continuous M J) hw (hLeak H J hJ hPacket hBack) c
  have hCol := hb.trans (hDiag W _ (by positivity) le_rfl)
  have hComp : Continuous (fun t => ‖compositePrimeSpectrum n W t‖^2) := by
    simp_rw [compositePrimeSpectrum,residualPolynomial_eq_sum]
    fun_prop
  have hE := hCover _ hComp (fun _ => sq_nonneg _)
  apply hE.trans
  apply (fejer_energy_le_middleLagSum n W M J hM hLarge).trans
  refine add_le_add ?_ le_rfl
  dsimp only [energyOnPeriod]
  have hScale : 7*(η*n/(1+Real.log n)^2) = ε*n/(1+Real.log n)^2 := by dsimp [η]; ring
  rw [← hScale]
  linarith only [hRow,hCol]

private theorem charge_le_of_scaled_charge_le (x z u : ℝ)
    (hx : (1/4:ℝ)^64 * x ≤ z) (hz : z ≤ (1/4:ℝ)^64 * u) : x ≤ u := by
  linarith only [hx,hz]

/-- The original middle-height measure budget follows from a one-sided
bound for the displayed finite sum evaluated on this particular grid. -/
theorem eventually_fejer_middleLag_suffices {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n:ℝ)^(1+2601/20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ t ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n/(1+Real.log n)^8 ≤ (q:ℝ) ∧
        (q:ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n) ∧
        y/64 < ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
          nearRootRationalModel n q (t-(a:ℝ)/q)‖^2) →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) →
        ε*n/(1+Real.log n)^2 + fejerMiddleLagSum n W (packetFejerMesh n) J ≤
          (1/4:ℝ)^64 * ((n:ℝ)/(3276800000*(1+Real.log n)^2)) →
        y * volume.real D ≤ (n:ℝ)/(6400000*(1+Real.log n)^2) := by
  filter_upwards [eventually_composite_offDiagonal_suffices,
    eventually_exists_fejer_middleLag_bound hε] with n hOld hNew
  intro y D hy hD hWin hCover
  have hSub : D ⊆ Set.Icc (0:ℝ) 1 := fun _ ht => Set.Ioc_subset_Icc_self (hWin ht).1
  have hPk := fun t (ht:t∈D) => (hWin ht).2
  obtain ⟨J,hJ,hBack,hMean,hE⟩ := hNew D hD hSub hPk
  refine ⟨J,hJ,hBack,hMean,?_⟩
  intro W hW hWn hFar
  apply hOld W y D D hW hWn hy hD hD (Set.Subset.refl _) hSub hPk hCover
  apply (coeff_offDiagonal_le_energy n W D hSub).trans
  exact charge_le_of_scaled_charge_le _ _ _ (hE W) hFar

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_exists_fejer_middleLag_bound
#print axioms Goldbach.PrivateResearch.eventually_fejer_middleLag_suffices
