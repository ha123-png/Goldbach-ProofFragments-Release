import DyadicWordCellCriterion

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The union of all return arcs for the finite set of dyadic steps. -/
def dyadicReturnSet (k H : ℕ) : Set ℝ :=
  ⋃ d ∈ dyadicStepSet k, dyadicStepArc d H

theorem mem_dyadicReturnSet_iff {k H : ℕ} {t : ℝ} :
    t ∈ dyadicReturnSet k H ↔ DyadicStepReturns k H t := by
  simp only [dyadicReturnSet, Set.mem_iUnion, DyadicStepReturns, exists_prop]

theorem measurableSet_dyadicReturnSet (k H : ℕ) : MeasurableSet (dyadicReturnSet k H) := by
  exact (dyadicStepSet k).measurableSet_biUnion (fun d _ => measurableSet_dyadicStepArc d H)

/-- Remove the return arcs from an arbitrary measurable peak set. -/
theorem eventually_dyadicReturn_remainder_peak_mass_of_reducedUnitArcEnergy {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hEnergy : ReducedUnitArcEnergyInput C) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      let R := dyadicReturnSet (dyadicStepLength n) (dyadicStepArcHeight n)
      y * volume.real D ≤ ε * n / (1 + Real.log n)^2 + y * volume.real (D \ R) := by
  filter_upwards [eventually_dyadicReturn_peak_mass_of_reducedUnitArcEnergy hC hε hEnergy]
    with n hReturn
  intro y D hy hD hDomain hPeaks R
  have hR : MeasurableSet R := measurableSet_dyadicReturnSet _ _
  have hRestricted : HasNearRootResidualPeaks n y (D ∩ R) := fun u hu => hPeaks u hu.1
  have hPaid : y * volume.real (D ∩ R) ≤ ε * n / (1 + Real.log n)^2 :=
    hReturn y (D ∩ R) hy (hD.inter hR) (fun _ hu => hDomain hu.1) hRestricted
      (fun _ hu => mem_dyadicReturnSet_iff.mp hu.2)
  have hFinite : volume D ≠ ⊤ := ((measure_mono hDomain).trans_lt measure_Icc_lt_top).ne
  rw [← measureReal_inter_add_sdiff (μ := volume) hR hFinite, mul_add]
  exact add_le_add hPaid le_rfl

/-- Outside the return arcs, every pair of tracked dyadic frequencies has
distance greater than the return radius modulo every integer. -/
theorem dyadicStep_separated_mod_one_of_not_mem_returnSet {k H i j : ℕ} {u : ℝ}
    (hu : u ∉ dyadicReturnSet k H) (hij : i < j) (hj : j ≤ k) (z : ℤ) :
    1 / (8 * (H : ℝ)) <
      |(dyadicStepFrequency j : ℝ) * u - (dyadicStepFrequency i : ℝ) * u - z| := by
  let d := dyadicStepFrequency j - dyadicStepFrequency i
  have hd : d ∈ dyadicStepSet k := by
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hij⟩, rfl⟩
  have hFreq : dyadicStepFrequency i ≤ dyadicStepFrequency j := by
    have hpos := (dyadicStepSet_bounds hd).1
    dsimp only [d] at hpos
    omega
  rw [← sub_mul, ← Nat.cast_sub hFreq]
  exact lt_of_not_ge (fun h => hu (mem_dyadicReturnSet_iff.mpr ⟨d, hd, z, h⟩))

private theorem dyadicStepFrequency_eq_two_pow_of_pos {i : ℕ} (hi : 0 < i) :
    dyadicStepFrequency i = 2^i := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem dyadicPowers_separated_mod_one_of_not_mem_returnSet {k H i j : ℕ} {u : ℝ}
    (hu : u ∉ dyadicReturnSet k H) (hi : 0 < i) (hij : i < j) (hj : j ≤ k) (z : ℤ) :
    1 / (8 * (H : ℝ)) < |(2 : ℝ)^j * u - (2 : ℝ)^i * u - z| := by
  simpa only [dyadicStepFrequency_eq_two_pow_of_pos hi,
    dyadicStepFrequency_eq_two_pow_of_pos (hi.trans hij), Nat.cast_pow, Nat.cast_ofNat] using
    dyadicStep_separated_mod_one_of_not_mem_returnSet hu hij hj z

/-- Doubling both frequencies includes exponent zero at half the separation
radius, for pairs whose successors are in the tracked range. -/
theorem dyadicPowers_separated_mod_one_of_not_mem_returnSet_below_depth
    {k H i j : ℕ} {u : ℝ} (hu : u ∉ dyadicReturnSet k H)
    (hij : i < j) (hj : j < k) (z : ℤ) :
    1 / (16 * (H : ℝ)) < |(2 : ℝ)^j * u - (2 : ℝ)^i * u - z| := by
  have h := dyadicPowers_separated_mod_one_of_not_mem_returnSet hu
    (show 0 < i + 1 by omega) (show i + 1 < j + 1 by omega) (show j + 1 ≤ k by omega) (2 * z)
  have heq : (2 : ℝ)^(j + 1) * u - (2 : ℝ)^(i + 1) * u - ((2 * z : ℤ) : ℝ) =
      2 * ((2 : ℝ)^j * u - (2 : ℝ)^i * u - z) := by
    simp only [pow_succ, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hHalf : 1 / (8 * (H : ℝ)) = 2 * (1 / (16 * (H : ℝ))) := by ring
  linarith only [h, hHalf]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.measurableSet_dyadicReturnSet
#print axioms Goldbach.PrivateResearch.eventually_dyadicReturn_remainder_peak_mass_of_reducedUnitArcEnergy
#print axioms Goldbach.PrivateResearch.dyadicStep_separated_mod_one_of_not_mem_returnSet
#print axioms Goldbach.PrivateResearch.dyadicPowers_separated_mod_one_of_not_mem_returnSet
#print axioms Goldbach.PrivateResearch.dyadicPowers_separated_mod_one_of_not_mem_returnSet_below_depth
