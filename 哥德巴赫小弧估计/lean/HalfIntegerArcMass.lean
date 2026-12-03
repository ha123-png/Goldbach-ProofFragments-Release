import LateStepArcBudget

open Filter MeasureTheory

namespace Goldbach.PrivateResearch

def halfIntegerArc (H : ℝ) : Set ℝ :=
  {t | ∃ a : ℕ, a ≤ 2 ∧ |2 * t - (a : ℝ)| ≤ 1 / (8 * H)}

noncomputable def halfIntegerHeight (n : ℕ) : ℝ :=
  (1 + Real.log n) ^ 10

theorem measurableSet_halfIntegerArc (H : ℝ) : MeasurableSet (halfIntegerArc H) := by
  let A (a : ℕ) : Set ℝ := {t | |2 * t - (a : ℝ)| ≤ 1 / (8 * H)}
  have hA (a : ℕ) : MeasurableSet (A a) := by
    exact (isClosed_le (((continuous_const.mul continuous_id).sub continuous_const).abs)
      continuous_const).measurableSet
  have hEq : halfIntegerArc H = ⋃ a : ℕ, if a ≤ 2 then A a else ∅ := by
    ext t
    simp only [halfIntegerArc, Set.mem_ofPred_eq, Set.mem_iUnion]
    apply exists_congr
    intro a
    by_cases ha : a ≤ 2 <;> simp [ha, A]
  rw [hEq]
  apply MeasurableSet.iUnion
  intro a
  split_ifs
  · exact hA a
  · exact MeasurableSet.empty

/-- Half-integer returns contribute an arbitrarily small part of the middle-height peak budget. -/
theorem eventually_halfIntegerArc_peak_mass_of_reducedUnitArcEnergy {C ε : ℝ}
    (hC : 0 ≤ C) (hEnergy : ReducedUnitArcEnergyInput C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
      MeasurableSet D → D ⊆ Set.Icc 0 1 →
      y * volume.real (D ∩ halfIntegerArc (halfIntegerHeight n)) ≤
        ε * n / (1 + Real.log n) ^ 2 := by
  let B := 256 * C
  have hLogGrowth : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lateStep_peak_mass_of_reducedUnitArcEnergy hC hEnergy,
    hLogGrowth.eventually_ge_atTop (max 5 (B / ε)),
    eventually_logScale_le_rpow (ε := 1 / 10) (a := 1 / 2) (by norm_num) (by norm_num)]
    with n hArc hLarge hUpper y D hy hPeaks hD hDomain
  let L := 1 + Real.log (n : ℝ)
  have hL6 : 6 ≤ L := by
    dsimp only [L]
    linarith only [(le_max_left 5 (B / ε)).trans hLarge]
  have hL1 : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 6).trans hL6
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hH6 : 6 ≤ halfIntegerHeight n := by
    change 6 ≤ L ^ 10
    exact (by norm_num : (6 : ℝ) ≤ 6 ^ 10).trans
      (pow_le_pow_left₀ (by norm_num) hL6 10)
  have hHUpper : 8 * halfIntegerHeight n * ((2 : ℕ) : ℝ) ≤ n := by
    have hPow : L ^ 10 ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) ^ 10 :=
      pow_le_pow_left₀ hLpos.le hUpper 10
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)] at hPow
    norm_num at hPow
    change 8 * L ^ 10 * 2 ≤ n
    linarith only [hPow, Nat.cast_nonneg (α := ℝ) n]
  let E := D ∩ halfIntegerArc (halfIntegerHeight n)
  have hMeas : MeasurableSet E := hD.inter (measurableSet_halfIntegerArc _)
  have hReturns (t : ℝ) (ht : t ∈ E) :
      ∃ z : ℕ, z ≤ 2 ∧ |((2 : ℕ) : ℝ) * t - z| ≤ 1 / (8 * halfIntegerHeight n) := by
    simpa only [halfIntegerArc, Set.mem_ofPred_eq, Nat.cast_ofNat] using ht.2
  have hMass := hArc y D E hy hPeaks Set.inter_subset_left hMeas
    (Set.inter_subset_left.trans hDomain) 2 (halfIntegerHeight n) (by decide) hH6 hHUpper hReturns
  have hLargeB : B / ε ≤ L := by
    dsimp only [L]
    linarith only [(le_max_right 5 (B / ε)).trans hLarge]
  have hB : B ≤ ε * L := by
    simpa only [mul_comm L ε] using (div_le_iff₀ hε).mp hLargeB
  have hL3 : L ≤ L ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL1 (by decide : (1 : ℕ) ≤ 3)
  have hB3 : B / L ^ 3 ≤ ε := (div_le_iff₀ (pow_pos hLpos 3)).mpr
    (hB.trans (mul_le_mul_of_nonneg_left hL3 hε.le))
  change y * volume.real E ≤ ε * n / L ^ 2
  calc
    _ ≤ B * n * L ^ 5 / L ^ 10 := hMass
    _ = (B / L ^ 3) * n / L ^ 2 := by field_simp [hLpos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB3 (Nat.cast_nonneg n)) (sq_nonneg _)

/-- The same estimate with the per-denominator arc energy statement exposed. -/
theorem eventually_halfIntegerArc_peak_mass_of_official_arc_energy
    (hOfficial : LateStepOfficialArcEnergy) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → HasNearRootResidualPeaks n y D →
      MeasurableSet D → D ⊆ Set.Icc 0 1 →
      y * volume.real (D ∩ halfIntegerArc (halfIntegerHeight n)) ≤
        ε * n / (1 + Real.log n) ^ 2 := by
  obtain ⟨C, hC, hEnergy⟩ := hOfficial
  exact eventually_halfIntegerArc_peak_mass_of_reducedUnitArcEnergy (by positivity)
    (reducedUnitArcEnergyInput_of_official_spectrum hC.le hEnergy) hε

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.measurableSet_halfIntegerArc
#print axioms Goldbach.PrivateResearch.eventually_halfIntegerArc_peak_mass_of_reducedUnitArcEnergy
#print axioms Goldbach.PrivateResearch.eventually_halfIntegerArc_peak_mass_of_official_arc_energy
