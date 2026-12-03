import NearRootDyadicStepVariance
import ReducedPrimeCellMass

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

noncomputable def reducedUnitArcEnergy (n q h : ℕ) : ℝ :=
  let R := (h : ℝ) / ((q : ℝ) * n)
  ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
    ∫ t in Set.Icc ((a : ℝ) / q - R) ((a : ℝ) / q + R),
      ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2

/-- The remaining analytic premise, stated at the same radius scale as
`SqrtBandGRH.per_denominator_energy_l2`. At denominator one the two
endpoint representatives are included, which can be paid by a factor two. -/
def ReducedUnitArcEnergyInput (C : ℝ) : Prop :=
  ∀ n q h : ℕ, 2 ≤ n → 0 < q → q ≤ n →
    let R := (h : ℝ) / ((q : ℝ) * n)
    0 < R → R ≤ 1 / 24 → 1 ≤ ((n : ℝ) + 1) * R →
    reducedUnitArcEnergy n q h ≤ C * (1 + Real.log (n : ℝ)) ^ 4 * (h : ℝ)

theorem sum_reducedPrimeCellEnergy_eq_sum_reducedUnitArcEnergy (n d : ℕ) (H : ℝ) :
    (∑ i ∈ reducedStepCenters d, reducedPrimeCellEnergy n d H i) =
      ∑ q ∈ d.divisors,
        reducedUnitArcEnergy n q (reducedStepArcHeight ((n : ℝ) / (8 * H)) d q) := by
  rw [reducedStepCenters, sum_sigma]
  rfl

private theorem reducedDyadicArc_admissible {n d q : ℕ} {H : ℝ}
    (hn : 48 ≤ n) (hd : 0 < d) (hq : 0 < q) (hH : 6 ≤ H)
    (hWide : (d : ℝ) * (8 * H) ≤ n) :
    let R := (reducedStepArcHeight ((n : ℝ) / (8 * H)) d q : ℝ) / ((q : ℝ) * n)
    0 < R ∧ R ≤ 1 / 24 ∧ 1 ≤ ((n : ℝ) + 1) * R := by
  intro R
  have hn0 : 0 < n := by omega
  have hH0 : 0 < H := by linarith only [hH]
  have hRad := reducedStepArcRadius_bounds (d := d) (q := q) hn0 hd hq hH0
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnR : (48 : ℝ) ≤ n := by exact_mod_cast hn
  have hlower : 1 / (n : ℝ) ≤ R := by
    have hden : 8 * H * (d : ℝ) ≤ n := by linarith only [hWide]
    exact (one_div_le_one_div_of_le (by positivity) hden).trans hRad.2.1
  have hupper₁ : 1 / (8 * H * (d : ℝ)) ≤ 1 / 48 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 48)
    nlinarith only [hH, hdR, mul_nonneg (sub_nonneg.mpr hdR) (sub_nonneg.mpr hH)]
  have hupper₂ : 1 / ((q : ℝ) * (n : ℝ)) ≤ 1 / 48 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 48)
    nlinarith only [hqR, hnR, mul_nonneg (sub_nonneg.mpr hqR) (sub_nonneg.mpr hnR)]
  refine ⟨(one_div_pos.mpr (Nat.cast_pos.mpr hn0)).trans_le hlower,
    hRad.2.2.le.trans (by linarith only [hupper₁, hupper₂]), ?_⟩
  calc
    1 = (n : ℝ) * (1 / (n : ℝ)) := by field_simp
    _ ≤ ((n : ℝ) + 1) * R := mul_le_mul (by linarith) hlower (by positivity) (by positivity)

private theorem dyadicStepArcHeight_ge_six {n : ℕ} (hn : 48 ≤ n) :
    6 ≤ dyadicStepArcHeight n := by
  have hlog := Nat.le_log_of_pow_le (x := 4) (by decide : 1 < (2 : ℕ)) (by omega : 2 ^ 4 ≤ n)
  have hk : 2 ≤ dyadicStepLength n := by unfold dyadicStepLength; omega
  exact (show 6 ≤ (2 : ℕ)^10 by decide).trans <|
    (Nat.pow_le_pow_left hk 10).trans (dyadicStepArcHeight_bounds n).2.1

private theorem dyadicStep_integer_return {d H : ℕ} {t : ℝ}
    (hd : 0 < d) (hH : 0 < H) (hT : t ∈ Set.Icc 0 1) (hArc : t ∈ dyadicStepArc d H) :
    ∃ a : ℕ, a ≤ d ∧ |(d : ℝ) * t - a| ≤ 1 / (8 * (H : ℝ)) := by
  obtain ⟨a, ha, hA⟩ := (dyadicStepArc_iff_exists_numerator hd hH hT).mp hArc
  refine ⟨a, ha, ?_⟩
  have he : (d : ℝ) * t - (a : ℝ) = (d : ℝ) * (t - (a : ℝ) / d) := by field_simp
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  calc
    _ ≤ (d : ℝ) * (1 / (8 * (H : ℝ) * (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg d)
    _ = _ := by field_simp

theorem eventually_dyadicStep_local_mass_of_reducedUnitArcEnergy {C : ℝ} (hC : 0 ≤ C)
    (hEnergy : ReducedUnitArcEnergyInput C) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      ∀ d ∈ dyadicStepSet (dyadicStepLength n), D ⊆ dyadicStepArc d (dyadicStepArcHeight n) →
      y * volume.real D ≤ (256 * C) * n * (1 + Real.log (n : ℝ)) ^ 5 /
        (dyadicStepArcHeight n : ℝ) := by
  filter_upwards [eventually_step_peak_mass_le_reduced_prime_energy,
    eventually_dyadicStep_window_bounds, eventually_ge_atTop (48 : ℕ)] with n hPeak hWindow hn
  intro y D hy hMeas hDomain hResidual d hd hArc
  let H : ℝ := dyadicStepArcHeight n
  let L := 1 + Real.log (n : ℝ)
  let U := (n : ℝ) / (8 * H)
  have hd0 : 0 < d := (dyadicStepSet_bounds hd).1
  have hHn : 0 < dyadicStepArcHeight n := (dyadicStepArcHeight_bounds n).1
  have hH0 : 0 < H := Nat.cast_pos.mpr hHn
  have hH6 : 6 ≤ H := by dsimp only [H]; exact_mod_cast dyadicStepArcHeight_ge_six hn
  obtain ⟨hdSqrt, hWidth⟩ := hWindow d hd
  have hWidthR : (d : ℝ) * (8 * H) ≤ n := by dsimp only [H]; exact_mod_cast hWidth
  have hdN : (d : ℝ) ≤ n := by
    have hScale : (1 : ℝ) ≤ 8 * H := by linarith only [hH6]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg d) hScale).trans hWidthR
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hdU : (d : ℝ) ≤ U := (le_div_iff₀ (by positivity : 0 < 8 * H)).mpr hWidthR
  have hStep := hPeak y D D hy hResidual (fun _ ht => ht) hMeas hDomain d H hd0 hdSqrt hH0
    (fun t ht => dyadicStep_integer_return hd0 hHn (hDomain ht) (hArc ht))
  have hLog : 1 + Real.log (d : ℝ) ≤ L := by
    dsimp only [L]
    exact add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hd0) hdN)
  have hHeight : ∑ q ∈ d.divisors, (reducedStepArcHeight U d q : ℝ) ≤ 2 * (U * L) := by
    calc
      _ ≤ U * (1 + Real.log (d : ℝ)) + d := sum_reducedStepArcHeight_le hU hd0
      _ ≤ U * L + U := add_le_add (mul_le_mul_of_nonneg_left hLog hU) hdU
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hL hU]
  have hEach (q : ℕ) (hq : q ∈ d.divisors) :
      reducedUnitArcEnergy n q (reducedStepArcHeight U d q) ≤
        C * L ^ 4 * (reducedStepArcHeight U d q : ℝ) := by
    have hq0 := Nat.pos_of_mem_divisors hq
    have hqd := Nat.le_of_dvd hd0 (Nat.dvd_of_mem_divisors hq)
    have hqn := hqd.trans (Nat.cast_le.mp hdN)
    have hRad := reducedDyadicArc_admissible hn hd0 hq0 hH6 hWidthR
    exact hEnergy n q _ (by omega) hq0 hqn hRad.1 hRad.2.1 hRad.2.2
  calc
    _ ≤ 1024 * ∑ q ∈ d.divisors, reducedUnitArcEnergy n q (reducedStepArcHeight U d q) := by
      rw [sum_reducedPrimeCellEnergy_eq_sum_reducedUnitArcEnergy] at hStep
      exact hStep
    _ ≤ 1024 * ∑ q ∈ d.divisors, C * L ^ 4 * (reducedStepArcHeight U d q : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hEach) (by norm_num)
    _ = 1024 * (C * L ^ 4 * ∑ q ∈ d.divisors, (reducedStepArcHeight U d q : ℝ)) := by
      simp only [mul_sum]
    _ ≤ 1024 * (C * L ^ 4 * (2 * (U * L))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHeight (by positivity)) (by norm_num)
    _ = _ := by
      change _ = 256 * C * (n : ℝ) * L ^ 5 / H
      dsimp only [U]
      ring

theorem eventually_dyadicReturn_peak_mass_of_reducedUnitArcEnergy {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hEnergy : ReducedUnitArcEnergyInput C) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      (∀ t ∈ D, DyadicStepReturns (dyadicStepLength n) (dyadicStepArcHeight n) t) →
      y * volume.real D ≤ ε * n / (1 + Real.log (n : ℝ)) ^ 2 :=
  eventually_dyadicStep_residual_returns_le_of_uniform (by positivity : 0 ≤ 256 * C) hε
    (eventually_dyadicStep_local_mass_of_reducedUnitArcEnergy hC hEnergy)

theorem eventually_dyadicWord_peak_mass_of_reducedUnitArcEnergy {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hEnergy : ReducedUnitArcEnergyInput C) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      (∀ t ∈ D, ∃ i j, i < j ∧ j ≤ dyadicStepLength n ∧
          dyadicStepWord (dyadicStepBitDepth n) i t = dyadicStepWord (dyadicStepBitDepth n) j t) →
      y * volume.real D ≤ ε * n / (1 + Real.log (n : ℝ)) ^ 2 :=
  eventually_dyadicStep_residual_arc_le_of_uniform (by positivity : 0 ≤ 256 * C) hε
    (eventually_dyadicStep_local_mass_of_reducedUnitArcEnergy hC hEnergy)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_dyadicStep_local_mass_of_reducedUnitArcEnergy
#print axioms Goldbach.PrivateResearch.eventually_dyadicReturn_peak_mass_of_reducedUnitArcEnergy
#print axioms Goldbach.PrivateResearch.eventually_dyadicWord_peak_mass_of_reducedUnitArcEnergy
