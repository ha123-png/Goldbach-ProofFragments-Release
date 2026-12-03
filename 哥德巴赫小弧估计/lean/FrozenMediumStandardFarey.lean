import HalfHighFareyLayerBudget
import HalfHighFareyLayerScale
import FrozenPrimeRowTarget

open Filter Finset MeasureTheory
namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- The part of the frozen mask below the indicated prime amplitude, covered by
standard Farey arcs of reduced representatives with denominator at most n^u. -/
noncomputable def frozenMediumStandardFarey (n : ℕ) (u σ : ℝ) : Set ℝ :=
  ((Set.Ioc 0 1 ∩ primeRowMask n) ∩ {t | ‖frozenPrimeSpectrum n t‖ ≤ (n : ℝ)^σ}) ∩
    ⋃ q ∈ Icc 1 ⌊(n : ℝ)^u⌋₊, ⋃ a ∈ (range q).filter (fun a => a.Coprime q),
      orbitArc q a (1 / ((q : ℝ) * Real.sqrt n))

theorem frozenMediumStandardFarey_measurable (n : ℕ) (u σ : ℝ) :
    MeasurableSet (frozenMediumStandardFarey n u σ) := by
  have hF : Continuous (fun t => ‖frozenPrimeSpectrum n t‖) := by
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  exact ((measurableSet_Ioc.inter (measurable_primeRowMask n)).inter
    (isClosed_le hF continuous_const).measurableSet).inter
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc)

theorem frozenMediumStandardFarey_finite_bound {n : ℕ} (hn : 4 ≤ n) (u σ : ℝ) :
    (∫ t in frozenMediumStandardFarey n u σ, ‖frozenPrimeSpectrum n t‖^2) ≤
      2 * ((n : ℝ)^σ)^2 * ((n : ℝ)^(1/2:ℝ) / n) *
        ((n : ℝ)^(1/4:ℝ) + 2 * (2 * Real.exp (109/5)) *
          (n : ℝ)^(-(13/100):ℝ) * (n : ℝ)^u) := by
  let D := frozenMediumStandardFarey n u σ
  let R := ⌊(n : ℝ)^u⌋₊
  have hI : D ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1.1
  have hHalf (t : ℝ) (ht : t ∈ D) : (length n : ℝ)/2 < packet (length n) t := by
    have hp := ht.1.1.2.1.1.2
    have hk : 0 < (length n : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left 1 _)
    linarith only [(lt_div_iff₀ hk).mp hp]
  have hArc (t : ℝ) (ht : t ∈ D) : ∃ q ∈ Icc 1 R, ∃ a ∈ range q,
      a.Coprime q ∧ t ∈ orbitArc q a ((1 / Real.sqrt n) / q) := by
    have h := ht.2
    simp only [Set.mem_iUnion, exists_prop] at h
    obtain ⟨q, hq, a, ha, htArc⟩ := h
    exact ⟨q, hq, a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, by
      simpa only [div_div, mul_comm (Real.sqrt (n : ℝ)) (q : ℝ)] using htArc⟩
  have hPoint (t : ℝ) (ht : t ∈ D) : ‖frozenPrimeSpectrum n t‖^2 ≤ ((n : ℝ)^σ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ht.1.2 2
  have hBound := frozenHalfHigh_farey_layer_energy hn (δ := 1 / Real.sqrt n)
    (by positivity) le_rfl (sq_nonneg _) (frozenMediumStandardFarey_measurable n u σ)
    hI hHalf hArc hPoint
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hRad : 1 / Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) / n := by
    rw [← Real.sqrt_eq_rpow]
    apply (div_eq_div_iff (Real.sqrt_pos.mpr hnR).ne' hnR.ne').mpr
    nlinarith only [Real.sq_sqrt hnR.le]
  rw [hRad] at hBound
  apply hBound.trans
  have hFloor : (R : ℝ) ≤ (n : ℝ)^u := Nat.floor_le (by positivity)
  gcongr

/-- With the standard radius, sublinearity holds simultaneously for all
denominators up to n^u in this height layer. -/
theorem eventually_frozenMediumStandardFarey {u σ ε : ℝ} (hε : 0 < ε)
    (hSmall : 2*σ + 1/2 < 7/4) (hLarge : 2*σ + u + 1/2 < 213/100) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in frozenMediumStandardFarey n u σ, ‖frozenPrimeSpectrum n t‖^2) ≤ ε*n := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_halfHighFareyLayer_bound
    (C := 2 * Real.exp (109/5)) (by positivity) hε hSmall hLarge] with n hn hb
  exact (frozenMediumStandardFarey_finite_bound hn u σ).trans hb

/-- Explicit strict power saving on the original mask, for every n ≥ 4. -/
theorem frozenMediumStandardFarey_concrete {n : ℕ} (hn : 4 ≤ n) :
    (∫ t in frozenMediumStandardFarey n (23/50) (73/125), ‖frozenPrimeSpectrum n t‖^2) ≤
      (2 + 8 * Real.exp (109/5)) * (n : ℝ)^(499/500 : ℝ) := by
  have h := halfHighFareyLayer_explicit_bound (x := (n : ℝ)) (C := 2 * Real.exp (109/5))
    (Nat.one_le_cast.mpr (by omega)) (by positivity)
  exact (frozenMediumStandardFarey_finite_bound hn (23/50) (73/125)).trans (h.trans_eq (by ring))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenMediumStandardFarey_concrete
#print axioms Goldbach.PrivateResearch.eventually_frozenMediumStandardFarey

