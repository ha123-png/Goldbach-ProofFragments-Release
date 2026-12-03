import FrozenSparseNearRootBand
import SparseNearRootVaughanSource
import FrozenPrimeRowTarget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- Every positive denominator in the prescribed power range. -/
noncomputable def allNearRootCoreDenominators (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊Real.sqrt (n : ℝ)⌋₊).filter
    (fun q => (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ))

theorem mem_allNearRootCoreDenominators {n q : ℕ} (hn : 1 ≤ n) :
    q ∈ allNearRootCoreDenominators n ↔
      (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt (n : ℝ) := by
  classical
  unfold allNearRootCoreDenominators
  constructor
  · intro hq
    obtain ⟨hInt, hLow⟩ := mem_filter.mp hq
    have hFloor := (mem_Icc.mp hInt).2
    exact ⟨hLow, (Nat.cast_le.mpr hFloor).trans (Nat.floor_le (Real.sqrt_nonneg _))⟩
  · rintro ⟨hLow, hHigh⟩
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hqR : 0 < (q : ℝ) := (Real.rpow_pos_of_pos hnR _).trans_le hLow
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.cast_pos.mp hqR, Nat.le_floor hHigh⟩, hLow⟩

theorem allNearRootCoreDenominators_card_le (n : ℕ) :
    ((allNearRootCoreDenominators n).card : ℝ) ≤ Real.sqrt (n : ℝ) := by
  classical
  have hCard : (allNearRootCoreDenominators n).card ≤ ⌊Real.sqrt (n : ℝ)⌋₊ := by
    unfold allNearRootCoreDenominators
    calc
      _ ≤ (Icc 1 ⌊Real.sqrt (n : ℝ)⌋₊).card := card_le_card (filter_subset _ _)
      _ = _ := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  exact (Nat.cast_le.mpr hCard).trans (Nat.floor_le (Real.sqrt_nonneg _))

noncomputable def allNearRootCoreWeight (n : ℕ) : ℕ → ℝ :=
  fun _ => (n : ℝ) ^ (1 / 50 : ℝ) / Real.sqrt (n : ℝ)

noncomputable def allNearRootCoreRadius (n q : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / 50 : ℝ) / ((q : ℝ) * (n : ℝ))

theorem allNearRootCoreWeight_bounds {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    0 ≤ allNearRootCoreWeight n q ∧ allNearRootCoreWeight n q ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hnR)
  unfold allNearRootCoreWeight
  refine ⟨by positivity, (div_le_one hs).mpr ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)

theorem sum_allNearRootCoreWeight_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ q ∈ allNearRootCoreDenominators n, allNearRootCoreWeight n q) ≤
      (n : ℝ) ^ (1 / 50 : ℝ) := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [allNearRootCoreWeight, sum_const, nsmul_eq_mul]
  calc
    _ ≤ Real.sqrt (n : ℝ) * ((n : ℝ) ^ (1 / 50 : ℝ) / Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (allNearRootCoreDenominators_card_le n) (by positivity)
    _ = _ := by field_simp [hs.ne']

theorem allNearRootCore_weighted_radius (n q : ℕ) :
    allNearRootCoreWeight n q / ((q : ℝ) * Real.sqrt (n : ℝ)) =
      allNearRootCoreRadius n q := by
  unfold allNearRootCoreWeight allNearRootCoreRadius
  rw [div_div]
  have h : Real.sqrt (n : ℝ) * ((q : ℝ) * Real.sqrt (n : ℝ)) = (q : ℝ) * (n : ℝ) := by
    calc
      _ = (q : ℝ) * (Real.sqrt (n : ℝ)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [h]

/-- All reduced arcs at the narrow radius, with no sparsity assumption on the
number of denominators. -/
noncomputable def allNearRootCoreArcs (n : ℕ) : Set ℝ :=
  ⋃ q ∈ allNearRootCoreDenominators n,
    ⋃ a ∈ (range q).filter (fun a => a.Coprime q), orbitArc q a (allNearRootCoreRadius n q)

theorem allNearRootCoreArcs_measurable (n : ℕ) : MeasurableSet (allNearRootCoreArcs n) :=
  MeasurableSet.iUnion fun _q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _a => MeasurableSet.iUnion fun _ => measurableSet_Icc

theorem allNearRootCoreArcs_weighted_cover {n : ℕ} {t : ℝ}
    (ht : t ∈ allNearRootCoreArcs n) :
    ∃ q ∈ allNearRootCoreDenominators n, ∃ a : ℕ, a < q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ allNearRootCoreWeight n q / ((q : ℝ) * Real.sqrt (n : ℝ)) := by
  simp only [allNearRootCoreArcs, Set.mem_iUnion, exists_prop, orbitArc, Set.mem_Icc] at ht
  obtain ⟨q, hq, a, ha, hLeft, hRight⟩ := ht
  refine ⟨q, hq, a, mem_range.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2, ?_⟩
  rw [allNearRootCore_weighted_radius]
  exact abs_le.mpr ⟨by linarith only [hLeft], by linarith only [hRight]⟩

/-- The actual frozen spectrum contributes arbitrarily little energy on
the narrow cores of all near-square-root denominators. -/
theorem eventually_frozenMask_all_near_root_cores {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n) ∩ allNearRootCoreArcs n,
        ‖frozenPrimeSpectrum n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_weighted_near_root_true_energy sparseNearRootMangoldtVaughanInput_verified
    hε (by norm_num : (0 : ℝ) ≤ 1) 0, eventually_ge_atTop (1 : ℕ)] with n hBudget hn
  let Q := allNearRootCoreDenominators n
  let D := (Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n) ∩ allNearRootCoreArcs n
  have hD : MeasurableSet D := (measurableSet_Ioc.inter (measurable_primeRowMask n)).inter
    (allNearRootCoreArcs_measurable n)
  have hI : D ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1
  have hLate : D ⊆ latePacketSet (length n) 0 := by
    intro t ht
    have hp := ht.1.2.1.1.2
    have hk : 0 < (length n : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left 1 _)
    have hh := (lt_div_iff₀ hk).mp hp
    simp only [latePacketSet, Set.mem_ofPred_eq, Nat.sub_zero, pow_zero, one_mul]
    linarith only [hh]
  have hLog : 0 ≤ Real.log (1 + Real.log (n : ℝ)) :=
    Real.log_nonneg (by linarith only [Real.log_natCast_nonneg n])
  refine hBudget 0 Q D (allNearRootCoreWeight n) (Nat.zero_le _)
    (by push_cast; linarith only [hLog])
    (fun q _ => allNearRootCoreWeight_bounds hn q) ?_
    (fun q hq => (mem_allNearRootCoreDenominators hn).mp hq) hD hI hLate ?_
  · simpa only [Q, one_mul, pow_zero, mul_one] using sum_allNearRootCoreWeight_le hn
  · exact fun _ ht => allNearRootCoreArcs_weighted_cover ht.2

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_allNearRootCoreWeight_le
#print axioms Goldbach.PrivateResearch.allNearRootCoreArcs_weighted_cover
#print axioms Goldbach.PrivateResearch.eventually_frozenMask_all_near_root_cores
