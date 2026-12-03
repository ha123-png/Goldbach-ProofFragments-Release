import StaticLongFareySelection
import StaticPrimitivePrimePairBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

noncomputable def staticPairRemainder (n : ℕ) : ℝ :=
  staticPrimitiveSignedPrimePairs n (longDenominators n) (selectedNumerators n)

private theorem selectedCenters_valid (n : ℕ) (z : ℕ×ℕ) (hz : z ∈ selectedCenters n) :
    n/enlargedCutoff n < z.1 ∧ z.1 ≤ n ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
  classical
  rcases z with ⟨q,a⟩
  obtain ⟨hq,ha⟩ := mem_selectedCenters.mp hz
  have hr := (mem_filter.mp (mem_filter.mp ha).1)
  exact ⟨(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2,(mem_range.mp hr.1).le,hr.2⟩

/-- All offsets in the selected large-denominator arcs can be removed,
using a fixed enlarged packet and a fixed inner exclusion at the centers. -/
theorem eventually_mask_energy_le_static_selected {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        staticPrimitiveSelectedEnergy n (longDenominators n) (selectedNumerators n) +
          ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_long_uncovered_energy_le (half_pos hε),
    eventually_longCovered_has_selected_center,
    eventually_frozen_large_dirichlet_centers_variation_le (half_pos hε)] with n hSmall hCover hVar
  let D := Set.Ioc (0:ℝ) 1 ∩ mask n
  let W := longCovered n
  let Z := selectedCenters n
  let V := fun t => ‖frozenCubePrimeLogSeries n t‖^2
  let C (z : ℕ×ℕ) := staticDirichletWidth n z.1 * V ((z.2:ℝ)/z.1)
  let R (z : ℕ×ℕ) := ∫ t in dirichletCell n z, |V t - V ((z.2:ℝ)/z.1)|
  have hD : MeasurableSet D := measurableSet_Ioc.inter (measurable_mask n)
  have hW : MeasurableSet W := hD.inter (measurable_reducedRowCover ..)
  have hWD : W ⊆ D := Set.inter_subset_left
  have hDI : D ⊆ Set.Ioc 0 1 := Set.inter_subset_left
  have hc : Continuous V := by
    dsimp only [V]
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hI : IntegrableOn V D volume := (hc.intervalIntegrable 0 1).1.mono_set hDI
  have hSplit := setIntegral_sdiff hW hI hWD
  have hCS : ∑ z ∈ Z, C z = staticPrimitiveSelectedEnergy n (longDenominators n) (selectedNumerators n) := by
    rw [selectedCenters_sum,staticPrimitiveSelectedEnergy]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
  have hR : ∑ z ∈ Z, R z ≤ (ε/2)*n/(1+Real.log n)^2 := hVar Z (selectedCenters_valid n)
  have hSum : (∫ t in W, V t) ≤ (∑ z ∈ Z, C z)+(∑ z ∈ Z, R z) := by
    apply (frozen_energy_le_cell_sum n Z W hW (hWD.trans hDI) hCover).trans
    rw [←sum_add_distrib]
    apply sum_le_sum
    rintro ⟨q,a⟩ _
    exact dirichletCell_integralEnergy_le_center_add_variation n q a
  rw [hCS] at hSum
  change (∫ t in D \ W,V t) ≤ (ε/2)*n/(1+Real.log n)^2 at hSmall
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator (measurable_mask n)]
  change (∫ t in D,V t) ≤ _
  have hBoth := add_le_add hSmall (hSum.trans (add_le_add le_rfl hR))
  calc
    _ = (∫ t in D \ W,V t) + ∫ t in W,V t := by rw [hSplit]; ring
    _ ≤ _ := hBoth
    _ = _ := by ring

/-- A finite signed sum of genuine ordered prime pairs bounds the full
leased integral, with no distributional hypothesis. -/
theorem eventually_mask_energy_le_static_prime_pairs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        staticPairRemainder n + ε*n/(1+Real.log n)^2 := by
  classical
  filter_upwards [eventually_mask_energy_le_static_selected (half_pos hε),
    eventually_long_staticPrimitiveSelectedEnergy_le_signedPairs_add (half_pos hε),
    eventually_selectedNumerators_density] with n hSel hSigned hDen
  have h := hSigned (selectedNumerators n) (fun _ _ => filter_subset ..) hDen
  exact hSel.trans ((add_le_add h le_rfl).trans_eq (by unfold staticPairRemainder; ring))

theorem frozenTargetOfStaticPrimePairs {ε : ℝ} (hε : 0 < ε)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n=6*k) →
      staticPairRemainder n ≤ (n:ℝ)/2304-ε*n/(1+Real.log n)^2) : leasedStatement := by
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_static_prime_pairs hε,hRows] with n h h'
  intro he h6
  linarith only [h,h' he h6]

/-- A fixed linear saving in the finite prime-pair sum absorbs all the
vanishing geometric and whole-row costs of the frozen reduction. -/
theorem frozenTargetOfStaticPrimePairMargin {c : ℝ} (hc : c < 1/2304)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n=6*k) →
      staticPairRemainder n ≤ c*n) : leasedStatement := by
  let ε : ℝ := 1/2304-c
  have hε : 0 < ε := sub_pos.mpr hc
  apply frozenTargetOfStaticPrimePairs hε
  filter_upwards [hRows,eventually_ge_atTop (1:ℕ)] with n h hn
  intro he h6
  have hLog := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n)
  have hL : (1:ℝ) ≤ (1+Real.log n)^2 := by nlinarith [sq_nonneg (Real.log n)]
  have hErr : ε*n/(1+Real.log n)^2 ≤ ε*n :=
    div_le_self (mul_nonneg hε.le (Nat.cast_nonneg n)) hL
  dsimp only [ε] at hErr ⊢
  linarith only [h he h6,hErr]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_static_selected
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_static_prime_pairs
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfStaticPrimePairs
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfStaticPrimePairMargin
