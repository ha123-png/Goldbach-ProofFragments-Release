import FrozenFareyTarget
import FrozenMiddleDirichletBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

/-- P is the numerator of the second excluded arc radius in the literal task. -/
def enlargedCutoff (n : ℕ) : ℕ := (Nat.log 2 (n+2))^4

noncomputable def longDenominators (n : ℕ) : Finset ℕ := Ioc (n/enlargedCutoff n) n

noncomputable def longCovered (n : ℕ) : Set ℝ :=
  (Set.Ioc 0 1 ∩ mask n) ∩ reducedRowCover n (longDenominators n)

noncomputable def longSignedPrimePairs (n : ℕ) : ℝ :=
  ∑ q ∈ longDenominators n, frozenDirichletPairIntegral n n q (longCovered n)

private theorem enlargedCutoff_eq (n : ℕ) : enlargedCutoff n = (cutoff n)^2 := by
  simp only [enlargedCutoff,cutoff,←pow_mul]

private theorem enlargedCutoff_pos (n : ℕ) : 0 < enlargedCutoff n := by
  have h : 1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by simp)
  exact pow_pos h _

private theorem eventually_enlargedCutoff_le_rpow :
    ∀ᶠ n : ℕ in atTop, (enlargedCutoff n:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_logScale_le_rpow (ε:=1/8) (a:=1/4) (by norm_num) (by norm_num)]
    with n hn hL
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have htwo : (2:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpow : (2:ℝ)^(Nat.log 2 (n+2)) ≤ (n:ℝ)+2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h' := Real.log_le_log (by positivity : 0 < (n:ℝ)+2)
    (show (n:ℝ)+2 ≤ 2*n by linarith only [htwo])
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne'] at h'
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) htwo
  have hlb : (1/2:ℝ) ≤ Real.log 2 :=
    by linarith only [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  have hh := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2)))
  have hUp : (Nat.log 2 (n+2):ℝ) ≤ (n:ℝ)^(1/8:ℝ) := by linarith only [hh,hlog,h',h2,hL]
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hUp 4
  rw [← Real.rpow_mul_natCast hx.le] at h4
  unfold enlargedCutoff
  push_cast
  convert h4 using 1
  norm_num

theorem eventually_long_denominators_large :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ longDenominators n, 2 ≤ q ∧ q ≤ n ∧
      (n:ℝ)^(13/50:ℝ) ≤ q := by
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_enlargedCutoff_le_rpow] with n hn hP
  intro q hq
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hq
  have hxn : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hx := zero_lt_one.trans hxn
  have hSq : (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/2:ℝ) = n := by rw [← Real.rpow_add hx]; norm_num
  have hqmul : (n:ℝ) < q*(enlargedCutoff n:ℝ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (enlargedCutoff_pos n)).mp hl
  have h1 : (n:ℝ)^(1/2:ℝ) < q := by
    apply lt_of_mul_lt_mul_right (a:=(n:ℝ)^(1/2:ℝ))
    rw [hSq]
    exact hqmul.trans_le (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg q))
    positivity
  have hq1 := (Real.one_lt_rpow hxn (by norm_num : (0:ℝ)<1/2)).trans h1
  exact ⟨by exact_mod_cast hq1, hu, (Real.rpow_le_rpow_of_exponent_le hxn.le (by norm_num)).trans h1.le⟩

private theorem thin_radius_le_excluded {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    1/(((n:ℝ)+1)*q) ≤ ((cutoff n:ℝ)^2)/((q:ℝ)*n) := by
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hy : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hP : (1:ℝ) ≤ (cutoff n:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ (cutoff n)^2 by rw [←enlargedCutoff_eq]; exact enlargedCutoff_pos n)
  calc
    _ ≤ 1/((q:ℝ)*n) := one_div_le_one_div_of_le (mul_pos hy hx) (by nlinarith only [hy.le])
    _ ≤ _ := div_le_div_of_nonneg_right hP (mul_nonneg hy.le hx.le)

theorem long_uncovered_has_middle_cell {n : ℕ} (hn : 0 < n)
    (hG : ∀ q ∈ longDenominators n, 2 ≤ q) {t : ℝ}
    (ht : t ∈ (Set.Ioc (0:ℝ) 1 ∩ mask n) \ longCovered n) :
    ∃ z ∈ completeReducedRows (Ioc (enlargedCutoff n) (n/enlargedCutoff n)), t ∈ dirichletCell n z := by
  have hu : t ∉ reducedRowCover n (longDenominators n) := fun h => ht.2 ⟨ht.1,h⟩
  obtain ⟨q,a,hOut,hApprox⟩ := uncovered_has_complementary_denominator hn _ hG
    (Set.Ioc_subset_Icc_self ht.1.1) hu
  obtain ⟨hq,hqn,ha,hcop,hDist⟩ := mem_dirichletArcCandidates.mp hApprox
  have hPq : enlargedCutoff n < q := by
    by_contra! hsmall
    exact ht.1.2.1.2 ⟨q,a,hq,(enlargedCutoff_eq n) ▸ hsmall,ha,hcop,
      hDist.trans (thin_radius_le_excluded hn hq)⟩
  have hqY : q ≤ n/enlargedCutoff n := le_of_not_gt (fun h => hOut (mem_Ioc.mpr ⟨h,hqn⟩))
  have hstrict : a < q := by
    by_contra! he
    have h' := ha.antisymm he
    subst a
    simp at hcop
    have := enlargedCutoff_pos n
    omega
  exact ⟨(q,a),mem_completeReducedRows.mpr ⟨mem_Ioc.mpr ⟨hPq,hqY⟩,hstrict,hcop⟩,hDist⟩

theorem frozen_energy_le_cell_sum (n : ℕ) (Z : Finset (ℕ×ℕ)) (E : Set ℝ)
    (hE : MeasurableSet E) (hEunit : E ⊆ Set.Ioc 0 1)
    (hCover : ∀ t ∈ E, ∃ z ∈ Z, t ∈ dirichletCell n z) :
    (∫ t in E, ‖frozenCubePrimeLogSeries n t‖^2) ≤
      ∑ z ∈ Z, ∫ t in dirichletCell n z, ‖frozenCubePrimeLogSeries n t‖^2 := by
  let V := fun t => ‖frozenCubePrimeLogSeries n t‖^2
  have hv : Continuous V := by
    dsimp only [V]
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hV : IntegrableOn V (Set.Ioc (0:ℝ) 1) volume := (hv.intervalIntegrable 0 1).1
  have hnon (t : ℝ) : 0 ≤ V t := sq_nonneg _
  have hsum (z : ℕ×ℕ) (_hz : z ∈ Z) :
      (∫ t in Set.Ioc (0:ℝ) 1 ∩ dirichletCell n z, E.indicator V t) ≤
        (∫ t in dirichletCell n z, V t) := by
    rw [setIntegral_indicator hE]
    have hg : dirichletCell n z = Set.Icc ((z.2:ℝ)/z.1-1/(((n:ℝ)+1)*z.1))
        ((z.2:ℝ)/z.1+1/(((n:ℝ)+1)*z.1)) := by
      ext t
      change |t-(z.2:ℝ)/z.1| ≤ _ ↔ _ ≤ t ∧ t ≤ _
      rw [abs_le]
      constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith only [hl,hr]
    apply setIntegral_mono_set (by rw [hg]; exact hv.integrableOn_Icc)
      (Filter.Eventually.of_forall hnon)
    exact Filter.Eventually.of_forall (fun _ ht => ht.1.2)
  exact (covered_integral_le_dirichletCells n Z hE hEunit hnon hV hCover).trans (sum_le_sum hsum)

theorem long_uncovered_energy_le_middle_sum (n : ℕ) (hn : 0 < n)
    (hG : ∀ q ∈ longDenominators n, 2 ≤ q) :
    (∫ t in (Set.Ioc (0:ℝ) 1 ∩ mask n) \ longCovered n, ‖frozenCubePrimeLogSeries n t‖^2) ≤
      ∑ z ∈ completeReducedRows (Ioc (enlargedCutoff n) (n/enlargedCutoff n)),
        ∫ t in dirichletCell n z, ‖frozenCubePrimeLogSeries n t‖^2 := by
  have hD : MeasurableSet (Set.Ioc (0:ℝ) 1 ∩ mask n) := measurableSet_Ioc.inter (measurable_mask n)
  exact frozen_energy_le_cell_sum n _ _ (hD.diff (hD.inter (measurable_reducedRowCover ..)))
    (Set.sdiff_subset.trans Set.inter_subset_left) (fun _ ht => long_uncovered_has_middle_cell hn hG ht)

theorem eventually_long_uncovered_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (Set.Ioc (0:ℝ) 1 ∩ mask n) \ longCovered n, ‖frozenCubePrimeLogSeries n t‖^2) ≤
        ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_frozen_middle_dirichlet_cells_energy_le hε,
    eventually_long_denominators_large,eventually_ge_atTop (1:ℕ)] with n hmid hG hn
  apply (long_uncovered_energy_le_middle_sum n hn (fun q hq => (hG q hq).1)).trans
  apply hmid
  rintro ⟨q,a⟩ hz
  obtain ⟨hq,ha,hc⟩ := mem_completeReducedRows.mp hz
  exact ⟨(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2,ha.le,hc⟩

/-- Global mask upper bound from a middle-denominator energy budget. The sole
remaining term is an explicit signed sum on moduli greater than n/P. -/
theorem eventually_mask_energy_le_long_signed_pairs_of_middle {ε : ℝ} (hε : 0 < ε)
    (hMiddle : ∀ᶠ n : ℕ in atTop, ∀ Z : Finset (ℕ×ℕ),
      (∀ z ∈ Z, enlargedCutoff n < z.1 ∧ z.1 ≤ n/enlargedCutoff n ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1) →
      (∑ z ∈ Z, ∫ t in dirichletCell n z, ‖frozenCubePrimeLogSeries n t‖^2) ≤
        (ε/2)*n/(1+Real.log n)^2) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        longSignedPrimePairs n + ε*n/(1+Real.log n)^2 := by
  classical
  filter_upwards [hMiddle,eventually_long_denominators_large,
    eventually_frozen_integral_le_uncovered_add_signed_pairs (half_pos hε),
    eventually_ge_atTop (1:ℕ)] with n hBudget hG hBig hn
  let D := Set.Ioc (0:ℝ) 1 ∩ mask n
  let E := D \ longCovered n
  let Z := completeReducedRows (Ioc (enlargedCutoff n) (n/enlargedCutoff n))
  let V := fun t => ‖frozenCubePrimeLogSeries n t‖^2
  have hD : MeasurableSet D := measurableSet_Ioc.inter (measurable_mask n)
  have hDunit : D ⊆ Set.Ioc 0 1 := Set.inter_subset_left
  have hGoods (z : ℕ×ℕ) (hz : z ∈ Z) :
      enlargedCutoff n < z.1 ∧ z.1 ≤ n/enlargedCutoff n ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
    rcases z with ⟨q,a⟩
    obtain ⟨hq,ha,hac⟩ := mem_completeReducedRows.mp hz
    exact ⟨(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2,ha.le,hac⟩
  have hSm := (long_uncovered_energy_le_middle_sum n hn (fun q hq => (hG q hq).1)).trans
    (hBudget Z hGoods)
  change (∫ t in E, V t) ≤ (ε/2)*n/(1+Real.log n)^2 at hSm
  have hHalf (t : ℝ) (ht : t ∈ D) : (length n:ℝ)/2 < packet (length n) t := by
    have hk : 0 < (length n:ℝ) := by exact_mod_cast (show 0 < length n by unfold length; omega)
    linarith only [(lt_div_iff₀ hk).mp ht.2.1.1.2]
  have hLg := hBig n (longDenominators n) D hD hDunit hHalf (fun q hq =>
    ⟨(hG q hq).1,(hG q hq).2.1,(hG q hq).2.1,Or.inl (hG q hq).2.2⟩)
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator (measurable_mask n)]
  change (∫ t in D, V t) ≤ longSignedPrimePairs n + ε*n/(1+Real.log n)^2
  change (∫ t in D, V t) ≤ (∫ t in E, V t) + longSignedPrimePairs n + (ε/2)*n/(1+Real.log n)^2 at hLg
  refine hLg.trans ((add_le_add (add_le_add hSm le_rfl) le_rfl).trans_eq ?_)
  ring

/-- All smaller denominator contributions have been paid unconditionally. -/
theorem eventually_mask_energy_le_long_signed_pairs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        longSignedPrimePairs n + ε*n/(1+Real.log n)^2 :=
  eventually_mask_energy_le_long_signed_pairs_of_middle hε
    (eventually_frozen_middle_dirichlet_cells_energy_le (half_pos hε))

theorem frozenTargetOfLongSignedPrimePairs {ε : ℝ} (hε : 0 < ε)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6*k) →
      longSignedPrimePairs n ≤ (n:ℝ)/2304-ε*n/(1+Real.log n)^2) : leasedStatement := by
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_long_signed_pairs hε,hRows] with n h h'
  intro he h6
  linarith only [h,h' he h6]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_long_denominators_large
#print axioms Goldbach.PrivateResearch.FrozenFarey.long_uncovered_has_middle_cell
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_long_signed_pairs_of_middle
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_long_signed_pairs
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfLongSignedPrimePairs
