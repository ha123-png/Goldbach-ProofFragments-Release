import PrimitiveRowReference
import CubePrefixPrimeEnergy
import FejerTriangularModelBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

theorem covered_integral_le_dirichletCells (M : ℕ) (Z : Finset (ℕ × ℕ)) {E D : Set ℝ}
    (hD : MeasurableSet D) (hDE : D ⊆ E) {V : ℝ → ℝ} (hV0 : ∀ t, 0 ≤ V t)
    (hV : IntegrableOn V E volume) (hCover : ∀ t ∈ D, ∃ z ∈ Z, t ∈ dirichletCell M z) :
    (∫ t in D, V t) ≤ ∑ z ∈ Z, ∫ t in E ∩ dirichletCell M z, D.indicator V t := by
  classical
  let F (z : ℕ × ℕ) := (dirichletCell M z).indicator (D.indicator V)
  have hi (z : ℕ × ℕ) : IntegrableOn (F z) E volume := (hV.indicator hD).indicator (measurable_dirichletCell M z)
  have hpos (z : ℕ × ℕ) (t : ℝ) : 0 ≤ F z t :=
    Set.indicator_nonneg (fun x _ => Set.indicator_nonneg (fun y _ => hV0 y) x) t
  have hPt (t : ℝ) : D.indicator V t ≤ ∑ z ∈ Z, F z t := by
    by_cases ht : t ∈ D
    · obtain ⟨z,hz,hcell⟩ := hCover t ht
      have hh := single_le_sum (f:=fun b => F b t) (fun b _ => hpos b t) hz
      simpa only [F,Set.indicator_of_mem hcell] using hh
    · rw [Set.indicator_of_notMem ht]
      exact sum_nonneg (fun z _ => hpos z t)
  have hLeft : (∫ t in D, V t) = ∫ t in E, D.indicator V t := by
    rw [setIntegral_indicator hD,Set.inter_eq_right.mpr hDE]
  have hRight (z : ℕ × ℕ) : (∫ t in E ∩ dirichletCell M z, D.indicator V t) =
      ∫ t in E, F z t := (setIntegral_indicator (measurable_dirichletCell M z)).symm
  rw [hLeft]
  simp_rw [hRight]
  rw [← integral_finsetSum Z (fun z _ => hi z)]
  exact integral_mono (hV.indicator hD) (integrable_finsetSum _ (fun z _ => hi z)) hPt

theorem frozenCubePrimeLogSeries_energy_le (n : ℕ) :
    (∫ t in Set.Ioc (0:ℝ) 1, ‖frozenCubePrimeLogSeries n t‖^2) ≤ ((n:ℝ)+1)*(Real.log n)^2 := by
  let c (k : ℕ) : ℂ := ((fullPrimeLog k - (if k^3 ≤ n then fullPrimeLog k else 0):ℝ):ℂ)
  have hParseval : (∫ t in Set.Ioc (0:ℝ) 1, ‖frozenCubePrimeLogSeries n t‖^2) =
      ∑ k ∈ range (n+1), ‖c k‖^2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    exact sharp_polynomial_parseval n c
  have hTerm (k : ℕ) (hk : k ∈ range (n+1)) : ‖c k‖^2 ≤ (Real.log n)^2 := by
    by_cases hcut : k^3 ≤ n
    · simp [c,hcut,sq_nonneg]
    · by_cases hp : k.Prime
      · simp only [c,hcut,ite_false,sub_zero,fullPrimeLog,hp,ite_true,Complex.norm_real,
          Real.norm_eq_abs,sq_abs]
        apply pow_le_pow_left₀ (Real.log_natCast_nonneg k) _ 2
        exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk)))
      · simp [c,hcut,fullPrimeLog,hp,sq_nonneg]
  rw [hParseval]
  exact (sum_le_sum hTerm).trans_eq (by simp)

private theorem eventually_frozen_primitive_reference_cost_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2*(n:ℝ)^(-(1/100000):ℝ))*(((n:ℝ)+1)*(Real.log n)^2) ≤
      ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_logScale_le_rpow (ε:=1/400000) (a:=1) (by norm_num) zero_lt_one,
    eventually_const_rpow_le_log_budget (K:=4) (β:=1-1/200000) (by norm_num) (by norm_num) hε]
    with n hn hL hPay
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog : Real.log n ≤ (n:ℝ)^(1/400000:ℝ) := by linarith only [hL]
  have hlog2 := pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog 2
  rw [← Real.rpow_mul_natCast hx.le] at hlog2
  have hsum : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith only [hx1]
  calc
    _ ≤ (2*(n:ℝ)^(-(1/100000):ℝ)) * ((2*n) * (n:ℝ)^((1/400000:ℝ)*(2:ℕ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsum hlog2 (sq_nonneg _) (by positivity)) (by positivity)
    _ = 4 * (n:ℝ)^(1-1/200000:ℝ) := by
      calc
        _ = 4 * ((n:ℝ)^(-(1/100000):ℝ) * (n:ℝ)^((1/400000:ℝ)*(2:ℕ)) * (n:ℝ)^(1:ℝ)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by
          repeat rw [← Real.rpow_add hx]
          norm_num
    _ ≤ _ := hPay

/-- On any part of the frozen half packet covered by primitive Dirichlet
cells in the stated range, the true energy is controlled by the signed
excess over the primitive row average with a negligible uniform error. -/
theorem eventually_frozen_primitive_covariance_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (Z : Finset (ℕ × ℕ)) (D : Set ℝ),
      MeasurableSet D → D ⊆ Set.Ioc 0 1 → (∀ t ∈ D, (length n:ℝ)/2 < packet (length n) t) →
      (∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 ∧
        (n:ℝ)^(13/50:ℝ) ≤ z.1 ∧ (z.1:ℝ) ≤ n) →
      (∀ t ∈ D, ∃ z ∈ Z, t ∈ dirichletCell M z) →
      let V := fun t => ‖frozenCubePrimeLogSeries n t‖^2
      (∫ t in D, V t) ≤
        (∑ z ∈ Z, ∫ t in Set.Ioc (0:ℝ) 1 ∩ dirichletCell M z,
          D.indicator V t - primitiveSelectionRatio D z.1 (t-(z.2:ℝ)/z.1)*V t)
        + ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_primitive_selected_energy_le_covariance,
    eventually_frozen_primitive_reference_cost_le hε] with n hSel hCost
  intro M Z D hD hI hHalf hZ hCover V
  have hc : Continuous V := by
    dsimp only [V]
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hV : IntegrableOn V (Set.Ioc (0:ℝ) 1) volume := (hc.intervalIntegrable 0 1).1
  have h0 (t : ℝ) : 0 ≤ V t := sq_nonneg _
  refine (covered_integral_le_dirichletCells M Z hD hI h0 hV hCover).trans
    ((hSel M Z _ D V hD hHalf hZ h0 hV).trans (add_le_add le_rfl ?_))
  exact (mul_le_mul_of_nonneg_left (frozenCubePrimeLogSeries_energy_le n) (by positivity)).trans hCost

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenCubePrimeLogSeries_energy_le
#print axioms Goldbach.PrivateResearch.eventually_frozen_primitive_covariance_bound
