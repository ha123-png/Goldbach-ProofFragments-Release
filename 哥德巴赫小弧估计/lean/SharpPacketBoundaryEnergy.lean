import SharpPacketBoundary
import StaticLongConductorBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (packet length)

def boundaryNeighborhood (J : Finset ℝ) (r : ℝ) : Set ℝ :=
  ⋃ b ∈ J, Set.Icc (b-r) (b+r)

theorem measurable_boundaryNeighborhood (J : Finset ℝ) (r : ℝ) :
    MeasurableSet (boundaryNeighborhood J r) :=
  Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc)

theorem frozen_norm_le_theta (n : ℕ) (t : ℝ) :
    ‖frozenCubePrimeLogSeries n t‖ ≤ Real.log 4*n := by
  rw [frozenCubePrimeLogSeries_eq_retained,residualPolynomial_eq_sum]
  apply (norm_sum_le ..).trans
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  obtain ⟨hr,hp',_⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hr),hp'⟩

theorem frozen_boundary_energy_le (n : ℕ) (J : Finset ℝ) {r : ℝ} (hr : 0 ≤ r)
    (E : Set ℝ) (hE : MeasurableSet E) (hI : E ⊆ Set.Icc 0 1)
    (hSub : E ⊆ boundaryNeighborhood J r) :
    (∫ t in E, ‖frozenCubePrimeLogSeries n t‖^2) ≤
      ((J.card:ℝ)*(2*r))*(Real.log 4*n)^2 := by
  have hVol : volume.real E ≤ (J.card:ℝ)*(2*r) := by
    apply (measureReal_mono hSub (measure_biUnion_lt_top J.finite_toSet
      (fun _ _ => measure_Icc_lt_top)).ne).trans
    apply (measureReal_biUnion_finset_le J (fun b => Set.Icc (b-r) (b+r))).trans
    simp [show ∀ b : ℝ, b+r-(b-r)=2*r from fun b => by ring,
      max_eq_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr)]
  have hV : Continuous (fun t => ‖frozenCubePrimeLogSeries n t‖^2) := by
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  calc
    _ ≤ ∫ _t in E, (Real.log 4*n)^2 := by
      apply setIntegral_mono_on (hV.integrableOn_Icc.mono_set hI)
        (continuous_const.integrableOn_Icc.mono_set hI) hE
      intro t _
      exact pow_le_pow_left₀ (norm_nonneg _) (frozen_norm_le_theta n t) _
    _ ≤ _ := by rw [setIntegral_const,smul_eq_mul]; exact mul_le_mul_of_nonneg_right hVol (sq_nonneg _)

/-- The power-width neighborhoods containing all crossed strict half-height
levels of the true packet have negligible actual prime energy. -/
theorem eventually_frozen_packet_boundary_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc 0 1 →
      E ⊆ boundaryNeighborhood (packetBoundary (length n)) ((n:ℝ)^(-(7/4):ℝ)) →
      (∫ t in E, ‖frozenCubePrimeLogSeries n t‖^2) ≤ ε*n/(1+Real.log n)^2 := by
  have hK : 0 < 4*(Real.log 4)^2 := by positivity
  filter_upwards [eventually_ge_atTop (4:ℕ),
    eventually_const_rpow_le_log_budget (K:=4*(Real.log 4)^2) (β:=3/4) hK (by norm_num) hε]
    with n hn hPay
  intro E hE hI hSub
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  let r := (n:ℝ)^(-(7/4):ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg hnR.le _
  have hCard : ((packetBoundary (length n)).card:ℝ) ≤ 2*(n:ℝ)^(1/2:ℝ) := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr (packetBoundary_card (length n))
    push_cast at hh
    apply hh.trans
    rw [← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (packet_length_bounds hn).1) (by norm_num)
  apply (frozen_boundary_energy_le n _ hr E hE hI hSub).trans
  apply le_trans _ hPay
  calc
    _ ≤ (2*(n:ℝ)^(1/2:ℝ)*(2*r))*(Real.log 4*n)^2 := by gcongr
    _ = 4*(Real.log 4)^2*(((n:ℝ)^(1/2:ℝ)*r)*(n:ℝ)^2) := by ring
    _ = _ := by
      dsimp only [r]
      rw [← Real.rpow_add hnR, ← Real.rpow_natCast (n:ℝ) 2, ← Real.rpow_add hnR]
      norm_num

/-- Every large-denominator cell is narrower than the width used in the
preceding true-energy estimate. -/
theorem eventually_longCell_radius_le :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ longDenominators n,
      1/(((n:ℝ)+1)*q) ≤ (n:ℝ)^(-(7/4):ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_longDenominators_ge_rpow] with n hn hQ
  intro q hq
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnR := zero_lt_one.trans_le hn1
  have hq' := (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3/4:ℝ) ≤ 99/100)).trans (hQ q hq)
  rw [Real.rpow_neg hnR.le, ← one_div]
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnR _)
  calc
    _ = (n:ℝ)*(n:ℝ)^(3/4:ℝ) := by
      rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add hnR,Real.rpow_one]
    _ ≤ _ := mul_le_mul (by linarith) hq' (Real.rpow_nonneg hnR.le _) (by positivity)

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_frozen_packet_boundary_energy_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_longCell_radius_le
