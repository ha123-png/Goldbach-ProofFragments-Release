import PrimitiveFiberDensity
import FrozenPrimitiveReference

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- Möbius inversion of the selected fiber ratios, at a specified conductor. -/
noncomputable def primitiveConductorSelectionWeight {q : ℕ} [NeZero q]
    (c : ℕ) (hc : c ∣ q) (D : Set ℝ) (β : ℝ) (a : (ZMod q)ˣ) : ℝ :=
  ∑ s ∈ c.divisors.attach,
    letI : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
    let hs := (Nat.dvd_of_mem_divisors s.property).trans hc
    (μ (c / s.val) : ℝ) * primitiveFiberSelectionRatio hs D β (ZMod.unitsMap hs a)

/-- The selected nonprincipal conductor weight up to the short conductor cutoff. -/
noncomputable def primitiveLowConductorSelectionWeight (n : ℕ) (D : Set ℝ)
    (q a : ℕ) (β : ℝ) : ℝ := by
  classical
  exact if hq : 0 < q then
    if ha : a.Coprime q then
      letI : NeZero q := ⟨hq.ne'⟩
      ∑ c ∈ (q.divisors.filter (fun c : ℕ => 1 < c ∧ (c : ℝ) ≤ (n : ℝ) ^ (23 / 100 : ℝ))).attach,
        primitiveConductorSelectionWeight c.val (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1)
          D β (ZMod.unitOfCoprime a ha)
    else 0
  else 0

theorem primitiveConductorSelectionWeight_measurable {q : ℕ} [NeZero q]
    (c : ℕ) (hc : c ∣ q) {D : Set ℝ} (hD : MeasurableSet D) (a : (ZMod q)ˣ) :
    Measurable (fun β => primitiveConductorSelectionWeight c hc D β a) := by
  classical
  unfold primitiveConductorSelectionWeight
  apply Finset.measurable_sum
  intro s _
  let : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
  exact measurable_const.mul (primitiveFiberSelectionRatio_measurable _ hD _)

theorem primitiveLowConductorSelectionWeight_measurable (n : ℕ) {D : Set ℝ}
    (hD : MeasurableSet D) (q a : ℕ) :
    Measurable (primitiveLowConductorSelectionWeight n D q a) := by
  classical
  change Measurable (fun β => primitiveLowConductorSelectionWeight n D q a β)
  by_cases hq : 0 < q
  · by_cases ha : a.Coprime q
    · let : NeZero q := ⟨hq.ne'⟩
      simp only [primitiveLowConductorSelectionWeight, dite_eq_left hq, dite_eq_left ha]
      exact Finset.measurable_sum _ (fun c _ => primitiveConductorSelectionWeight_measurable _ _ hD _)
    · simp only [primitiveLowConductorSelectionWeight, dite_eq_left hq, dite_eq_right ha]
      exact measurable_const
  · simp only [primitiveLowConductorSelectionWeight, dite_eq_right hq]
    exact measurable_const

/-- The Möbius losses in all short nonprincipal conductors still leave
a uniform power saving on each primitive numerator. -/
theorem eventually_primitiveLowConductorSelectionWeight_abs_le :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ), (∀ t ∈ D, (length n : ℝ) / 2 < packet (length n) t) →
      ∀ (q a : ℕ), (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ) → q ≤ n →
      ∀ β : ℝ, |primitiveLowConductorSelectionWeight n D q a β| ≤
        (n : ℝ) ^ (-(1 / 160000) : ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_primitiveFiberSelectionRatio_le,
    eventually_divisorCard_le_ambient_rpow (κ := 1 / 800000) (by norm_num)]
    with n hn hFiber hTau
  intro D hD q a hlo hqn β
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hnR _).trans_le hlo)
  by_cases ha : a.Coprime q
  · let : NeZero q := ⟨hq.ne'⟩
    let C := q.divisors.filter (fun c : ℕ => 1 < c ∧ (c : ℝ) ≤ (n : ℝ) ^ (23 / 100 : ℝ))
    let τ := (n : ℝ) ^ (1 / 800000 : ℝ)
    let η := (n : ℝ) ^ (-(7 / 800000) : ℝ)
    have hη : 0 ≤ η := by dsimp [η]; positivity
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    have hCount : (C.card : ℝ) ≤ τ :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (hTau q hq hqn)
    have hOne (c : {c // c ∈ C}) :
        |primitiveConductorSelectionWeight c.val
          (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) D β
          (ZMod.unitOfCoprime a ha)| ≤ τ * η := by
      have hcq := Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1
      have hcBound : (c.val : ℝ) ≤ (n : ℝ) ^ (23 / 100 : ℝ) := (mem_filter.mp c.property).2.2
      have hcPos : 0 < c.val := (lt_trans zero_lt_one (mem_filter.mp c.property).2.1)
      have hDivCard : (c.val.divisors.card : ℝ) ≤ τ := hTau c.val hcPos ((Nat.le_of_dvd hq hcq).trans hqn)
      unfold primitiveConductorSelectionWeight
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _s ∈ c.val.divisors.attach, η := by
          apply sum_le_sum
          intro s _
          have hsPos := Nat.pos_of_mem_divisors s.property
          let : NeZero s.val := ⟨hsPos.ne'⟩
          have hsc := Nat.dvd_of_mem_divisors s.property
          have hs := hsc.trans hcq
          have hsR : 0 < (s.val : ℝ) := Nat.cast_pos.mpr hsPos
          have hScaled : (n : ℝ) ^ (13 / 50 : ℝ) ≤ ((q / s.val : ℕ) : ℝ) := by
            apply (mul_le_mul_iff_of_pos_left hsR).mp
            calc
              _ ≤ (n : ℝ) ^ (23 / 100 : ℝ) * (n : ℝ) ^ (13 / 50 : ℝ) :=
                mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.le_of_dvd hcPos hsc)).trans hcBound) (by positivity)
              _ = (n : ℝ) ^ (49 / 100 : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
              _ ≤ (q : ℝ) := hlo
              _ = _ := by exact_mod_cast (Nat.mul_div_cancel' hs).symm
          have hb := hFiber q s.val hs hqn hScaled D hD β (ZMod.unitsMap hs (ZMod.unitOfCoprime a ha))
          have hpos := primitiveFiberSelectionRatio_nonneg hs D β (ZMod.unitsMap hs (ZMod.unitOfCoprime a ha))
          have hμ : |(μ (c.val / s.val) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c.val / s.val)
          change |(μ (c.val / s.val) : ℝ) *
            primitiveFiberSelectionRatio hs D β (ZMod.unitsMap hs (ZMod.unitOfCoprime a ha))| ≤ η
          rw [abs_mul, abs_of_nonneg hpos]
          exact (mul_le_mul hμ hb hpos zero_le_one).trans_eq (one_mul _)
        _ = (c.val.divisors.card : ℝ) * η := by rw [sum_const, card_attach, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hDivCard hη
    change |primitiveLowConductorSelectionWeight n D q a β| ≤ _
    simp only [primitiveLowConductorSelectionWeight, dite_eq_left hq, dite_eq_left ha]
    calc
      _ ≤ ∑ c ∈ C.attach, |primitiveConductorSelectionWeight c.val
          (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) D β (ZMod.unitOfCoprime a ha)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ C.attach, τ * η := sum_le_sum fun c _ => hOne c
      _ = (C.card : ℝ) * (τ * η) := by rw [sum_const, card_attach, nsmul_eq_mul]
      _ ≤ τ * (τ * η) := mul_le_mul_of_nonneg_right hCount (mul_nonneg hτ hη)
      _ = _ := by
        dsimp [τ, η]
        rw [← Real.rpow_add hnR, ← Real.rpow_add hnR]
        norm_num
  · simp only [primitiveLowConductorSelectionWeight, dite_eq_left hq, dite_eq_right ha, abs_zero]
    positivity

private theorem eventually_frozen_primitive_low_conductor_cost_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 * (n : ℝ) ^ (-(1 / 160000) : ℝ)) *
      (((n : ℝ) + 1) * (Real.log n) ^ 2) ≤ ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := 1 / 1600000) (a := 1) (by norm_num) zero_lt_one,
    eventually_const_rpow_le_log_budget (K := 4) (β := 1 - 1 / 200000) (by norm_num) (by norm_num) hε]
    with n hn hL hPay
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 1600000 : ℝ) := by linarith only [hL]
  have hlog2 := pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog 2
  rw [← Real.rpow_mul_natCast hnR.le] at hlog2
  have hsum : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith only [hn₁]
  calc
    _ ≤ (2 * (n : ℝ) ^ (-(1 / 160000) : ℝ)) *
        ((2 * n) * (n : ℝ) ^ ((1 / 1600000 : ℝ) * (2 : ℕ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsum hlog2 (sq_nonneg _) (by positivity)) (by positivity)
    _ = 4 * (n : ℝ) ^ (1 - 1 / 200000 : ℝ) := by
      calc
        _ = 4 * ((n : ℝ) ^ (-(1 / 160000) : ℝ) *
            (n : ℝ) ^ ((1 / 1600000 : ℝ) * (2 : ℕ)) * (n : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by
          repeat rw [← Real.rpow_add hnR]
          norm_num
    _ ≤ _ := hPay

/-- The frozen prime integral is controlled by the signed primitive covariance
after subtracting the short-conductor selection weights. -/
theorem eventually_frozen_primitive_highConductor_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (Z : Finset (ℕ × ℕ)) (D : Set ℝ),
      MeasurableSet D → D ⊆ Set.Ioc 0 1 → (∀ t ∈ D, (length n : ℝ) / 2 < packet (length n) t) →
      (∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 ∧
        (n : ℝ) ^ (49 / 100 : ℝ) ≤ (z.1 : ℝ) ∧ z.1 ≤ n) →
      (∀ t ∈ D, ∃ z ∈ Z, t ∈ dirichletCell M z) →
      let V := fun t => ‖frozenCubePrimeLogSeries n t‖ ^ 2
      (∫ t in D, V t) ≤
        (∑ z ∈ Z, ∫ t in Set.Ioc (0 : ℝ) 1 ∩ dirichletCell M z,
          D.indicator V t - (primitiveSelectionRatio D z.1 (t - (z.2 : ℝ) / z.1) +
            primitiveLowConductorSelectionWeight n D z.1 z.2 (t - (z.2 : ℝ) / z.1)) * V t) +
        ε * n / (1 + Real.log n) ^ 2 := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_frozen_primitive_covariance_bound (half_pos hε),
    eventually_primitiveLowConductorSelectionWeight_abs_le,
    eventually_frozen_primitive_low_conductor_cost_le (half_pos hε),
    eventually_primitiveSelectionRatio_le] with n hn hOld hLow hCost hRatio
  intro M Z D hD hI hHalf hZ hCover V
  let E := Set.Ioc (0 : ℝ) 1
  let U (z : ℕ × ℕ) := E ∩ dirichletCell M z
  let B (z : ℕ × ℕ) (t : ℝ) := primitiveSelectionRatio D z.1 (t - (z.2 : ℝ) / z.1)
  let C (z : ℕ × ℕ) (t : ℝ) :=
    primitiveLowConductorSelectionWeight n D z.1 z.2 (t - (z.2 : ℝ) / z.1)
  let δ := (n : ℝ) ^ (-(1 / 160000) : ℝ)
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hZ' (z : ℕ × ℕ) (hz : z ∈ Z) : 0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 ∧
      (n : ℝ) ^ (13 / 50 : ℝ) ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ n := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hZ z hz
    exact ⟨h1, h2, h3, h4, (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)).trans h5,
      Nat.cast_le.mpr h6⟩
  have hOldN := hOld M Z D hD hI hHalf hZ' hCover
  have hc : Continuous V := by
    dsimp only [V]
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hV : IntegrableOn V E volume := (hc.intervalIntegrable 0 1).1
  have hV0 (t : ℝ) : 0 ≤ V t := sq_nonneg _
  have hVU (z) : IntegrableOn V (U z) volume := hV.mono_set Set.inter_subset_left
  have hVB (z) (hz : z ∈ Z) : IntegrableOn (fun t => B z t * V t) (U z) volume :=
    (hVU z).bdd_mul ((primitiveSelectionRatio_measurable hD z.1).comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (primitiveSelectionRatio_nonneg ..)]
        exact hRatio D hHalf z.1 (hZ' z hz).2.2.2.2.1 (hZ' z hz).2.2.2.2.2 _)
  have hCN (z) (hz : z ∈ Z) (t : ℝ) : |C z t| ≤ δ :=
    hLow D hHalf z.1 z.2 (hZ z hz).2.2.2.2.1 (hZ z hz).2.2.2.2.2 _
  have hVC (z) (hz : z ∈ Z) : IntegrableOn (fun t => C z t * V t) (U z) volume :=
    (hVU z).bdd_mul ((primitiveLowConductorSelectionWeight_measurable n hD z.1 z.2).comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hCN z hz t)
  have hEach (z) (hz : z ∈ Z) : (∫ t in U z, C z t * V t) ≤ δ * ∫ t in U z, V t := by
    rw [← integral_const_mul]
    exact integral_mono (hVC z hz) ((hVU z).const_mul δ) (fun t =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hCN z hz t)) (hV0 t))
  have hSum : (∑ z ∈ Z, ∫ t in U z, C z t * V t) ≤ (2 * δ) * ∫ t in E, V t := by
    calc
      _ ≤ ∑ z ∈ Z, δ * ∫ t in U z, V t := sum_le_sum hEach
      _ = δ * (∑ z ∈ Z, ∫ t in U z, V t) := (mul_sum ..).symm
      _ ≤ δ * (2 * ∫ t in E, V t) := mul_le_mul_of_nonneg_left
        (dirichletCell_energy_sum_le_two Z
          (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1, (hZ z hz).2.2.1, (hZ z hz).2.2.2.1⟩)
          E hV0 hV) (by dsimp [δ]; positivity)
      _ = _ := by ring
  have hPaid : (∑ z ∈ Z, ∫ t in U z, C z t * V t) ≤ (ε / 2) * n / (1 + Real.log n) ^ 2 :=
    hSum.trans ((mul_le_mul_of_nonneg_left (frozenCubePrimeLogSeries_energy_le n)
      (by dsimp [δ]; positivity)).trans hCost)
  have hSplit (z) (hz : z ∈ Z) :
      (∫ t in U z, D.indicator V t - (B z t + C z t) * V t) =
        (∫ t in U z, D.indicator V t - B z t * V t) - ∫ t in U z, C z t * V t := by
    simp only [add_mul, ← sub_sub]
    exact integral_sub (((hVU z).indicator hD).sub (hVB z hz)) (hVC z hz)
  change (∫ t in D, V t) ≤ (∑ z ∈ Z, ∫ t in U z, D.indicator V t - (B z t + C z t) * V t) + _
  change (∫ t in D, V t) ≤ (∑ z ∈ Z, ∫ t in U z, D.indicator V t - B z t * V t) +
    (ε / 2) * n / (1 + Real.log n) ^ 2 at hOldN
  have hBudget : ε * (n : ℝ) / (1 + Real.log n) ^ 2 =
      (ε / 2) * n / (1 + Real.log n) ^ 2 + (ε / 2) * n / (1 + Real.log n) ^ 2 := by ring
  rw [sum_congr rfl hSplit, sum_sub_distrib, hBudget]
  linarith only [hOldN, hPaid]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_primitiveLowConductorSelectionWeight_abs_le
#print axioms Goldbach.PrivateResearch.eventually_frozen_primitive_highConductor_bound
