import AllRadiusPrimeResidueEnergy
import FrozenGeometricPairModel
import FrozenCubePrefixBudget
import FrozenSparseRationalArcs

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.Moebius Interval

namespace Goldbach.PrivateResearch.FrozenFarey

/-- Each witnessing grid contributes its actual numerator, including either
endpoint. The relative width is measured on the grid, before division by d. -/
noncomputable def geometricReturnWitnesses (D : Finset ℕ) (δ t : ℝ) : Finset (Σ _ : ℕ, ℕ) := by
  classical
  exact (D.sigma (fun d => range (d + 1))).filter
    (fun p => t ∈ orbitArc p.1 p.2 (δ / (p.1 : ℝ)))

private noncomputable def returnModel (n d a : ℕ) (t : ℝ) : ℂ :=
  if hd : d = 0 then 0 else
    letI : NeZero d := ⟨hd⟩
    GoldbachGRHWindow.additiveModel d (a : ZMod d) *
      GoldbachGRHKernel.kernel n (t - (a : ℝ) / d)

private theorem returnModel_continuous (n d a : ℕ) : Continuous (returnModel n d a) := by
  by_cases hd : d = 0
  · simp [returnModel, hd]
  · simp only [returnModel, dif_neg hd]
    unfold GoldbachGRHKernel.kernel GoldbachWindow.poly GoldbachFourthMoment.phase
    fun_prop

private theorem norm_sub_square_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  calc
    _ ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]

/-- Averaging over units commutes with reduction to a divisor, including a
noncoprime quotient. This is the unit-group averaging argument used in
BinaryShiftExceptionUnion for induced characters. -/
private theorem returnAdditiveModel_reduce {d q a b : ℕ} [NeZero d] [NeZero q]
    (hqd : q ∣ d) (hab : (a : ℝ) / d = (b : ℝ) / q) :
    GoldbachGRHWindow.additiveModel d (a : ZMod d) =
      GoldbachGRHWindow.additiveModel q (b : ZMod q) := by
  classical
  let f := ZMod.unitsMap hqd
  let F (v : (ZMod q)ˣ) : ℂ := ZMod.stdAddChar ((b : ZMod q) * (v : ZMod q))
  have hPhase (u : (ZMod d)ˣ) : ZMod.stdAddChar ((a : ZMod d) * (u : ZMod d)) = F (f u) := by
    let i := (u : ZMod d).val
    have hu : (u : ZMod d) = (i : ZMod d) := (ZMod.natCast_zmod_val _).symm
    have hv : (f u : ZMod q) = (i : ZMod q) := by
      change (ZMod.unitsMap hqd u : ZMod q) = _
      rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast hqd]
    rw [F, hu, hv, GoldbachGRHWindow.stdAddChar_nat_pair,
      GoldbachGRHWindow.stdAddChar_nat_pair]
    have heq : (a : ℝ) * i / d = (b : ℝ) * i / q := by
      calc
        _ = ((a : ℝ) / d) * i := by ring
        _ = ((b : ℝ) / q) * i := by rw [hab]
        _ = _ := by ring
    rw [heq]
  have hCross : (q.totient : ℂ) * (∑ u : (ZMod d)ˣ, F (f u)) =
      (d.totient : ℂ) * (∑ v : (ZMod q)ˣ, F v) := by
    have hLeft (v : (ZMod q)ˣ) : (∑ u : (ZMod d)ˣ, F (v * f u)) = ∑ u, F (f u) := by
      obtain ⟨z, rfl⟩ := ZMod.unitsMap_surjective hqd v
      simp_rw [← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft z) (fun u => F (f u))
    have hRight (u : (ZMod d)ˣ) : (∑ v : (ZMod q)ˣ, F (v * f u)) = ∑ v, F v :=
      Equiv.sum_comp (Equiv.mulRight (f u)) F
    calc
      _ = ∑ _v : (ZMod q)ˣ, ∑ u : (ZMod d)ˣ, F (f u) := by
        simp [ZMod.card_units_eq_totient]
      _ = ∑ v : (ZMod q)ˣ, ∑ u : (ZMod d)ˣ, F (v * f u) :=
        sum_congr rfl (fun v _ => (hLeft v).symm)
      _ = ∑ u : (ZMod d)ˣ, ∑ v : (ZMod q)ˣ, F (v * f u) := sum_comm
      _ = ∑ _u : (ZMod d)ˣ, ∑ v : (ZMod q)ˣ, F v := sum_congr rfl (fun u _ => hRight u)
      _ = _ := by simp [ZMod.card_units_eq_totient]
  unfold GoldbachGRHWindow.additiveModel
  simp_rw [hPhase]
  have hd : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hq : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (div_eq_div_iff hd hq).mpr
  simpa only [F, mul_comm] using hCross

private theorem returnModel_kernel_energy (n : ℕ) (t : ℝ) :
    ‖GoldbachGRHKernel.kernel n t‖ ^ 2 = flatIntervalEnergy (n + 1) t := by
  unfold GoldbachGRHKernel.kernel GoldbachWindow.poly flatIntervalEnergy
  simp only [one_mul] <;> rfl

private theorem returnModel_energy_le (n d a : ℕ) (hd : 0 < d) (hdn : d ≤ n)
    (ha : a ≤ d) (t : ℝ) : ‖returnModel n d a t‖ ^ 2 ≤ truncatedPairModelEnergy (n + 1) n t := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hReduced (q b : ℕ) (hq : 0 < q) (hqn : q ≤ n) (hb : b < q) (hc : b.Coprime q)
      (u : ℝ) (hU : flatIntervalEnergy (n + 1) u = flatIntervalEnergy (n + 1) (t - (b : ℝ) / q)) :
      ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
        GoldbachGRHKernel.kernel n u‖ ^ 2 ≤ truncatedPairModelEnergy (n + 1) n t := by
    have hbmem : b ∈ reducedNumerators q := mem_filter.mpr ⟨mem_range.mpr hb, hc⟩
    have hqmem : q ∈ Icc 1 n := mem_Icc.mpr ⟨hq, hqn⟩
    have hCoefficient : ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) =
        ((μ q : ℝ) / (q.totient : ℝ) : ℝ) := by push_cast <;> rfl
    rw [norm_mul, mul_pow, returnModel_kernel_energy, hU, hCoefficient, Complex.norm_real, sq_abs]
    unfold truncatedPairModelEnergy
    refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans
      (single_le_sum (fun s _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) hqmem)
    exact single_le_sum (fun _ _ => sq_nonneg _) hbmem
  rw [returnModel, dif_neg hd.ne']
  rcases lt_or_eq_of_le ha with ha | rfl
  · let g := d.gcd a
    let q := d / g
    let b := a / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
    have hgd : g ∣ d := Nat.gcd_dvd_left _ _
    have hga : g ∣ a := Nat.gcd_dvd_right _ _
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
    have hqd : q ∣ d := Nat.div_dvd_of_dvd hgd
    have hdEq : d = g * q := (Nat.mul_div_cancel' hgd).symm
    have haEq : a = g * b := (Nat.mul_div_cancel' hga).symm
    have hb : b < q := by
      have hh : g * b < g * q := by rw [← hdEq, ← haEq]; exact ha
      exact lt_of_mul_lt_mul_left hh (Nat.zero_le _)
    have hc : b.Coprime q := (Nat.coprime_div_gcd_div_gcd hg).symm
    letI : NeZero q := ⟨hq.ne'⟩
    have hCenter : (a : ℝ) / d = (b : ℝ) / q := by
      rw [show (a : ℝ) = (g : ℝ) * b by exact_mod_cast haEq,
        show (d : ℝ) = (g : ℝ) * q by exact_mod_cast hdEq]
      field_simp [Nat.cast_ne_zero.mpr hg.ne', Nat.cast_ne_zero.mpr hq.ne'] <;> ring
    rw [returnAdditiveModel_reduce hqd hCenter,
      GoldbachGRHWindow.additiveModel_eq_moebius _ ((ZMod.isUnit_iff_coprime b q).mpr hc), hCenter]
    exact hReduced q b hq ((Nat.le_of_dvd hd hqd).trans hdn) hb hc _ rfl
  · letI : NeZero (1 : ℕ) := ⟨by decide⟩
    have hz : (d : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff d d).mpr dvd_rfl
    have hc : (0 : ℕ).Coprime 1 := by decide
    have hCenter : ((0 : ℕ) : ℝ) / d = ((0 : ℕ) : ℝ) / (1 : ℕ) := by norm_num
    have hRatio : (d : ℝ) / d = 1 := div_self (Nat.cast_ne_zero.mpr hd.ne')
    rw [show (d : ZMod d) = ((0 : ℕ) : ZMod d) by simpa using hz,
      returnAdditiveModel_reduce (one_dvd d) hCenter,
      GoldbachGRHWindow.additiveModel_eq_moebius _ ((ZMod.isUnit_iff_coprime 0 1).mpr hc), hRatio]
    apply hReduced 1 0 (by decide) (by omega) (by decide) hc
    have hp := (flatIntervalEnergy_periodic (n + 1)) (t - 1)
    simpa only [sub_add_cancel, Nat.cast_zero, zero_div, sub_zero] using hp.symm

private theorem returnResidual_row_le {C : ℝ} (hC : 0 ≤ C)
    (hOfficial : ∀ (n d : ℕ) [NeZero d], 2 ≤ n → d ≤ n → ∀ r : ℝ,
      0 ≤ r → r ≤ 1 / 48 →
      (∑ a : ZMod d, ∫ β in (-r)..r,
        ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
        C * r * (d : ℝ) * n * (1 + Real.log n) ^ 4)
    {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 48) :
    (∑ a ∈ range (d + 1), ∫ t in orbitArc d a (δ / (d : ℝ)),
      ‖fullPrimeLogSeries n t - returnModel n d a t‖ ^ 2) ≤
      2 * C * δ * n * (1 + Real.log n) ^ 4 := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let r := δ / (d : ℝ)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr : 0 ≤ r := div_nonneg hδ hdR.le
  have hrmax : r ≤ 1 / 48 :=
    (div_le_self hδ (Nat.one_le_cast.mpr hd)).trans hδmax
  let e (a : ZMod d) := ∫ β in (-r)..r,
    ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
  have he (a : ZMod d) : 0 ≤ e a :=
    intervalIntegral.integral_nonneg (neg_le_self hr) (fun _ _ => sq_nonneg _)
  have hArc (a : ℕ) : (∫ t in orbitArc d a r,
      ‖fullPrimeLogSeries n t - returnModel n d a t‖ ^ 2) = e (a : ZMod d) := by
    rw [integral_orbitArc_shift d a hr]
    unfold e
    apply intervalIntegral.integral_congr
    intro β _
    rw [GoldbachGRHAnalytic.shifted_error_eq, returnModel, dif_neg hd.ne',
      add_sub_cancel_right, add_comm β] <;> rfl
  have hEq : (∑ a ∈ range d, e (a : ZMod d)) = ∑ a : ZMod d, e a := by
    apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod d))
    · intro a ha
      exact mem_univ _
    · intro a ha b hb hab
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
        ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
    · intro a _
      exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
    · intro a ha
      rfl
  have hEnd : e (d : ZMod d) ≤ ∑ a : ZMod d, e a :=
    single_le_sum (fun a _ => he a) (mem_univ _)
  have hBound : (∑ a : ZMod d, e a) ≤ C * r * (d : ℝ) * n * (1 + Real.log n)^4 :=
    hOfficial n d hn hdn r hr hrmax
  change (∑ a ∈ range (d + 1), ∫ t in orbitArc d a r, _) ≤ _
  simp_rw [hArc]
  rw [sum_range_succ, hEq]
  calc
    _ ≤ 2 * (C * r * (d : ℝ) * n * (1 + Real.log n) ^ 4) := by linarith
    _ = _ := by dsimp [r]; field_simp [hdR.ne'] <;> ring

/-- Every actual return gives a local residual and one atom of the same
positive rational model. Averaging the residual over witnesses saves M;
the full model is paid just once. The bound has no spectral-height premise. -/
theorem fullPrimeLogSeries_geometricReturns_le (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (D : Finset ℕ) (E : Set ℝ),
      MeasurableSet E → E ⊆ frozenTrimmedGeometricTest n →
      (∀ d ∈ D, 0 < d ∧ d ≤ n) → ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 48 →
      ∀ (M : ℕ), 0 < M → (∀ t ∈ E, M ≤ (geometricReturnWitnesses D δ t).card) →
      (∫ t in E, ‖fullPrimeLogSeries n t‖ ^ 2) ≤
        C * δ * (D.card : ℝ) * n * (1 + Real.log n)^4 / (M : ℝ) +
        2 * (∫ t in frozenTrimmedGeometricTest n, truncatedPairModelEnergy (n + 1) n t) := by
  obtain ⟨C, hC, hOfficial⟩ := allRadius_prime_residue_energy hGRH
  refine ⟨4*C, by positivity, ?_⟩
  intro n hn D E hE hEU hD δ hδ hδmax M hM hCount
  classical
  let A := D.sigma (fun d => range (d + 1))
  let J (i : Σ _ : ℕ, ℕ) := orbitArc i.1 i.2 (δ / (i.1 : ℝ))
  let W (t : ℝ) := geometricReturnWitnesses D δ t
  let V := truncatedPairModelEnergy (n + 1) n
  let f (t : ℝ) := ‖fullPrimeLogSeries n t‖ ^ 2
  let e (i : Σ _ : ℕ, ℕ) (t : ℝ) := ‖fullPrimeLogSeries n t - returnModel n i.1 i.2 t‖ ^ 2
  let g (i : Σ _ : ℕ, ℕ) := (J i).indicator (e i)
  have hJ (i) : MeasurableSet (J i) := measurableSet_Icc
  have hFc : Continuous (fullPrimeLogSeries n) := by unfold fullPrimeLogSeries primeSeriesPhase; fun_prop
  have hf : Continuous f := hFc.norm.pow 2
  have he (i) : Continuous (e i) := ((hFc.sub (returnModel_continuous n i.1 i.2)).norm.pow 2)
  have hg0 (i t) : 0 ≤ g i t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hVc : Continuous V := continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_finsetSum _ fun _ _ => (flatIntervalEnergy_continuous _).comp
      (continuous_id.sub continuous_const))
  have hV0 (t) : 0 ≤ V t := sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hPoint (t : ℝ) (ht : t ∈ E) : f t ≤ (2 / (M : ℝ)) * (∑ i ∈ A, g i t) + 2 * V t := by
    have hSum0 : 0 ≤ ∑ i ∈ A, g i t := sum_nonneg fun i _ => hg0 i t
    by_cases hsmall : f t ≤ 2 * V t
    · exact hsmall.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hSum0))
    have hSum : (∑ i ∈ W t, e i t) = ∑ i ∈ A, g i t := by
      unfold W geometricReturnWitnesses g
      rw [sum_filter]
      rfl
    have hEach (i) (hi : i ∈ W t) : f t - 2 * V t ≤ 2 * e i t := by
      have hmem : i ∈ A := (mem_filter.mp hi).1
      obtain ⟨hd, ha⟩ := mem_sigma.mp hmem
      have hModel := returnModel_energy_le n i.1 i.2 (hD i.1 hd).1 (hD i.1 hd).2
        (Nat.le_of_lt_succ (mem_range.mp ha)) t
      have hNorm := norm_sub_square_le (fullPrimeLogSeries n t - returnModel n i.1 i.2 t)
        (-returnModel n i.1 i.2 t)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hNorm
      linarith only [hNorm, hModel]
    have hTotal := sum_le_sum (s := W t) (fun i hi => hEach i hi)
    rw [sum_const, nsmul_eq_mul, ← mul_sum, hSum] at hTotal
    have hMult : (M : ℝ) * (f t - 2 * V t) ≤ (2 : ℝ) * ∑ i ∈ A, g i t := by
      have hCard : (M : ℝ) ≤ ((W t).card : ℝ) := Nat.cast_le.mpr (hCount t ht)
      exact (mul_le_mul_of_nonneg_right hCard (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hsmall)))).trans hTotal
    have hh : f t - 2 * V t ≤ (2 * ∑ i ∈ A, g i t) / (M : ℝ) :=
      (le_div_iff₀ hMreal).mpr (by simpa only [mul_comm (f t - 2 * V t)] using hMult)
    have hs : (2 * ∑ i ∈ A, g i t) / (M : ℝ) = (2 / (M : ℝ)) * ∑ i ∈ A, g i t := by ring
    rw [hs] at hh
    linarith only [hh]
  have hUI := frozenTrimmedGeometricTest_subset_Icc n
  have hEI := hEU.trans hUI
  have hgInt (i) : IntegrableOn (g i) E := ((he i).integrableOn_Icc.mono_set hEI).indicator (hJ i)
  have hVInt : IntegrableOn V (frozenTrimmedGeometricTest n) := hVc.integrableOn_Icc.mono_set hUI
  have hFiniteInt : IntegrableOn (fun t => ∑ i ∈ A, g i t) E := integrable_finsetSum A (fun i _ => hgInt i)
  have hMajor := setIntegral_mono_on (hf.integrableOn_Icc.mono_set hEI)
    ((hFiniteInt.const_mul (2/(M : ℝ))).add ((hVInt.mono_set hEU).const_mul 2)) hE hPoint
  rw [integral_add (hFiniteInt.const_mul _) ((hVInt.mono_set hEU).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum A (fun i _ => hgInt i)] at hMajor
  have hCharge (i) : (∫ t in E, g i t) ≤ ∫ t in J i, e i t := by
    change (∫ t in E, (J i).indicator (e i) t) ≤ _
    rw [setIntegral_indicator (hJ i)]
    exact setIntegral_mono_set (he i).integrableOn_Icc (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ ht => ht.2)
  have hRows : (∑ i ∈ A, ∫ t in E, g i t) ≤ (D.card : ℝ) *
      (2 * C * δ * (n : ℝ) * (1 + Real.log n)^4) := by
    calc
      _ ≤ ∑ i ∈ A, ∫ t in J i, e i t := sum_le_sum fun i _ => hCharge i
      _ = ∑ d ∈ D, ∑ a ∈ range (d + 1), ∫ t in orbitArc d a (δ / (d : ℝ)),
          ‖fullPrimeLogSeries n t - returnModel n d a t‖^2 := by simp only [A, sum_sigma, J, e]
      _ ≤ ∑ _d ∈ D, 2 * C * δ * (n : ℝ) * (1 + Real.log n)^4 := sum_le_sum fun d hd =>
          returnResidual_row_le hC.le hOfficial hn (hD d hd).1 (hD d hd).2 hδ hδmax
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hModel := setIntegral_mono_set hVInt (Eventually.of_forall hV0) (Eventually.of_forall hEU)
  calc
    _ ≤ (2 / (M : ℝ)) * (∑ i ∈ A, ∫ t in E, g i t) + 2 * (∫ t in E, V t) := hMajor
    _ ≤ (2 / (M : ℝ)) * ((D.card : ℝ) * (2 * C * δ * (n : ℝ) * (1 + Real.log n)^4)) +
        2 * (∫ t in frozenTrimmedGeometricTest n, V t) :=
        add_le_add (mul_le_mul_of_nonneg_left hRows (by positivity))
          (mul_le_mul_of_nonneg_left hModel (by norm_num))
    _ = _ := by ring

/-- The same bound for the retained prime coefficients. The deleted prefix
and the entire positive model are charged once, with arbitrary linear margin. -/
theorem eventually_frozenGeometricReturns_energy_le (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ (D : Finset ℕ) (E : Set ℝ), MeasurableSet E → E ⊆ frozenTrimmedGeometricTest n →
      (∀ d ∈ D, 0 < d ∧ d ≤ n) → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 48 →
      ∀ M : ℕ, 0 < M → (∀ t ∈ E, M ≤ (geometricReturnWitnesses D δ t).card) →
      (∫ t in E, ‖frozenCubePrimeLogSeries n t‖^2) ≤
        C * δ * (D.card : ℝ) * n * (1 + Real.log n)^4 / (M : ℝ) + ε * n := by
  obtain ⟨C, hC, hFull⟩ := fullPrimeLogSeries_geometricReturns_le hGRH
  refine ⟨2*C, by positivity, ?_⟩
  intro ε hε
  filter_upwards [eventually_geometricFullModel_le (show 0 < ε/8 by positivity),
    eventually_frozenCubePrefixSpectrum_energy_le_on (show 0 < ε/4 by positivity),
    eventually_ge_atTop (2 : ℕ)] with n hModel hPrefix hn
  intro D E hE hEU hD δ hδ hδmax M hM hCount
  have hI := hEU.trans (frozenTrimmedGeometricTest_subset_Icc n)
  have hFc : Continuous (fullPrimeLogSeries n) := by unfold fullPrimeLogSeries primeSeriesPhase; fun_prop
  have hGc : Continuous (frozenCubePrimeLogSeries n) := by
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hFullI := (hFc.norm.pow 2).integrableOn_Icc.mono_set hI
  have hPreI := ((frozenCubePrefixSpectrum_continuous n).norm.pow 2).integrableOn_Icc.mono_set hI
  have hSplit (t : ℝ) : frozenCubePrimeLogSeries n t = fullPrimeLogSeries n t - frozenCubePrefixSpectrum n t := by
    rw [← frozenPrimeSpectrum_eq_full_sub_cubePrefix, frozenCubePrimeLogSeries_eq_retained]
    rfl
  have hBound := setIntegral_mono_on ((hGc.norm.pow 2).integrableOn_Icc.mono_set hI)
    ((hFullI.const_mul 2).add (hPreI.const_mul 2)) hE
    (fun t _ => by rw [hSplit]; exact norm_sub_square_le _ _)
  rw [integral_add (hFullI.const_mul 2) (hPreI.const_mul 2), integral_const_mul, integral_const_mul] at hBound
  have hF := hFull n hn D E hE hEU hD δ hδ hδmax M hM hCount
  have hV := hModel (n + 1) le_rfl
  have hP := hPrefix E hI
  have hScale : (2*C) * δ * (D.card : ℝ) * n * (1 + Real.log n)^4 / (M : ℝ) =
      2 * (C * δ * (D.card : ℝ) * n * (1 + Real.log n)^4 / (M : ℝ)) := by ring
  rw [hScale]
  linarith only [hBound, hF, hV, hP]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.fullPrimeLogSeries_geometricReturns_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_frozenGeometricReturns_energy_le
