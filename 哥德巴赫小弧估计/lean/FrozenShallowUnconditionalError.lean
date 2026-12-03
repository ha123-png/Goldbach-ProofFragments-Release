import Conjectures.Goldbach.PacketRationalPeakExcess
import DyadicOrbitErrorScale
import NearRootRationalModel
import PrimeToMangoldt

open Filter Finset MeasureTheory
open scoped Topology

namespace Goldbach.PrivateResearch

open Conjectures.Goldbach.PacketRationalPeakExcess_aux

/- The unconditional analytic input is DFQDZZ's and openai/math's
Siegel–Walfisz/Abel argument in PacketRationalPeakExcess, specifically
GoldbachMajorArc.Polylog.uniform_prefix_error and envelope_saving and
GoldbachMajorArc.shifted_sum_error. NearModel.reducedWave identifies the
finite rational main term. -/

private theorem eventually_orbitDepthCutoff_le_polylogCutoff :
    ∀ᶠ n : ℕ in atTop, orbitDepthCutoff n ≤ GoldbachMajorArc.Polylog.cutoff 46 n := by
  let A : ℝ := 128 * (4 : ℝ) ^ 44
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually_ge_atTop (max 2 (2 * A))]
    with n hn hLarge
  let k := Nat.log 2 (n + 2)
  have hLarge' : max 2 (2 * A) ≤ Real.log (n : ℝ) := hLarge
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hPow : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by
    have h := (show n < n + 2 by omega).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2))
    exact_mod_cast h
  have hLogPow := Real.log_lt_log hnPos hPow
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hLogPow
  have hLogLe : Real.log (n : ℝ) ≤ (k : ℝ) + 1 := hLogPow.le.trans
    (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9.le]))
  have hTwo : 2 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hLarge'
  have hA : A ≤ (k : ℝ) := by
    linarith only [hTwo, hLogLe, (le_max_right (2 : ℝ) (2 * A)).trans hLarge']
  have hK : 1 ≤ (k : ℝ) := by linarith only [hTwo, hLogLe]
  have hL : 1 + Real.log (n : ℝ) ≤ 4 * (k : ℝ) := by linarith only [hK, hLogLe]
  suffices h : (orbitDepthCutoff n : ℝ) ≤ ((k ^ 46 : ℕ) : ℝ) by
    exact Nat.cast_le.mp h
  rw [Nat.cast_pow]
  calc
    _ ≤ 128 * (1 + Real.log (n : ℝ)) ^ 44 := orbitDepthCutoff_le n hn
    _ ≤ 128 * (4 * (k : ℝ)) ^ 44 := by gcongr
    _ = A * (k : ℝ) ^ 44 := by dsimp only [A]; rw [mul_pow]; ring
    _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 44 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hA.trans (by simpa [pow_two] using mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg k))
    _ = _ := by rw [← pow_add]

private theorem shallowSW_unitMean_eq_moebius {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q) :
    GoldbachMajorArc.unitMean q a =
      (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) := by
  unfold GoldbachMajorArc.unitMean
  apply congrArg (fun z : ℂ => z / (q.totient : ℂ))
  rw [← NearModel.reducedWave q a hq hcop]
  apply sum_congr rfl
  intro b _
  have hPhase : 2 * Real.pi * ((b : ℝ) * ((a : ℝ) / q)) =
      2 * Real.pi * (a : ℝ) * (b : ℝ) / q := by ring
  rw [GoldbachMajorArc.phase, hPhase]

private theorem shallowSW_shifted_error (n q a : ℕ) (hq : 0 < q) (hcop : a.Coprime q)
    (β : ℝ) :
    ‖fullPrimeLogSeries n ((a : ℝ) / q + β) - nearRootRationalModel n q β‖ ≤
      GoldbachMajorArc.prefixError n ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) *
        (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
  have h := GoldbachMajorArc.shifted_sum_error n ((a : ℝ) / q) β
    (GoldbachMajorArc.unitMean q a)
  rw [shallowSW_unitMean_eq_moebius hq hcop] at h
  rw [shallowSW_unitMean_eq_moebius hq hcop]
  exact h

private theorem eventually_shallowSW_envelope_le (C : ℝ) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      GoldbachMajorArc.Polylog.errorEnvelope 46 K C n ≤
        (n : ℝ) / (1 + Real.log (n : ℝ)) ^ K := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hEnvelope := GoldbachMajorArc.Polylog.envelope_saving 46 K C
  have hTwo : (0 : ℝ) < 2 := by norm_num
  have hPowerPos : 0 < (2 : ℝ) ^ K := pow_pos hTwo K
  have hThreshold : 0 < 1 / (2 : ℝ) ^ K := one_div_pos.mpr hPowerPos
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    hEnvelope.eventually_lt_const hThreshold]
    with n hn hLogOne hSmall
  let l := Real.log (n : ℝ)
  let E := GoldbachMajorArc.Polylog.errorEnvelope 46 K C n
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl : 1 ≤ l := hLogOne
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hE : E ≤ (n : ℝ) / (2 * l) ^ K := by
    have h : l ^ K * E / (n : ℝ) < 1 / (2 : ℝ) ^ K := hSmall
    have h' := (div_lt_div_iff₀ hnPos hPowerPos).mp h
    apply (le_div_iff₀ (pow_pos (mul_pos hTwo hlPos) K)).mpr
    rw [mul_pow]
    calc
      _ = l ^ K * E * (2 : ℝ) ^ K := by ring
      _ ≤ _ := by simpa only [one_mul] using h'.le
  exact hE.trans (div_le_div_of_nonneg_left hnPos.le (by change 0 < (1 + l) ^ K; positivity)
    (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + l) (by linarith : 1 + l ≤ 2 * l) K))

private theorem integral_frozenShallow_residual_le (n q a : ℕ) {r X : ℝ} (hr : 0 ≤ r)
    (hPoint : ∀ t ∈ Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r),
      ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ≤ X) :
    (∫ t in Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r),
      ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) ≤
      2 * r * X ^ 2 := by
  let c := (a : ℝ) / q
  have hCont : Continuous (fun t => ‖fullPrimeLogSeries n t -
      nearRootRationalModel n q (t - c)‖ ^ 2) := by
    unfold fullPrimeLogSeries nearRootRationalModel sharpUnitExpSum primeSeriesPhase
    fun_prop
  calc
    _ ≤ ∫ _t in Set.Icc (c - r) (c + r), X ^ 2 :=
      setIntegral_mono_on hCont.continuousOn.integrableOn_Icc
        continuous_const.continuousOn.integrableOn_Icc measurableSet_Icc
        (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hPoint t ht) 2)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : c - r ≤ c + r)]
      ring

/-- The common swept radius and all shallow dyadic denominators have
negligible full-prime residual energy, by unconditional Siegel–Walfisz. -/
theorem eventually_frozenShallowUnconditionalError {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let P := orbitDepthCutoff n
      let r := (frozenOrbitHeight n : ℝ) / (n : ℝ)
      (∑ q ∈ Icc 1 P, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r),
          ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) ≤
        ε * (n : ℝ) := by
  obtain ⟨C, _, hPrefix⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error 46 100 (by decide)
  let A : ℝ := 128 * (1 + 32 * Real.pi)
  let B : ℝ := 128 * 129 * 32
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_orbitDepthCutoff_le_polylogCutoff,
    eventually_shallowSW_envelope_le C 100, hPrefix, hLog.eventually_ge_atTop (max A (B / ε))]
    with n hn hCutoff hEnvelope hPrefix hLarge
  let P := orbitDepthCutoff n
  let W := frozenOrbitHeight n
  let r := (W : ℝ) / (n : ℝ)
  let L := 1 + Real.log (n : ℝ)
  let X := (n : ℝ) / L ^ 50
  have hLarge' : max A (B / ε) ≤ Real.log (n : ℝ) := hLarge
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_natCast_nonneg n]
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hW : (W : ℝ) ≤ 16 * L ^ 4 := frozenOrbitHeight_le n hn
  have hP : (P : ℝ) ≤ 128 * L ^ 44 := orbitDepthCutoff_le n hn
  have hPplus : (P : ℝ) + 1 ≤ 129 * L ^ 44 := by
    linarith only [hP, one_le_pow₀ (n := 44) hL1]
  have hA : A ≤ L ^ 2 := by
    have hL2 : L ≤ L ^ 2 := by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hL1 hL0.le
    have hLogLe : Real.log (n : ℝ) ≤ L := by dsimp only [L]; linarith
    exact ((le_max_left A (B / ε)).trans hLarge').trans (hLogLe.trans hL2)
  have hPoint (q a : ℕ) (hq : q ∈ Icc 1 P) (hcop : a.Coprime q) {t : ℝ}
      (ht : t ∈ Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r)) :
      ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ≤ X := by
    obtain ⟨hqPos, hqP⟩ := mem_Icc.mp hq
    let β := t - (a : ℝ) / q
    have hβ : |β| ≤ r := abs_le.mpr ⟨by dsimp [β]; linarith only [ht.1],
      by dsimp [β]; linarith only [ht.2]⟩
    have hAmplify : 1 + 2 * Real.pi * (n : ℝ) * |β| ≤ (1 + 32 * Real.pi) * L ^ 4 := by
      have hScale : (n : ℝ) * |β| ≤ 16 * L ^ 4 := by
        refine (mul_le_mul_of_nonneg_left hβ hnPos.le).trans ?_
        simpa only [r, mul_div_cancel₀ _ hnPos.ne'] using hW
      have hPi := mul_le_mul_of_nonneg_left hScale (show 0 ≤ 2 * Real.pi by positivity)
      nlinarith only [hPi, one_le_pow₀ (n := 4) hL1]
    have hqReal : (q : ℝ) ≤ 128 * L ^ 44 := (Nat.cast_le.mpr hqP).trans hP
    have hAtCenter := hPrefix q a hqPos (hqP.trans hCutoff)
    have hE0 : 0 ≤ GoldbachMajorArc.Polylog.errorEnvelope 46 100 C n := by
      have hNonneg := Peak.prefixError_nonneg n ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a)
      exact nonneg_of_mul_nonneg_right (hNonneg.trans hAtCenter) (Nat.cast_pos.mpr hqPos)
    have hEnv : GoldbachMajorArc.Polylog.errorEnvelope 46 100 C n ≤ (n : ℝ) / L ^ 100 :=
      hEnvelope
    have hPhase := shallowSW_shifted_error n q a hqPos hcop β
    rw [show (a : ℝ) / q + β = t by dsimp only [β]; ring] at hPhase
    calc
      _ ≤ ((q : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 46 100 C n) *
          (1 + 2 * Real.pi * (n : ℝ) * |β|) :=
        hPhase.trans (mul_le_mul_of_nonneg_right hAtCenter (by positivity))
      _ ≤ ((128 * L ^ 44) * ((n : ℝ) / L ^ 100)) * ((1 + 32 * Real.pi) * L ^ 4) := by
        gcongr
      _ = A * (n : ℝ) / L ^ 52 := by
        dsimp only [A]
        field_simp [hL0.ne']
      _ ≤ X := by
        dsimp only [X]
        apply (div_le_div_iff₀ (pow_pos hL0 _) (pow_pos hL0 _)).mpr
        calc
          _ ≤ (L ^ 2 * (n : ℝ)) * L ^ 50 := by gcongr
          _ = _ := by ring
  have hEach (q : ℕ) (hq : q ∈ Icc 1 P) :
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r),
          ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) ≤
        ((P : ℝ) + 1) * (2 * r * X ^ 2) := by
    let nums := (range (q + 1)).filter (fun a => a.Coprime q)
    have hCard : nums.card ≤ P + 1 := by
      calc
        _ ≤ (range (q + 1)).card := card_le_card (filter_subset _ _)
        _ = q + 1 := card_range _
        _ ≤ P + 1 := Nat.succ_le_succ (mem_Icc.mp hq).2
    calc
      _ ≤ ∑ _a ∈ nums, 2 * r * X ^ 2 := sum_le_sum fun a ha =>
        integral_frozenShallow_residual_le n q a hr (fun t ht => hPoint q a hq (mem_filter.mp ha).2 ht)
      _ = (nums.card : ℝ) * (2 * r * X ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hCard
  have hRadius : r ≤ (16 * L ^ 4) / (n : ℝ) := div_le_div_of_nonneg_right hW hnPos.le
  have hFinal : B ≤ ε * L ^ 8 := by
    have hL8 : L ≤ L ^ 8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL1 (show (1 : ℕ) ≤ 8 by decide)
    have hLogLe : Real.log (n : ℝ) ≤ L := by dsimp only [L]; linarith
    exact (div_le_iff₀' hε).mp
      (((le_max_right A (B / ε)).trans hLarge').trans (hLogLe.trans hL8))
  change (∑ q ∈ Icc 1 P, _) ≤ ε * (n : ℝ)
  calc
    _ ≤ ∑ _q ∈ Icc 1 P, ((P : ℝ) + 1) * (2 * r * X ^ 2) := sum_le_sum hEach
    _ = (P : ℝ) * (((P : ℝ) + 1) * (2 * r * X ^ 2)) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ (128 * L ^ 44) * ((129 * L ^ 44) * (2 * ((16 * L ^ 4) / (n : ℝ)) * X ^ 2)) := by
      gcongr
    _ = B * (n : ℝ) / L ^ 8 := by
      dsimp only [B, X]
      field_simp [hL0.ne', hnPos.ne']
      ring
    _ ≤ ε * (n : ℝ) := by
      apply (div_le_iff₀ (pow_pos hL0 _)).mpr
      calc
        _ ≤ (ε * L ^ 8) * (n : ℝ) := mul_le_mul_of_nonneg_right hFinal hnPos.le
        _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Conjectures.Goldbach.PacketRationalPeakExcess_aux.GoldbachMajorArc.Polylog.uniform_prefix_error
#print axioms Conjectures.Goldbach.PacketRationalPeakExcess_aux.GoldbachMajorArc.shifted_sum_error
#print axioms Goldbach.PrivateResearch.eventually_frozenShallowUnconditionalError
