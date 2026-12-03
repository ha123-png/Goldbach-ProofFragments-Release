import Conjectures.Goldbach.EstermannAlmostAllPolylog
import CubePrefixPrimeEnergy
import SelectedPrimeTransfer
import RamanujanCoprimeEvaluation

open Filter Finset
open scoped ArithmeticFunction.Moebius Topology

namespace Goldbach.PrivateResearch

noncomputable section

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc (centerErrorTerm prefixError unitMean)

private def cubeEnd (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

private theorem le_cubeEnd_iff (n k : ℕ) : k ≤ cubeEnd n ↔ k ^ 3 ≤ n := by
  have hu : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  rw [cubeEnd, Nat.le_floor_iff hu, ← Nat.cast_le (α := ℝ), Nat.cast_pow]
  rw [← Real.rpow_natCast]
  simpa only [one_div, Nat.cast_ofNat] using
    (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg (α := ℝ) k)
      (Nat.cast_nonneg (α := ℝ) n) (by norm_num : (0 : ℝ) < 3))

private theorem cubeEnd_le (n : ℕ) : cubeEnd n ≤ n := by
  have h := (le_cubeEnd_iff n (cubeEnd n)).mp le_rfl
  by_cases hzero : cubeEnd n = 0
  · simp [hzero]
  · exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans h

private theorem frozen_indices_sdiff (n : ℕ) :
    frozenRamanujanIndices n = range (n + 1) \ range (cubeEnd n + 1) := by
  ext k
  rw [Finset.mem_sdiff]
  simp only [frozenRamanujanIndices, mem_filter, mem_range,
    Nat.lt_succ_iff, le_cubeEnd_iff, not_le]

private theorem frozen_indices_card (n : ℕ) :
    (frozenRamanujanIndices n).card = n - cubeEnd n := by
  have hsub := range_subset_range.mpr (Nat.succ_le_succ (cubeEnd_le n))
  rw [frozen_indices_sdiff, card_sdiff_of_subset hsub, card_range, card_range]
  omega

private theorem frozen_count_ge_half {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) / 2 ≤ ((frozenRamanujanIndices n).card : ℝ) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlo : (cubeEnd n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  have hu : (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hs : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  rw [frozen_indices_card, Nat.cast_sub (cubeEnd_le n)]
  linarith only [hlo.trans (hu.trans hs)]

private theorem frozen_center_eq_filtered_sum (n : ℕ) (t : ℝ) :
    frozenCubePrimeLogSeries n t =
      ∑ k ∈ frozenRamanujanIndices n, (fullPrimeLog k : ℂ) * primeSeriesPhase ((k : ℝ)*t) := by
  rw [frozenCubePrimeLogSeries_eq_sum, frozenRamanujanIndices, sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases hk : k ^ 3 ≤ n
  · simp [hk, not_lt_of_ge hk]
  · simp [hk, lt_of_not_ge hk]

private theorem retained_center_error_le (n q a : ℕ) :
    ‖frozenCubePrimeLogSeries n ((a : ℝ)/q) -
      ((frozenRamanujanIndices n).card : ℂ) * unitMean q a‖ ≤
      2 * prefixError n ((a : ℝ)/q) (unitMean q a) := by
  let r : ℝ := (a : ℝ)/q
  let A := unitMean q a
  have hs (m : ℕ) (hm : m ≤ n+1) :
      ‖∑ k ∈ range m, centerErrorTerm r A k‖ ≤ prefixError n r A := by
    unfold prefixError
    exact Finset.le_sup' (fun m => ‖∑ k ∈ range m, centerErrorTerm r A k‖)
      (mem_range.mpr (by omega : m < n+2))
  have hsum :
      frozenCubePrimeLogSeries n r - ((frozenRamanujanIndices n).card : ℂ) * A =
        ∑ k ∈ frozenRamanujanIndices n, centerErrorTerm r A k := by
    rw [frozen_center_eq_filtered_sum]
    simp only [centerErrorTerm, GoldbachMajorArc.primeWeight, GoldbachMajorArc.phase,
      fullPrimeLog, primeSeriesPhase, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hsub := range_subset_range.mpr (Nat.succ_le_succ (cubeEnd_le n))
  rw [hsum, frozen_indices_sdiff, Finset.sum_sdiff_eq_sub hsub]
  refine (norm_sub_le _ _).trans ?_
  linarith only [hs (n + 1) le_rfl, hs (cubeEnd n + 1) (Nat.succ_le_succ (cubeEnd_le n))]

private theorem unitMean_eq_moebius {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    unitMean q a = (μ q : ℂ) / (q.totient : ℂ) := by
  unfold unitMean
  rw [← coprime_ramanujan_eval q a hq ha]
  apply congrArg (fun z : ℂ => z / (q.totient : ℂ))
  apply sum_congr rfl
  intro k _
  unfold GoldbachMajorArc.phase
  congr 2
  ring

/-- Calibration uses the count of retained integer indices, with the same strict
cube cutoff and upper endpoint as the frozen prime sum. -/
def measuredLowModulusCenter (n q a : ℕ) : ℂ :=
  frozenCubePrimeLogSeries n ((a : ℝ) / q) / ((frozenRamanujanIndices n).card : ℂ)

def measuredLowModulusSquareError (n q a : ℕ) : ℝ :=
  |‖measuredLowModulusCenter n q a‖ ^ 2 - ‖(μ q : ℂ) / (q.totient : ℂ)‖ ^ 2|

def measuredLowModulusCalibration (B n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 (GoldbachMajorArc.Polylog.cutoff B n),
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), measuredLowModulusSquareError n q a

private theorem measured_center_error_le {n q a : ℕ} (hn : 4 ≤ n) :
    ‖measuredLowModulusCenter n q a - unitMean q a‖ ≤
      4 * prefixError n ((a : ℝ)/q) (unitMean q a) / n := by
  have hN := frozen_count_ge_half hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < (frozenRamanujanIndices n).card := by linarith
  have hNz : ((frozenRamanujanIndices n).card : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hP := retained_center_error_le n q a
  have he := (norm_nonneg _).trans hP
  unfold measuredLowModulusCenter
  rw [div_sub' hNz, norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hP hNpos.le).trans ?_
  apply (div_le_div_iff₀ hNpos (by linarith : (0 : ℝ) < n)).2
  nlinarith only [mul_le_mul_of_nonneg_right hN he]

private theorem abs_norm_sq_sub_le {x y : ℂ} {d : ℝ}
    (hy : ‖y‖ ≤ 1) (hd : d ≤ 1) (hxy : ‖x - y‖ ≤ d) :
    |‖x‖^2 - ‖y‖^2| ≤ 3*d := by
  have hx' := norm_add_le (x - y) y
  rw [sub_add_cancel] at hx'
  have hy' := norm_add_le (y - x) x
  rw [sub_add_cancel, norm_sub_rev] at hy'
  have hdiff : |‖x‖ - ‖y‖| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
  have hadd : ‖x‖ + ‖y‖ ≤ 3 := by linarith
  have hd0 := (norm_nonneg _).trans hxy
  rw [show ‖x‖^2 - ‖y‖^2 = (‖x‖ - ‖y‖)*(‖x‖ + ‖y‖) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  exact (mul_le_mul hdiff hadd (by positivity) hd0).trans_eq (mul_comm _ _)

/-- The fixed exponents are B > 0 for the denominator cutoff
(Nat.log 2 (n+2))^B and A ≥ 0 for an arbitrary additional saving.
Every reduced center is normalized by the exact number of retained integers. -/
theorem eventually_measuredLowModulusCalibration_le (B A : ℕ) (hB : 0 < B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ))^A * measuredLowModulusCalibration B n ≤ ε := by
  let K := A + 3*B
  obtain ⟨M, hM, hPrefix⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error B K hB
  have hSave := GoldbachMajorArc.Polylog.envelope_saving B K M
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSmall := hSave.eventually_lt_const
    (show 0 < 1/(4*(4:ℝ)^B) by positivity)
  have hBudget := hSave.eventually_lt_const
    (show 0 < ε/(12*(4:ℝ)^(3*B)) by positivity)
  filter_upwards [hPrefix, hSmall, hBudget, hLog.eventually_ge_atTop 1,
    eventually_ge_atTop (4 : ℕ)] with n hP hs hb hL hn
  let L := Real.log (n : ℝ)
  let Q := GoldbachMajorArc.Polylog.cutoff B n
  let E := GoldbachMajorArc.Polylog.errorEnvelope B K M n
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 ≤ L := by change (1 : ℝ) ≤ L at hL; linarith
  have hE0 : 0 ≤ E := by dsimp [E, GoldbachMajorArc.Polylog.errorEnvelope]; positivity
  have hQ : (Q : ℝ) ≤ (4:ℝ)^B * L^B := by
    simpa only [Q, L, mul_pow] using
      GoldbachMajorArc.Polylog.cutoff_le_log B (by omega : 2 ≤ n)
  have hQ0 : 0 ≤ (Q : ℝ) := by positivity
  let d : ℝ := 4 * (Q : ℝ) * E / n
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd : d ≤ 1 := by
    change L^K * E / n < _ at hs
    have hpow : L^B ≤ L^K := pow_le_pow_right₀ hL (by dsimp [K]; omega)
    calc
      d ≤ (4*(4:ℝ)^B)*(L^K*E/n) := by
        dsimp [d]
        calc
          _ ≤ 4 * ((4:ℝ)^B * L^K) * E / n := by
            gcongr
            exact hQ.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
          _ = _ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs.le (by positivity)).trans_eq
        (by field_simp)
  have hTerm (q a : ℕ) (hq : q ∈ Icc 1 Q) (ha : a.Coprime q) :
      measuredLowModulusSquareError n q a ≤ 3*d := by
    obtain ⟨hq₁,hqQ⟩ := mem_Icc.mp hq
    have hq0 : 0 < q := by omega
    have hApp : ‖measuredLowModulusCenter n q a - unitMean q a‖ ≤ d := by
      apply (measured_center_error_le hn).trans
      dsimp [d]
      apply div_le_div_of_nonneg_right _ hn0.le
      exact (mul_le_mul_of_nonneg_left ((hP q a hq0 hqQ).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqQ) hE0))
        (by norm_num : 0 ≤ (4:ℝ))).trans_eq (by ring)
    unfold measuredLowModulusSquareError
    rw [← unitMean_eq_moebius hq0 ha]
    exact abs_norm_sq_sub_le (BulkCircle.unitMean_norm q a hq0) hd hApp
  have hSum : measuredLowModulusCalibration B n ≤ (Q:ℝ)^2*(3*d) := by
    unfold measuredLowModulusCalibration
    change (∑ q ∈ Icc 1 Q, _) ≤ _
    calc
      _ ≤ ∑ q ∈ Icc 1 Q, (Q:ℝ)*(3*d) := by
        refine sum_le_sum fun q hq => ?_
        calc
          _ ≤ ∑ _a ∈ (range q).filter (fun a => a.Coprime q), 3*d :=
            sum_le_sum fun a ha => hTerm q a hq (mem_filter.mp ha).2
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast ((card_filter_le (range q) _).trans
              (by simpa only [card_range] using (mem_Icc.mp hq).2))
      _ = _ := by simp [Nat.card_Icc, pow_two]; ring
  have hCub : (Q:ℝ)^3 ≤ (4:ℝ)^(3*B)*L^(3*B) := by
    calc
      _ ≤ ((4:ℝ)^B * L^B)^3 := pow_le_pow_left₀ hQ0 hQ 3
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm B 3]
  change L^A * measuredLowModulusCalibration B n ≤ ε
  calc
    _ ≤ L^A * ((Q:ℝ)^2*(3*d)) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = 12 * L^A * (Q:ℝ)^3 * E / n := by dsimp [d]; ring
    _ ≤ (12*(4:ℝ)^(3*B))*(L^K*E/n) := by
      calc
        _ ≤ 12 * L^A * ((4:ℝ)^(3*B)*L^(3*B)) * E / n := by gcongr
        _ = _ := by dsimp [K]; rw [pow_add]; ring
    _ ≤ ε := by
      change L^K * E / n < _ at hb
      exact (mul_le_mul_of_nonneg_left hb.le (by positivity)).trans_eq (by field_simp)

theorem measuredLowModulusCalibration_tendsto_zero (B : ℕ) (hB : 0 < B) :
    Tendsto (measuredLowModulusCalibration B) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro u hu
    exact Eventually.of_forall fun n => hu.trans_le (by
      unfold measuredLowModulusCalibration measuredLowModulusSquareError
      positivity)
  · intro u hu
    filter_upwards [eventually_measuredLowModulusCalibration_le B 0 hB (half_pos hu)]
      with n hn
    simp only [pow_zero, one_mul] at hn
    exact hn.trans_lt (half_lt_self hu)

end

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_measuredLowModulusCalibration_le
#print axioms Goldbach.PrivateResearch.measuredLowModulusCalibration_tendsto_zero
