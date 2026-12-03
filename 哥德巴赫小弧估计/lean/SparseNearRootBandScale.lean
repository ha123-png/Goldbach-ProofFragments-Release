import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset
open scoped Topology

namespace Goldbach.PrivateResearch

/-- The certified tilted moment used by Taske09c851025b79efb44eed763, with
tilt `13/20`. -/
noncomputable def sparseNearRootRho : ℝ := 835023 / 1000000

private theorem sparseNearRootRho_pos : 0 < sparseNearRootRho := by
  norm_num [sparseNearRootRho]

theorem sparseNearRoot_log_rho_bounds :
    -(3 / 14 : ℝ) ≤ Real.log sparseNearRootRho ∧
      Real.log sparseNearRootRho ≤ -(13 / 50 : ℝ) * Real.log 2 := by
  have hρ := sparseNearRootRho_pos
  have hInv := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ)
  rw [Real.log_inv] at hInv
  have hInvNumerical : sparseNearRootRho⁻¹ - 1 ≤ (3 / 14 : ℝ) := by
    norm_num [sparseNearRootRho]
  refine ⟨by linarith only [hInv, hInvNumerical], ?_⟩
  have hInteger : (2 : ℕ) ^ 13 * 835023 ^ 50 ≤ 1000000 ^ 50 := by decide
  have hCast : (2 : ℝ) ^ 13 * (835023 : ℝ) ^ 50 ≤ (1000000 : ℝ) ^ 50 := by
    exact_mod_cast hInteger
  have hPower : (2 : ℝ) ^ 13 * sparseNearRootRho ^ 50 ≤ 1 := by
    unfold sparseNearRootRho
    rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]
    exact hCast
  have hLog := Real.log_le_log (show 0 < (2 : ℝ) ^ 13 * sparseNearRootRho ^ 50 by positivity)
    hPower
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one]
    at hLog
  norm_num at hLog
  linarith only [hLog]

/-- Counting the scaled prefix on the original, complete rational grid works
without decomposing its fibers. -/
theorem sparseNearRoot_visible_block_bounds {n q j k : ℕ}
    (hn : 1 ≤ n) (hq : (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ))
    (hjLog : j + 1 ≤ Nat.log 2 q) (hjk : j ≤ k)
    (hkLower : Real.log (n : ℝ) / Real.log 2 / 2 - 1 ≤ (k : ℝ))
    (hkUpper : (k : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 / 2) :
    let b := min (k - j) (Nat.log 2 q - (j + 1))
    (49 / 100 : ℝ) * (Real.log (n : ℝ) / Real.log 2) - (j : ℝ) - 2 ≤ (b : ℝ) ∧
      ((k - j : ℕ) : ℝ) - (b : ℝ) ≤
        (1 / 100 : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 2 ∧
      (2 : ℝ) ^ (b + j + 1) ≤ (q : ℝ) := by
  let u := Nat.log 2 q
  let b := min (k - j) (u - (j + 1))
  let l := Real.log (n : ℝ)
  let w := l / Real.log 2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq0 : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn0 _).trans_le hq)
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 0 ≤ w := div_nonneg (Real.log_natCast_nonneg n) hLog2.le
  have hGridUpper : (q : ℝ) ≤ (2 : ℝ) ^ (u + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hGridLog := Real.log_le_log (Real.rpow_pos_of_pos hn0 (49 / 100 : ℝ))
    (hq.trans hGridUpper)
  rw [Real.log_rpow hn0, Real.log_pow, Nat.cast_add, Nat.cast_one] at hGridLog
  have hLower : (49 / 100 : ℝ) * w ≤ (u : ℝ) + 1 := by
    dsimp only [w]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hLog2).mpr hGridLog
  have hB : (49 / 100 : ℝ) * w - (j : ℝ) - 2 ≤ (b : ℝ) := by
    dsimp only [b]
    rw [Nat.cast_min]
    apply le_min
    · rw [Nat.cast_sub hjk]
      change w / 2 - 1 ≤ (k : ℝ) at hkLower
      linarith only [hkLower, hw]
    · rw [Nat.cast_sub hjLog, Nat.cast_add, Nat.cast_one]
      linarith only [hLower]
  change (49 / 100 : ℝ) * w - (j : ℝ) - 2 ≤ (b : ℝ) ∧
    ((k - j : ℕ) : ℝ) - (b : ℝ) ≤ (1 / 100 : ℝ) * w + 2 ∧
    (2 : ℝ) ^ (b + j + 1) ≤ q
  refine ⟨hB, ?_, ?_⟩
  · rw [Nat.cast_sub hjk]
    change (k : ℝ) ≤ w / 2 at hkUpper
    linarith only [hB, hkUpper]
  · have hb : b ≤ u - (j + 1) := min_le_right _ _
    have hbj : b + j + 1 ≤ u := by change j + 1 ≤ u at hjLog; omega
    calc
      _ ≤ (2 : ℝ) ^ u := pow_le_pow_right₀ (by norm_num) hbj
      _ ≤ _ := by exact_mod_cast Nat.pow_log_le_self 2 hq0.ne'

/-- The denominator cutoff `n^(49/100)` retains a loss smaller than one
hundredth of the binary length when the true packet is transferred to a
complete rational grid after the shallow shift. -/
theorem sparseNearRoot_late_tilt_le {n : ℝ} (hn : 1 ≤ n) {j b s : ℕ}
    (hj : (j : ℝ) ≤ 56 * Real.log (1 + Real.log n) + 2)
    (hb : (49 / 100 : ℝ) * (Real.log n / Real.log 2) - (j : ℝ) - 2 ≤ (b : ℝ))
    (hLoss : (s : ℝ) - (b : ℝ) ≤ (1 / 100 : ℝ) * (Real.log n / Real.log 2) + 2) :
    sparseNearRootRho ^ b * Real.exp ((13 / 40 : ℝ) * ((s : ℝ) - (b : ℝ))) ≤
      Real.exp (211 / 140) * n ^ (-(61 / 500) : ℝ) * (1 + Real.log n) ^ 12 := by
  let l := Real.log n
  let L := 1 + l
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hl : 0 ≤ l := Real.log_nonneg hn
  have hL : 0 < L := by dsimp only [L]; linarith
  have hTwo : (2 / 3 : ℝ) ≤ Real.log 2 := by
    linarith only [Real.log_two_gt_d9.le]
  have hTwo0 : 0 < Real.log 2 := (by norm_num : (0 : ℝ) < 2 / 3).trans_le hTwo
  obtain ⟨hRhoLower, hRhoUpper⟩ := sparseNearRoot_log_rho_bounds
  have hRhoNonpos : Real.log sparseNearRootRho ≤ 0 :=
    hRhoUpper.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hTwo0.le)
  have hMain :
      ((49 / 100 : ℝ) * (l / Real.log 2)) * Real.log sparseNearRootRho ≤
        -((49 / 100 : ℝ) * (13 / 50)) * l := by
    calc
      _ ≤ ((49 / 100 : ℝ) * (l / Real.log 2)) * (-(13 / 50 : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hRhoUpper (by positivity)
      _ = _ := by field_simp [hTwo0.ne']
  have hDepth :
      ((j : ℝ) + 2) * (-Real.log sparseNearRootRho) ≤ 12 * Real.log L + 6 / 7 := by
    calc
      _ ≤ ((j : ℝ) + 2) * (3 / 14) :=
        mul_le_mul_of_nonneg_left (neg_le_of_neg_le hRhoLower) (by positivity)
      _ ≤ _ := by change (j : ℝ) ≤ 56 * Real.log L + 2 at hj; linarith only [hj]
  have hMoment :
      (b : ℝ) * Real.log sparseNearRootRho ≤
        -((49 / 100 : ℝ) * (13 / 50)) * l + (12 * Real.log L + 6 / 7) := by
    calc
      _ ≤ ((49 / 100 : ℝ) * (l / Real.log 2) - (j : ℝ) - 2) * Real.log sparseNearRootRho :=
        mul_le_mul_of_nonpos_right hb hRhoNonpos
      _ = ((49 / 100 : ℝ) * (l / Real.log 2)) * Real.log sparseNearRootRho +
          ((j : ℝ) + 2) * (-Real.log sparseNearRootRho) := by ring
      _ ≤ _ := add_le_add hMain hDepth
  have hRatio : l / Real.log 2 ≤ (3 / 2) * l := by
    apply (div_le_iff₀ hTwo0).mpr
    have h := mul_le_mul_of_nonneg_right hTwo (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hl)
    linarith only [h]
  have hTail : (13 / 40 : ℝ) * ((s : ℝ) - (b : ℝ)) ≤
      (13 / 40 : ℝ) * ((1 / 100) * (3 / 2)) * l + 13 / 20 := by
    change (s : ℝ) - (b : ℝ) ≤ (1 / 100 : ℝ) * (l / Real.log 2) + 2 at hLoss
    linarith only [hLoss, hRatio]
  have hTotal : (b : ℝ) * Real.log sparseNearRootRho +
      (13 / 40 : ℝ) * ((s : ℝ) - (b : ℝ)) ≤
      (-(61 / 500) : ℝ) * l + 12 * Real.log L + 211 / 140 := by
    linarith only [hMoment, hTail, hl]
  calc
    _ = Real.exp ((b : ℝ) * Real.log sparseNearRootRho +
        (13 / 40 : ℝ) * ((s : ℝ) - (b : ℝ))) := by
      rw [Real.exp_add, mul_comm (b : ℝ) (Real.log sparseNearRootRho),
        ← Real.rpow_def_of_pos sparseNearRootRho_pos, Real.rpow_natCast]
    _ ≤ Real.exp ((-(61 / 500) : ℝ) * l + 12 * Real.log L + 211 / 140) :=
      Real.exp_le_exp.mpr hTotal
    _ = _ := by
      rw [Real.exp_add, Real.exp_add, mul_comm (-(61 / 500) : ℝ) l,
        mul_comm (12 : ℝ) (Real.log L)]
      change Real.exp (Real.log n * (-(61 / 500) : ℝ)) *
        Real.exp (Real.log L * (12 : ℝ)) * Real.exp (211 / 140) = _
      rw [← Real.rpow_def_of_pos hn0, ← Real.rpow_def_of_pos hL,
        show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      change _ = Real.exp (211 / 140) * n ^ (-(61 / 500) : ℝ) * L ^ 12
      ring

/-- The envelope in the verified Vaughan theorem on the standard near-root
band. The three exponents are at most `151/200`, `4/5` and `3/4`. -/
theorem sparseNearRoot_vaughan_envelope_le {n q : ℝ} (hn : 1 ≤ n)
    (hqLow : n ^ (49 / 100 : ℝ) ≤ q) (hqHigh : q ≤ Real.sqrt n) :
    n / Real.sqrt q + n ^ (4 / 5 : ℝ) + Real.sqrt (n * q) ≤ 3 * n ^ (4 / 5 : ℝ) := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hLower : n ^ (49 / 200 : ℝ) ≤ Real.sqrt q := by
    calc
      _ = Real.sqrt (n ^ (49 / 100 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
        norm_num
      _ ≤ _ := Real.sqrt_le_sqrt hqLow
  have hFirst : n / Real.sqrt q ≤ n ^ (4 / 5 : ℝ) := by
    calc
      _ ≤ n / n ^ (49 / 200 : ℝ) :=
        div_le_div_of_nonneg_left hn0.le (Real.rpow_pos_of_pos hn0 _) hLower
      _ = n ^ (151 / 200 : ℝ) := by
        calc
          _ = n ^ (1 : ℝ) / n ^ (49 / 200 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hThird : Real.sqrt (n * q) ≤ n ^ (4 / 5 : ℝ) := by
    calc
      _ ≤ Real.sqrt (n * Real.sqrt n) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqHigh hn0.le)
      _ = n ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        have hN : n * n ^ (1 / 2 : ℝ) = n ^ (3 / 2 : ℝ) := by
          calc
            _ = n ^ (1 : ℝ) * n ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hn0]; norm_num
        rw [hN, ← Real.rpow_mul hn0.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  linarith only [hFirst, hThird]

/-- The common standard half-width, selected-center density and squared
Vaughan envelope give exponent `489/500` for one denominator. -/
theorem sparseNearRoot_row_product {n q : ℝ} (hn : 0 < n) (hq : 0 < q)
    (A C L : ℝ) :
    (2 / (q * Real.sqrt n)) * (C * q * n ^ (-(61 / 500) : ℝ) * L ^ 12) *
        (A * n ^ (4 / 5 : ℝ) * L ^ 4) ^ 2 =
      2 * C * A ^ 2 * n ^ (489 / 500 : ℝ) * L ^ 20 := by
  have hPow : n ^ (-(61 / 500) : ℝ) * n ^ (4 / 5 : ℝ) * n ^ (4 / 5 : ℝ) /
      Real.sqrt n = n ^ (489 / 500 : ℝ) := by
    rw [← Real.rpow_add hn, ← Real.rpow_add hn, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]
    norm_num
  rw [← hPow]
  field_simp [hq.ne', (Real.sqrt_pos.2 hn).ne']

private theorem eventually_sparseNearRoot_log_weight_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (1 + Real.log (n : ℝ)) ^ d ≤ ε * (n : ℝ) ^ (1 / 500 : ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hSmall : Tendsto (fun n : ℕ =>
      Real.log (n : ℝ) ^ d / (n : ℝ) ^ (1 / 500 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (d : ℝ) (by norm_num : (0 : ℝ) < 1 / 500)
        ).tendsto_div_nhds_zero.comp hNat)
  have hScaled := hSmall.const_mul (C * 2 ^ d)
  simp only [mul_zero] at hScaled
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    hScaled.eventually_lt_const hε] with n hn hL hε'
  have hL' : 1 ≤ Real.log (n : ℝ) := hL
  have hPos : 0 < (n : ℝ) ^ (1 / 500 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hScale : C * 2 ^ d * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ (1 / 500 : ℝ) < ε := by
    simpa only [mul_div_assoc] using hε'
  calc
    _ ≤ C * (2 * Real.log (n : ℝ)) ^ d := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = C * 2 ^ d * (Real.log (n : ℝ)) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := ((div_lt_iff₀ hPos).mp hScale).le

/-- A family of up to power `1/50` times any fixed logarithmic power of
denominators preserves the strict one-denominator saving, regardless of the
denominators' odd parts. -/
theorem eventually_sparseNearRoot_sum_le {Crows Csize ε : ℝ} (hRows : 0 ≤ Crows)
    (hSize : 0 ≤ Csize) (hε : 0 < ε) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset ℕ) (energy : ℕ → ℝ),
      (Q.card : ℝ) ≤ Csize * (n : ℝ) ^ (1 / 50 : ℝ) * (1 + Real.log (n : ℝ)) ^ d →
      (∀ q ∈ Q, energy q ≤ Crows * (n : ℝ) ^ (489 / 500 : ℝ) *
        (1 + Real.log (n : ℝ)) ^ 20) →
      (∑ q ∈ Q, energy q) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_sparseNearRoot_log_weight_le (mul_nonneg hSize hRows) hε (d + 20)] with n hn hSmall
  intro Q energy hCount hEnergy
  let L := 1 + Real.log (n : ℝ)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRowNonneg : 0 ≤ Crows * (n : ℝ) ^ (489 / 500 : ℝ) * L ^ 20 := by positivity
  change Csize * Crows * L ^ (d + 20) ≤ ε * (n : ℝ) ^ (1 / 500 : ℝ) at hSmall
  calc
    _ ≤ ∑ _q ∈ Q, Crows * (n : ℝ) ^ (489 / 500 : ℝ) * L ^ 20 := sum_le_sum hEnergy
    _ = (Q.card : ℝ) * (Crows * (n : ℝ) ^ (489 / 500 : ℝ) * L ^ 20) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (Csize * (n : ℝ) ^ (1 / 50 : ℝ) * L ^ d) *
        (Crows * (n : ℝ) ^ (489 / 500 : ℝ) * L ^ 20) :=
      mul_le_mul_of_nonneg_right hCount hRowNonneg
    _ = (Csize * Crows * L ^ (d + 20)) * (n : ℝ) ^ (499 / 500 : ℝ) := by
      rw [pow_add]
      have hp : (n : ℝ) ^ (1 / 50 : ℝ) * (n : ℝ) ^ (489 / 500 : ℝ) =
          (n : ℝ) ^ (499 / 500 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      rw [← hp]
      ring
    _ ≤ (ε * (n : ℝ) ^ (1 / 500 : ℝ)) * (n : ℝ) ^ (499 / 500 : ℝ) :=
      mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hn0.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn0]; norm_num

/-- The sparse near-root saving also holds when the row bounds and the size
bound are measured using a common weight. -/
theorem eventually_weightedNearRoot_sum_le {Crows Csize ε : ℝ} (hRows : 0 ≤ Crows)
    (hSize : 0 ≤ Csize) (hε : 0 < ε) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset ℕ) (weight energy : ℕ → ℝ),
      (∀ q ∈ Q, 0 ≤ weight q) →
      (∑ q ∈ Q, weight q) ≤ Csize * (n : ℝ) ^ (1 / 50 : ℝ) *
        (1 + Real.log (n : ℝ)) ^ d →
      (∀ q ∈ Q, energy q ≤ weight q * (Crows * (n : ℝ) ^ (489 / 500 : ℝ) *
        (1 + Real.log (n : ℝ)) ^ 20)) →
      (∑ q ∈ Q, energy q) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_sparseNearRoot_log_weight_le (mul_nonneg hSize hRows) hε (d + 20)] with n hn hSmall
  intro Q weight energy _hWeight hCount hEnergy
  let L := 1 + Real.log (n : ℝ)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRowNonneg : 0 ≤ Crows * (n : ℝ) ^ (489 / 500 : ℝ) * L ^ 20 := by positivity
  change Csize * Crows * L ^ (d + 20) ≤ ε * (n : ℝ) ^ (1 / 500 : ℝ) at hSmall
  calc
    _ ≤ ∑ q ∈ Q, weight q * (Crows * (n : ℝ) ^ (489 / 500 : ℝ) * L ^ 20) := sum_le_sum hEnergy
    _ = (∑ q ∈ Q, weight q) * (Crows * (n : ℝ) ^ (489 / 500 : ℝ) * L ^ 20) := by
      rw [Finset.sum_mul]
    _ ≤ (Csize * (n : ℝ) ^ (1 / 50 : ℝ) * L ^ d) *
        (Crows * (n : ℝ) ^ (489 / 500 : ℝ) * L ^ 20) :=
      mul_le_mul_of_nonneg_right hCount hRowNonneg
    _ = (Csize * Crows * L ^ (d + 20)) * (n : ℝ) ^ (499 / 500 : ℝ) := by
      rw [pow_add]
      have hp : (n : ℝ) ^ (1 / 50 : ℝ) * (n : ℝ) ^ (489 / 500 : ℝ) =
          (n : ℝ) ^ (499 / 500 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      rw [← hp]
      ring
    _ ≤ (ε * (n : ℝ) ^ (1 / 500 : ℝ)) * (n : ℝ) ^ (499 / 500 : ℝ) :=
      mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hn0.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn0]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sparseNearRoot_late_tilt_le
#print axioms Goldbach.PrivateResearch.sparseNearRoot_visible_block_bounds
#print axioms Goldbach.PrivateResearch.sparseNearRoot_vaughan_envelope_le
#print axioms Goldbach.PrivateResearch.sparseNearRoot_row_product
#print axioms Goldbach.PrivateResearch.eventually_sparseNearRoot_sum_le
#print axioms Goldbach.PrivateResearch.eventually_weightedNearRoot_sum_le
