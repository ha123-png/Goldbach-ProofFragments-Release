import TwoModulusVaughanError
import NearRootVaughanTypeI
import DivisorGrowthOriginalSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter OAI.Problem337
open scoped ArithmeticFunction

namespace Goldbach.PrivateResearch

private theorem eventually_nearRoot_cutoff_one_vaughan_budget :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ ∀ (q W : ℕ),
      0 < W → (W : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) →
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) →
      let V : ℕ := ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊
      let L := 1 + Real.log (2 * (n : ℝ))
      let B := fun R : ℝ => (n / (q : ℝ) + R + q) + (q.divisors.card : ℝ) *
        ((n / (q : ℝ)) * (q.divisors.card : ℝ) + R + q)
      0 < q ∧ 2 * W * q ≤ n ∧
        ((q * W).primeFactors.card : ℝ) * Real.log (n : ℝ) + (V : ℝ) * Real.log (V : ℝ) +
          32 * (W : ℝ) * (W.divisors.card : ℝ) * L ^ 2 * B 1 +
          16 * (W : ℝ) * (W.divisors.card : ℝ) * L ^ 2 * B V ≤ (n : ℝ) ^ (139 / 250 : ℝ) := by
  obtain ⟨K, hK, hDivisors⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 1000) (by norm_num)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp hNat).eventually_ge_atTop K
  have hAbsorb := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp hNat).eventually_ge_atTop 1154
  have hLog := eventually_logScale_le_rpow (ε := 1 / 1000) (a := 1) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow, hAbsorb, hLog]
    with n hn hGrowN hAbsorbN hLogN
  refine ⟨hn, ?_⟩
  intro q W hW hWS hqlo hqhi V L B
  let S := (n : ℝ) ^ (1 / 1000 : ℝ)
  let P := (n : ℝ) ^ (21 / 40 : ℝ)
  let L₀ := 1 + Real.log (n : ℝ)
  let D : ℝ := q.divisors.card
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hL₀ : 1 ≤ L₀ := le_add_of_nonneg_right (Real.log_nonneg hnR)
  have hL₀S : L₀ ≤ S := by simpa only [one_mul] using hLogN
  have hS : 1 ≤ S := hL₀.trans hL₀S
  have hP : 1 ≤ P := Real.one_le_rpow hnR (by norm_num)
  have hqR : (0 : ℝ) < q :=
    (div_pos (Real.sqrt_pos.mpr hn₀) (pow_pos (zero_lt_one.trans_le hL₀) 8)).trans_le hqlo
  have hq : 0 < q := Nat.cast_pos.mp hqR
  have hRootP : Real.sqrt (n : ℝ) ≤ P := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hPn : P ≤ n := by
    exact (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (21 / 40 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hqn : q ≤ n := Nat.cast_le.mp (hqhi.trans (hRootP.trans hPn))
  have hH : 2 * W * q ≤ n := by
    have hTwo := (by norm_num : (2 : ℝ) ≤ 1154).trans hAbsorbN
    have hBound : 2 * (W : ℝ) * q ≤ n := calc
      _ ≤ 2 * S * Real.sqrt (n : ℝ) := by
        gcongr
      _ = 2 * (n : ℝ) ^ (501 / 1000 : ℝ) := by
        dsimp only [S]
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn₀]
        norm_num
      _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (501 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hTwo (by positivity)
      _ = (n : ℝ) ^ (263 / 500 : ℝ) := by rw [← Real.rpow_add hn₀]; norm_num
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (263 / 500 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    exact_mod_cast hBound
  have hTau (d : ℕ) (hd : 0 < d) (hdn : d ≤ n) : (d.divisors.card : ℝ) ≤ S ^ 2 := calc
    _ ≤ K * (d : ℝ) ^ (1 / 1000 : ℝ) := hDivisors d hd.ne'
    _ ≤ S * S := mul_le_mul hGrowN
      (Real.rpow_le_rpow (Nat.cast_nonneg d) (Nat.cast_le.mpr hdn) (by norm_num))
      (by positivity) (zero_le_one.trans hS)
    _ = S ^ 2 := (pow_two S).symm
  have hD : D ≤ S ^ 2 := hTau q hq hqn
  have hnq : (n : ℝ) / q ≤ Real.sqrt (n : ℝ) * L₀ ^ 8 := by
    apply (div_le_iff₀ hqR).mpr
    calc
      (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by rw [← pow_two, Real.sq_sqrt hn₀.le]
      _ ≤ Real.sqrt (n : ℝ) * ((q : ℝ) * L₀ ^ 8) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < L₀ ^ 8)).mp hqlo) (by positivity)
      _ = _ := by ring
  have hnqD : ((n : ℝ) / q) * D ≤ P := calc
    _ ≤ Real.sqrt (n : ℝ) * S ^ 8 * S ^ 2 :=
      mul_le_mul (hnq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hL₀) hL₀S 8) (by positivity))) hD
        (by positivity) (by positivity)
    _ = Real.sqrt (n : ℝ) * S ^ 10 := by ring
    _ = (n : ℝ) ^ (51 / 100 : ℝ) := by
      dsimp only [S]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
      norm_num
    _ ≤ P := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hD₁ : 1 ≤ D := by
    have hPos : 1 ≤ q.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd q, hq.ne'⟩⟩
    change (1 : ℝ) ≤ q.divisors.card
    exact_mod_cast hPos
  have hnqP : (n : ℝ) / q ≤ P :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ (n : ℝ) / q) hD₁).trans hnqD
  have hVP : (V : ℝ) ≤ P := Nat.floor_le (by positivity)
  have hB (R : ℝ) (hR : R ≤ P) : B R ≤ 6 * (P * S ^ 2) := by
    have hFirst : (n : ℝ) / q + R + q ≤ 3 * P := by linarith only [hnqP, hR, hqhi.trans hRootP]
    have hSecond : ((n : ℝ) / q) * D + R + q ≤ 3 * P := by
      linarith only [hnqD, hR, hqhi.trans hRootP]
    have hPS : P ≤ P * S ^ 2 := le_mul_of_one_le_right (zero_le_one.trans hP) (one_le_pow₀ hS)
    calc
      B R ≤ 3 * P + D * (3 * P) :=
        add_le_add hFirst (mul_le_mul_of_nonneg_left hSecond (by positivity))
      _ ≤ 3 * (P * S ^ 2) + S ^ 2 * (3 * P) := by gcongr
      _ = 6 * (P * S ^ 2) := by ring
  have hL : 0 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonneg (by linarith only [hnR] : (1 : ℝ) ≤ 2 * n)]
  have hLS : L ≤ 2 * S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL₀S (by norm_num : (0 : ℝ) ≤ 2))
    dsimp only [L, L₀]
    rw [Real.log_mul (by norm_num) hn₀.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_nonneg hnR]
  have hTauW : (W.divisors.card : ℝ) ≤ S :=
    (Nat.cast_le.mpr (Nat.card_divisors_le_self W)).trans hWS
  have hTypeI (R : ℝ) (hR₀ : 0 ≤ R) (hR : R ≤ P) :
      (W : ℝ) * (W.divisors.card : ℝ) * L ^ 2 * B R ≤ 24 * (P * S ^ 6) := calc
    _ ≤ S * S * (2 * S) ^ 2 * (6 * (P * S ^ 2)) := by
      have hBR : 0 ≤ B R := by dsimp only [B]; positivity
      gcongr
      exact hB R hR
    _ = _ := by ring
  have hLogS : Real.log (n : ℝ) ≤ S := by
    have : 1 + Real.log (n : ℝ) ≤ S := hL₀S
    linarith only [this]
  have hMass : ((q * W).primeFactors.card : ℝ) * Real.log (n : ℝ) ≤ P * S ^ 6 := by
    have hM : 0 < q * W := Nat.mul_pos hq hW
    have hMn : q * W ≤ n := by
      rw [Nat.mul_comm q W]
      exact (Nat.mul_le_mul_right q (by omega : W ≤ 2 * W)).trans hH
    have hPrimeFactors : ((q * W).primeFactors.card : ℝ) ≤ ((q * W).divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card fun p hp =>
        Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hM.ne'⟩)
    calc
      _ ≤ S ^ 2 * S := mul_le_mul (hPrimeFactors.trans (hTau (q * W) hM hMn))
        hLogS (Real.log_nonneg hnR) (by positivity)
      _ = S ^ 3 := by ring
      _ ≤ S ^ 6 := pow_le_pow_right₀ hS (by norm_num)
      _ ≤ P * S ^ 6 := le_mul_of_one_le_left (by positivity) hP
  have hInitial : (V : ℝ) * Real.log (V : ℝ) ≤ P * S ^ 6 := by
    have hV : 0 < (V : ℝ) := by
      apply Nat.cast_pos.mpr
      apply Nat.le_floor
      simpa only [Nat.cast_one] using hP
    calc
      _ ≤ P * S := mul_le_mul hVP ((Real.log_le_log hV (hVP.trans hPn)).trans hLogS)
        (Real.log_natCast_nonneg V) (zero_le_one.trans hP)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using (pow_le_pow_right₀ hS (by norm_num : 1 ≤ 6)))
        (zero_le_one.trans hP)
  have hFirst := hTypeI 1 zero_le_one hP
  have hSecond := hTypeI (V : ℝ) (Nat.cast_nonneg V) hVP
  refine ⟨hq, hH, ?_⟩
  calc
    _ ≤ 1154 * (P * S ^ 6) := by linarith only [hMass, hInitial, hFirst, hSecond]
    _ = 1154 * (n : ℝ) ^ (531 / 1000 : ℝ) := by
      dsimp only [P, S]
      rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
      norm_num
    _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (531 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hAbsorbN (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

private theorem nearRoot_arc_inverse_square {n a q : ℕ} {t : ℝ}
    (hq : 0 < q) (hqhi : (q : ℝ) ≤ Real.sqrt (n : ℝ))
    (hApprox : |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ))) :
    |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine hApprox.trans (one_div_le_one_div_of_le (pow_pos hqR 2) ?_)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left hqhi hqR.le

/-- The near-root Type II approximation with `U = 1` is uniform over all
extra moduli at most `n ^ (1 / 1000)`. -/
theorem eventually_nearRoot_unit_vaughan_error_cutoff_one :
    ∀ᶠ n : ℕ in atTop, ∀ (a q W : ℕ) (t : ℝ),
      0 < W → (W : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) →
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) → a.Coprime q →
      |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) →
      let V : ℕ := ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊
      let I := Finset.Ioc 0 n
      let w := fun k : ℕ => RealPhase.phase (t * k)
      ‖Vaughan.weightedSum I w Λ - Vaughan.weightedSum (I.filter fun k => k.Coprime (q * W)) w
        (Vaughan.typeIICoefficient 1 * Vaughan.longPart V Λ)‖ ≤ (n : ℝ) ^ (139 / 250 : ℝ) := by
  filter_upwards [eventually_nearRoot_cutoff_one_vaughan_budget] with n hBudget
  intro a q W t hW hWS hqlo hqhi ha hApprox V I w
  obtain ⟨hq, hH, hB⟩ := hBudget.2 q W hW hWS hqlo hqhi
  have hRaw := norm_vaughan_sum_sub_coprime_product_typeII_le n 1 V hBudget.1 hq hW ha hH
    (nearRoot_arc_inverse_square hq hqhi hApprox)
  simp only [Nat.cast_one, one_mul] at hRaw
  exact hRaw.trans hB

/-- With only the auxiliary sieve, the coefficients are fixed once `n` and
`W` are fixed. The rational approximation still determines where the estimate holds. -/
theorem eventually_nearRoot_unit_vaughan_error_cutoff_one_auxOnly :
    ∀ᶠ n : ℕ in atTop, ∀ (a q W : ℕ) (t : ℝ),
      0 < W → (W : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) →
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) → a.Coprime q →
      |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) →
      let V : ℕ := ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊
      let I := Finset.Ioc 0 n
      let w := fun k : ℕ => RealPhase.phase (t * k)
      ‖Vaughan.weightedSum I w Λ - Vaughan.weightedSum (I.filter fun k => k.Coprime W) w
        (Vaughan.typeIICoefficient 1 * Vaughan.longPart V Λ)‖ ≤ (n : ℝ) ^ (139 / 250 : ℝ) := by
  filter_upwards [eventually_nearRoot_cutoff_one_vaughan_budget] with n hBudget
  intro a q W t hW hWS hqlo hqhi ha hApprox V I w
  obtain ⟨hq, hH, hB⟩ := hBudget.2 q W hW hWS hqlo hqhi
  have hRaw := norm_vaughan_sum_sub_coprime_aux_typeII_le n 1 V hBudget.1 hq hW ha hH
    (nearRoot_arc_inverse_square hq hqhi hApprox)
  have hFactors : (W.primeFactors.card : ℝ) ≤ ((q * W).primeFactors.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Nat.primeFactors_mono (dvd_mul_left W q)
      (Nat.mul_pos hq hW).ne'))
  have hCost (R : ℝ) (hR : 0 ≤ R) : (n : ℝ) / q + R + q ≤
      (n : ℝ) / q + R + q + (q.divisors.card : ℝ) *
        (((n : ℝ) / q) * (q.divisors.card : ℝ) + R + q) :=
    le_add_of_nonneg_right (by positivity)
  simp only [Nat.cast_one, one_mul] at hRaw
  refine hRaw.trans (le_trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) ?_) hB)
  · exact mul_le_mul_of_nonneg_right hFactors (Real.log_natCast_nonneg n)
  · exact mul_le_mul_of_nonneg_left (hCost 1 zero_le_one) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hCost (V : ℝ) (Nat.cast_nonneg V)) (by positivity)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_unit_vaughan_error_cutoff_one
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_unit_vaughan_error_cutoff_one_auxOnly
