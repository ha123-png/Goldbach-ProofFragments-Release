import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import GuardedCofactorDifferences
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import SparseBinaryCollisionBudget

open Filter Finset
open scoped Asymptotics Topology

namespace Goldbach.PrivateResearch.FrozenFarey

open Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg (singular)

private theorem twice_card_add_three_le_of_odd_lt {S : Finset ℕ} {a : ℕ}
    (ha : 3 ≤ a) (haOdd : a % 2 = 1)
    (hS : ∀ p ∈ S, 3 ≤ p ∧ p % 2 = 1) (hMax : ∀ p ∈ S, p < a) :
    2 * S.card + 3 ≤ a := by
  have hCard : S.card ≤ ((a - 3) / 2) := by
    rw [← card_range ((a - 3) / 2)]
    apply card_le_card_of_injOn (fun p : ℕ => (p - 3) / 2)
    · intro p hp
      obtain ⟨hp₁, hp₂⟩ := hS p hp
      have hp₃ := hMax p hp
      exact mem_range.mpr (by omega)
    · intro p hp q hq heq
      obtain ⟨hp₁, hp₂⟩ := hS p hp
      obtain ⟨hq₁, hq₂⟩ := hS q hq
      dsimp only at heq
      omega
  omega

private theorem wallis_sq_step {x : ℝ} (hx : 0 ≤ x) :
    ((2 * x + 2) / (2 * x + 1)) ^ 2 * (4 * x + 1) ≤ 4 * (x + 1) + 1 := by
  have hd : 0 < 2 * x + 1 := by linarith only [hx]
  rw [div_pow, div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hd 2)).2
  have h : (4 * (x + 1) + 1) * (2 * x + 1) ^ 2 -
      (2 * x + 2) ^ 2 * (4 * x + 1) = 1 := by ring
  linarith only [h]

private theorem odd_factor_product_sq_le (S : Finset ℕ) :
    (∀ p ∈ S, 3 ≤ p ∧ p % 2 = 1) →
    (∏ p ∈ S, (1 + 1 / ((p : ℝ) - 2))) ^ 2 ≤ 4 * (S.card : ℝ) + 1 := by
  refine Finset.induction_on_max S (by simp) ?_
  intro a S hMax ih hAll
  have ha := hAll a (mem_insert_self a S)
  have hS : ∀ p ∈ S, 3 ≤ p ∧ p % 2 = 1 :=
    fun p hp => hAll p (mem_insert_of_mem hp)
  have hNot : a ∉ S := fun haS => (lt_irrefl a) (hMax a haS)
  have hSize : 2 * (S.card : ℝ) + 3 ≤ (a : ℝ) := by
    exact_mod_cast twice_card_add_three_le_of_odd_lt ha.1 ha.2 hS hMax
  have hSize' : 2 * (S.card : ℝ) + 1 ≤ (a : ℝ) - 2 := by linarith only [hSize]
  have hDen : 0 < 2 * (S.card : ℝ) + 1 := by positivity
  have haPos : 0 < (a : ℝ) - 2 := hDen.trans_le hSize'
  have hFactor : 1 + 1 / ((a : ℝ) - 2) ≤
      (2 * (S.card : ℝ) + 2) / (2 * (S.card : ℝ) + 1) := by
    calc
      _ ≤ 1 + 1 / (2 * (S.card : ℝ) + 1) :=
        add_le_add_right (one_div_le_one_div_of_le hDen hSize') 1
      _ = _ := by
        apply (eq_div_iff hDen.ne').mpr
        rw [add_mul, one_mul, div_mul_cancel₀ _ hDen.ne'] <;> ring
  have hFactorSq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 1 / ((a : ℝ) - 2)) hFactor 2
  rw [prod_insert hNot, mul_pow, card_insert_of_notMem hNot, Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul hFactorSq (ih hS) (sq_nonneg _) (by positivity)).trans
    (wallis_sq_step (Nat.cast_nonneg S.card))

/-- A Wallis-type bound for the factor occurring in the unconditional
short-shift sieve. It includes differences with no odd prime factor. -/
theorem shortShift_singular_sq_le_odd_card (h : ℕ) :
    singular h ^ 2 ≤
      4 * ((h.primeFactors.filter fun p => 2 < p).card : ℝ) + 1 := by
  unfold singular
  apply odd_factor_product_sq_le
  intro p hp
  obtain ⟨hpF, hpGt⟩ := mem_filter.mp hp
  have hpPr := Nat.prime_of_mem_primeFactors hpF
  exact ⟨hpGt, hpPr.eq_two_or_odd.resolve_left (ne_of_gt hpGt)⟩

/-- The pointwise sieve multiplier is only of square-root logarithmic size. -/
theorem shortShift_singular_le_sqrt_log {h : ℕ} (hh : 0 < h) :
    singular h ≤ Real.sqrt (4 * (Nat.log 2 h : ℝ) + 1) := by
  have hPow : (2 : ℕ) ^ h.primeFactors.card ≤ h := by
    calc
      _ ≤ ∏ p ∈ h.primeFactors, p := by
        simpa only [Finset.prod_const] using
          (Finset.prod_le_prod' (s := h.primeFactors) (f := fun _ => (2 : ℕ)) (g := id)
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le))
      _ ≤ h := Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h)
  have hCard : (h.primeFactors.filter fun p => 2 < p).card ≤ Nat.log 2 h :=
    (card_filter_le _ _).trans ((Nat.le_log_iff_pow_le Nat.one_lt_two hh.ne').2 hPow)
  have hCardR : (((h.primeFactors.filter fun p => 2 < p).card : ℕ) : ℝ) ≤ Nat.log 2 h :=
    Nat.cast_le.mpr hCard
  apply Real.le_sqrt_of_sq_le
  exact (shortShift_singular_sq_le_odd_card h).trans (by linarith only [hCardR])

private theorem retained_mass_le_shortShift_count (n h : ℕ) :
    retainedPrimeDifferenceMass n h ≤
      ((((Ico h (h + (n + 1))).filter
        (fun t => Nat.Prime t ∧ Nat.Prime (t - h))).card : ℝ)) * (Real.log (n + 1)) ^ 2 := by
  classical
  let A := (cubeRetainedPrimes n).filter fun p => p + h ∈ cubeRetainedPrimes n
  let T := (Ico h (h + (n + 1))).filter fun t => Nat.Prime t ∧ Nat.Prime (t - h)
  have hpMem {p : ℕ} (hp : p ∈ cubeRetainedPrimes n) : p ≤ n ∧ p.Prime := by
    obtain ⟨hr, hp', _⟩ := mem_filter.mp hp
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hr), hp'⟩
  have hCard : A.card ≤ T.card := by
    apply card_le_card_of_injOn (fun p : ℕ => p + h)
    · intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
      obtain ⟨hpN, hpP⟩ := hpMem hp₁
      obtain ⟨_, hphP⟩ := hpMem hp₂
      have hI : p + h ∈ Ico h (h + (n + 1)) := mem_Ico.mpr (by omega)
      exact mem_filter.mpr ⟨hI, hphP, by simpa only [Nat.add_sub_cancel] using hpP⟩
    · intro p _ q _ heq
      exact Nat.add_right_cancel heq
  have hLog {p : ℕ} (hp : p ∈ cubeRetainedPrimes n) : Real.log p ≤ Real.log (n + 1) := by
    obtain ⟨hpN, hpP⟩ := hpMem hp
    exact Real.log_le_log (Nat.cast_pos.mpr hpP.pos) (by exact_mod_cast hpN.trans (Nat.le_succ n))
  have hLog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by positivity)
  calc
    _ = ∑ p ∈ A, Real.log p * Real.log (p + h : ℕ) := by
      unfold retainedPrimeDifferenceMass A
      rw [sum_filter]
    _ ≤ ∑ _p ∈ A, (Real.log ((n : ℝ) + 1)) ^ 2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
      rw [pow_two]
      exact mul_le_mul (hLog hp₁) (hLog hp₂) (Real.log_natCast_nonneg _) hLog0
    _ ≤ (T.card : ℝ) * (Real.log ((n : ℝ) + 1)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (sq_nonneg _)

/-- `Goldbach.ShortShift.pairs` from `L-goldbach-binary-shift-short-mixed-energy`
at `H = n + 1` and `b = 0` controls the frozen log-weighted pair count,
uniformly in the positive even shift. -/
theorem eventually_retainedPrimeDifferenceMass_le_sqrt_log :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0 < h → 2 ∣ h →
      retainedPrimeDifferenceMass n h ≤
        4114 * ((n : ℝ) + 1) * Real.sqrt (4 * (Nat.log 2 h : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := Goldbach.ShortShift.pairs
  filter_upwards [eventually_ge_atTop N] with n hn
  intro h hh he
  have hs := hN (n + 1) (hn.trans (Nat.le_succ n)) h 0 hh he
  simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one] at hs
  exact (retained_mass_le_shortShift_count n h).trans (hs.trans
    (mul_le_mul_of_nonneg_left (shortShift_singular_le_sqrt_log hh) (by positivity)))

private theorem retainedMass_nonneg (n h : ℕ) : 0 ≤ retainedPrimeDifferenceMass n h := by
  classical
  unfold retainedPrimeDifferenceMass
  apply sum_nonneg
  intro p _
  split
  · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · exact le_rfl

/-- The sum includes both signs of each nonzero shift, weighted by `k⁻⁸`
for every choice with a repeated or nearby exponent. -/
theorem eventually_retainedPrimeCollisionPairing_le :
    ∀ᶠ n : ℕ in atTop, ∀ k R : ℕ, 0 < k →
      sparseBinaryCollisionPairing k R (retainedPrimeDifferenceMass n) ≤
        81920 * 4114 * ((n : ℝ) + 1) * ((R : ℝ) + 1) / Real.sqrt (k : ℝ) := by
  filter_upwards [eventually_retainedPrimeDifferenceMass_le_sqrt_log] with n hN
  intro k R hk
  exact sparseBinaryCollisionPairing_le_of_sieve n k R hk _ (by norm_num) hN

/-- Any neighborhood of width `o(√k)` has negligible nonzero collision mass. -/
theorem isLittleO_retainedPrimeCollisionPairing {k R : ℕ → ℕ}
    (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => ((R n : ℝ) + 1) / Real.sqrt (k n : ℝ)) atTop (𝓝 0)) :
    (fun n => sparseBinaryCollisionPairing (k n) (R n) (retainedPrimeDifferenceMass n))
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hAbs (n h : ℕ) : |retainedPrimeDifferenceMass n h| = retainedPrimeDifferenceMass n h :=
    abs_of_nonneg (retainedMass_nonneg n h)
  have h := isLittleO_sparseBinaryCollisionPairing_abs_of_sieve hk hr retainedPrimeDifferenceMass
    (C := 4114) (by norm_num)
    (by simpa only [hAbs] using eventually_retainedPrimeDifferenceMass_le_sqrt_log)
  simpa only [hAbs] using h

/-- A fixed neighborhood, including `R = 0` for repetitions, in the frozen packet. -/
theorem isLittleO_frozenPrimeCollisionPairing_const (R : ℕ) :
    (fun n => sparseBinaryCollisionPairing (max 1 (Nat.log 2 n / 2)) R
      (retainedPrimeDifferenceMass n)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  let k (n : ℕ) := max 1 (Nat.log 2 n / 2)
  have hk : ∀ n, 0 < k n := fun _ => Nat.zero_lt_one.trans_le (le_max_left ..)
  have hkTop : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (2 * b))] with n hn
    have hb : 2 * b ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    dsimp only [k]
    omega
  have hSqrt : Tendsto (fun n => Real.sqrt (k n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hkTop)
  exact isLittleO_retainedPrimeCollisionPairing (k := k) (R := fun _ => R) hk
    (hSqrt.const_div_atTop ((R : ℝ) + 1))

/-- The same budget controls absolute deviations from any nonnegative model
obeying the same pointwise bound on positive even shifts. -/
theorem isLittleO_retainedPrimeCollisionDeviation_of_model {k R : ℕ → ℕ}
    (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => ((R n : ℝ) + 1) / Real.sqrt (k n : ℝ)) atTop (𝓝 0))
    (M : ℕ → ℕ → ℝ)
    (hM : ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0 < h → 2 ∣ h →
      0 ≤ M n h ∧ M n h ≤ 4114 * ((n : ℝ) + 1) * Real.sqrt (4 * (Nat.log 2 h : ℝ) + 1)) :
    (fun n => sparseBinaryCollisionPairing (k n) (R n)
      (fun h => |retainedPrimeDifferenceMass n h - M n h|))
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply isLittleO_sparseBinaryCollisionPairing_abs_of_sieve hk hr
    (fun n h => retainedPrimeDifferenceMass n h - M n h) (C := 4114) (by norm_num)
  filter_upwards [eventually_retainedPrimeDifferenceMass_le_sqrt_log, hM] with n hP hMn
  intro h hh he
  obtain ⟨hM0, hMupper⟩ := hMn h hh he
  have hP0 := retainedMass_nonneg n h
  have hPupper := hP h hh he
  exact abs_le.mpr ⟨by linarith only [hMupper, hP0], by linarith only [hPupper, hM0]⟩

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.shortShift_singular_le_sqrt_log
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_retainedPrimeDifferenceMass_le_sqrt_log
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_retainedPrimeCollisionPairing_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.isLittleO_frozenPrimeCollisionPairing_const
#print axioms Goldbach.PrivateResearch.FrozenFarey.isLittleO_retainedPrimeCollisionDeviation_of_model
