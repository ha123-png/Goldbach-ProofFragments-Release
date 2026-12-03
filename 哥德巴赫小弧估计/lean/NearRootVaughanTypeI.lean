module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch

theorem eventually_logScale_le_rpow {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1 + Real.log (n : ℝ) ≤ a * (n : ℝ) ^ ε := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (isLittleO_log_rpow_atTop hε).bound (half_pos ha)
  have hGrowth := ((tendsto_rpow_atTop hε).comp hNat).eventually_ge_atTop (2 / a)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hNat.eventually hLog, hGrowth] with n hn h hG
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Real.log_nonneg hnR),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)] at h
  have hOne := (div_le_iff₀ ha).mp hG
  change 2 ≤ (n : ℝ) ^ ε * a at hOne
  linarith only [h, hOne]

/- The hypotheses for first and second are the numeric upper bounds from
OAI.Problem337.VaughanHyperbolic.first_typeI_normalized_bound and
second_typeI_normalized_bound. -/
private theorem eventually_nearRootVaughanTypeI_of_cutoffs :
    ∀ᶠ n : ℕ in atTop, ∀ q U V : ℕ,
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) →
      (U : ℝ) ≤ (n : ℝ) ^ (11 / 20 : ℝ) →
      ((U * V : ℕ) : ℝ) ≤ (n : ℝ) ^ (11 / 20 : ℝ) →
      ∀ first second : ℝ,
      let W := 1 + Real.log (2 * (n : ℝ))
      first ≤ 16 * W ^ 2 * ((n : ℝ) / q + U + q) →
      second ≤ 8 * W ^ 2 * ((n : ℝ) / q + ((U * V : ℕ) : ℝ) + q) →
      first + second ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (14 / 25 : ℝ) := by
  have hSmall := eventually_logScale_le_rpow (ε := 1 / 160) (a := 1)
    (by norm_num) (by norm_num)
  have hLarge := eventually_logScale_le_rpow (ε := 1 / 200) (a := 1 / 25)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hSmall, hLarge] with n hn hLog hLog'
  intro q U V hqlo hqhi hUP hUVP first second W hFirst hSecond
  let L := 1 + Real.log (n : ℝ)
  let P := (n : ℝ) ^ (11 / 20 : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_nonneg hnR]
  have hL8 : L ^ 8 ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    calc
      _ ≤ (1 * (n : ℝ) ^ (1 / 160 : ℝ)) ^ 8 := pow_le_pow_left₀ hL.le hLog 8
      _ = _ := by rw [one_mul, ← Real.rpow_mul_natCast hn₀.le]; norm_num
  have hW : 0 ≤ W := by
    dsimp [W]
    linarith [Real.log_nonneg (by linarith only [hnR] : (1 : ℝ) ≤ 2 * n)]
  have hWL : W ≤ 2 * L := by
    dsimp [W, L]
    rw [Real.log_mul (by norm_num) hn₀.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_nonneg hnR]
  have hW2 : 72 * W ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) := by
    have hW' := hWL.trans (mul_le_mul_of_nonneg_left hLog' (by norm_num : (0 : ℝ) ≤ 2))
    calc
      _ ≤ 72 * (2 * (1 / 25 * (n : ℝ) ^ (1 / 200 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hW' 2) (by norm_num)
      _ = (288 / 625 : ℝ) * ((n : ℝ) ^ (1 / 200 : ℝ)) ^ 2 := by ring
      _ = (288 / 625 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_mul_natCast hn₀.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hS : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn₀
  have hqR : 0 < (q : ℝ) := (div_pos hS (pow_pos hL 8)).trans_le hqlo
  have hsMul : Real.sqrt (n : ℝ) ≤ (q : ℝ) * L ^ 8 := (div_le_iff₀ (pow_pos hL 8)).mp hqlo
  have hnq : (n : ℝ) / q ≤ P := by
    calc
      _ ≤ Real.sqrt (n : ℝ) * L ^ 8 := by
        apply (div_le_iff₀ hqR).mpr
        calc
          (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
            rw [← pow_two, Real.sq_sqrt hn₀.le]
          _ ≤ Real.sqrt (n : ℝ) * ((q : ℝ) * L ^ 8) :=
            mul_le_mul_of_nonneg_left hsMul hS.le
          _ = _ := by ring
      _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hL8 hS.le
      _ = P := by dsimp only [P]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]; norm_num
  have hqP : (q : ℝ) ≤ P := hqhi.trans (by
    dsimp only [P]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hBoundFirst : (n : ℝ) / q + U + q ≤ 3 * P := by linarith only [hnq, hUP, hqP]
  have hBoundSecond : (n : ℝ) / q + ((U * V : ℕ) : ℝ) + q ≤ 3 * P := by
    linarith only [hnq, hUVP, hqP]
  calc
    _ ≤ 16 * W ^ 2 * ((n : ℝ) / q + U + q) +
        8 * W ^ 2 * ((n : ℝ) / q + ((U * V : ℕ) : ℝ) + q) := add_le_add hFirst hSecond
    _ ≤ 16 * W ^ 2 * (3 * P) + 8 * W ^ 2 * (3 * P) :=
      add_le_add (mul_le_mul_of_nonneg_left hBoundFirst (by positivity))
        (mul_le_mul_of_nonneg_left hBoundSecond (by positivity))
    _ = (72 * W ^ 2) * P := by ring
    _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) * P :=
      mul_le_mul_of_nonneg_right hW2 (by positivity)
    _ = _ := by dsimp only [P]; rw [mul_assoc, ← Real.rpow_add hn₀]; norm_num

/-- The symmetric cutoff gives the two Type I bounds for the earlier split. -/
theorem eventually_nearRootVaughanTypeI :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) →
      ∀ first second : ℝ,
      let U : ℕ := ⌊(n : ℝ) ^ (11 / 40 : ℝ)⌋₊
      let W := 1 + Real.log (2 * (n : ℝ))
      first ≤ 16 * W ^ 2 * ((n : ℝ) / q + U + q) →
      second ≤ 8 * W ^ 2 * ((n : ℝ) / q + ((U * U : ℕ) : ℝ) + q) →
      first + second ≤ (n : ℝ) ^ (14 / 25 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nearRootVaughanTypeI_of_cutoffs]
    with n hn hBound
  intro q hqlo hqhi first second U W hFirst hSecond
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (U : ℝ) ≤ (n : ℝ) ^ (11 / 40 : ℝ) := Nat.floor_le (by positivity)
  have hUP := hU.trans (Real.rpow_le_rpow_of_exponent_le hnR
    (by norm_num : (11 / 40 : ℝ) ≤ 11 / 20))
  have hUUP : ((U * U : ℕ) : ℝ) ≤ (n : ℝ) ^ (11 / 20 : ℝ) := by
    rw [Nat.cast_mul, ← pow_two]
    calc
      _ ≤ ((n : ℝ) ^ (11 / 40 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU 2
      _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  exact (hBound q U U hqlo hqhi hUP hUUP first second hFirst hSecond).trans
    (mul_le_of_le_one_left (by positivity) (by norm_num))

/-- For the asymmetric cutoff, the initial Mangoldt segment fits in the same
budget as the two Type I terms. -/
theorem eventually_asymmetricNearRootVaughanTypeI :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) →
      ∀ first second : ℝ,
      let U : ℕ := ⌊(n : ℝ) ^ (1 / 40 : ℝ)⌋₊
      let V : ℕ := ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊
      let W := 1 + Real.log (2 * (n : ℝ))
      first ≤ 16 * W ^ 2 * ((n : ℝ) / q + U + q) →
      second ≤ 8 * W ^ 2 * ((n : ℝ) / q + ((U * V : ℕ) : ℝ) + q) →
      first + second + (V : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (14 / 25 : ℝ) := by
  have hInitial := eventually_logScale_le_rpow (ε := 7 / 200) (a := 1 / 2)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nearRootVaughanTypeI_of_cutoffs,
    hInitial] with n hn hBound hLog
  intro q hqlo hqhi first second U V W hFirst hSecond
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hU : (U : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
  have hV : (V : ℝ) ≤ (n : ℝ) ^ (21 / 40 : ℝ) := Nat.floor_le (by positivity)
  have hUP := hU.trans (Real.rpow_le_rpow_of_exponent_le hnR
    (by norm_num : (1 / 40 : ℝ) ≤ 11 / 20))
  have hUVP : ((U * V : ℕ) : ℝ) ≤ (n : ℝ) ^ (11 / 20 : ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (21 / 40 : ℝ) :=
        mul_le_mul hU hV (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hLog' : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (7 / 200 : ℝ) := by
    linarith only [hLog]
  have hVLog : (V : ℝ) * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (14 / 25 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (21 / 40 : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (7 / 200 : ℝ)) :=
        mul_le_mul hV hLog' (Real.log_nonneg hnR) (by positivity)
      _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (21 / 40 : ℝ) * (n : ℝ) ^ (7 / 200 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  linarith only [hBound q U V hqlo hqhi hUP hUVP first second hFirst hSecond, hVLog]

/-- The hyperbolic support and the long cutoff on the second factor make the
first factor short in the asymmetric split. -/
theorem asymmetricVaughanTypeIID_le {n d m : ℕ} (hn : 0 < n)
    (hm : ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ < m) (hdm : d * m ≤ n) :
    (d : ℝ) ≤ (n : ℝ) ^ (19 / 40 : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let v := (n : ℝ) ^ (21 / 40 : ℝ)
  have hv : 0 < v := Real.rpow_pos_of_pos hn₀ _
  have hm' : v < (m : ℝ) := (Nat.lt_floor_add_one v).trans_le (by exact_mod_cast hm)
  have hprod : (d : ℝ) * m ≤ n := by exact_mod_cast hdm
  calc
    _ ≤ (n : ℝ) / v := (le_div_iff₀ hv).mpr
      ((mul_le_mul_of_nonneg_left hm'.le (Nat.cast_nonneg d)).trans hprod)
    _ = (n : ℝ) ^ (1 : ℝ) / v := by rw [Real.rpow_one]
    _ = _ := by dsimp only [v]; rw [← Real.rpow_sub hn₀]; norm_num

/-- Even after the prefix shifts of depth `log₂(n) / 100`, the short factor
is strictly less than the denominator throughout the near-root range. -/
theorem eventually_asymmetricVaughanShortFactor :
    ∀ᶠ n : ℕ in atTop, ∀ q d : ℕ,
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (d : ℝ) ≤ (n : ℝ) ^ (19 / 40 : ℝ) →
      2 ^ (Nat.log 2 n / 100) * d < q := by
  have hLog := eventually_logScale_le_rpow (ε := 1 / 800) (a := 1)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLog] with n hn hLogN
  intro q d hq hd
  let J := Nat.log 2 n / 100
  let L := 1 + Real.log (n : ℝ)
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hnR
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_nonneg hnR.le]
  have hL8 : L ^ 8 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
    calc
      _ ≤ (1 * (n : ℝ) ^ (1 / 800 : ℝ)) ^ 8 := pow_le_pow_left₀ hL.le hLogN 8
      _ = _ := by rw [one_mul, ← Real.rpow_mul_natCast hn₀.le]; norm_num
  have hJ : J * 100 ≤ Nat.log 2 n := Nat.div_mul_le_self _ _
  have hPow : (2 : ℕ) ^ (J * 100) ≤ n :=
    (pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2) hJ).trans
      (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hPowR : ((2 : ℝ) ^ J) ^ 100 ≤ (n : ℝ) := by
    rw [← pow_mul]
    exact_mod_cast hPow
  have hPhase : (2 : ℝ) ^ J ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ ((2 : ℝ) ^ J) ^ 100)
      hPowR (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (2 : ℝ) ^ J)] at h
    norm_num at h
    exact h
  have hNumerator : (2 : ℝ) ^ J * (d : ℝ) * L ^ 8 < Real.sqrt (n : ℝ) := by
    calc
      _ ≤ ((n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (19 / 40 : ℝ)) *
          (n : ℝ) ^ (1 / 100 : ℝ) :=
        mul_le_mul (mul_le_mul hPhase hd (Nat.cast_nonneg d) (by positivity)) hL8
          (by positivity) (by positivity)
      _ = (n : ℝ) ^ (99 / 200 : ℝ) := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num
      _ < _ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_lt_rpow_of_exponent_lt hnR (by norm_num)
  have hTarget : (2 : ℝ) ^ J * (d : ℝ) < (q : ℝ) :=
    ((lt_div_iff₀ (pow_pos hL 8)).mpr hNumerator).trans_le hq
  exact_mod_cast hTarget

/-- The two long factors of the sharp Vaughan term have this full range. -/
theorem nearRootVaughanTypeIISupport {n d m : ℕ} (hn : 0 < n)
    (hd : ⌊(n : ℝ) ^ (11 / 40 : ℝ)⌋₊ < d)
    (hm : ⌊(n : ℝ) ^ (11 / 40 : ℝ)⌋₊ < m) (hdm : d * m ≤ n) :
    (n : ℝ) ^ (11 / 40 : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ (n : ℝ) ^ (29 / 40 : ℝ) ∧
      (n : ℝ) ^ (11 / 40 : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (n : ℝ) ^ (29 / 40 : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let p := (n : ℝ) ^ (11 / 40 : ℝ)
  have hp : 0 < p := Real.rpow_pos_of_pos hn₀ _
  have hd' : p < (d : ℝ) := (Nat.lt_floor_add_one p).trans_le (by exact_mod_cast hd)
  have hm' : p < (m : ℝ) := (Nat.lt_floor_add_one p).trans_le (by exact_mod_cast hm)
  have hprod : (d : ℝ) * m ≤ n := by exact_mod_cast hdm
  have hUpper (a b : ℝ) (ha : 0 ≤ a) (hb : p ≤ b) (hab : a * b ≤ n) :
      a ≤ (n : ℝ) ^ (29 / 40 : ℝ) := by
    calc
      _ ≤ (n : ℝ) / p := (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hb ha).trans hab)
      _ = (n : ℝ) ^ (1 : ℝ) / p := by rw [Real.rpow_one]
      _ = _ := by
        dsimp only [p]
        rw [← Real.rpow_sub hn₀]
        norm_num
  exact ⟨hd', hUpper d m (Nat.cast_nonneg _) hm'.le hprod, hm',
    hUpper m d (Nat.cast_nonneg _) hd'.le (by simpa only [mul_comm] using hprod)⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRootVaughanTypeI
#print axioms Goldbach.PrivateResearch.nearRootVaughanTypeIISupport
#print axioms Goldbach.PrivateResearch.eventually_asymmetricNearRootVaughanTypeI
#print axioms Goldbach.PrivateResearch.asymmetricVaughanTypeIID_le
#print axioms Goldbach.PrivateResearch.eventually_asymmetricVaughanShortFactor
