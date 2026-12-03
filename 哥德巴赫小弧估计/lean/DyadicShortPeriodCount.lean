module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

open Finset

namespace Goldbach.PrivateResearch

/-- A common multiple of 2 and all Mersenne numbers with exponent at most `M`. -/
def dyadicPeriodProduct (M : ℕ) : ℕ :=
  2 * ∏ i ∈ range M, (2 ^ (i + 1) - 1)

/-- Every prime factor of a denominator is accounted for by one dyadic return. -/
def HasShortDyadicPeriod (M q : ℕ) : Prop :=
  ∃ k ∈ Icc 1 M, ∀ p : ℕ, p.Prime → p ∣ q → p = 2 ∨ p ∣ 2 ^ k - 1

theorem shortDyadicPeriod_of_factor (M q v r k : ℕ) (hq : q = 2 ^ v * r)
    (hk : k ∈ Icc 1 M) (hr : r ∣ 2 ^ k - 1) : HasShortDyadicPeriod M q := by
  refine ⟨k, hk, fun p hp hpq => ?_⟩
  rw [hq] at hpq
  rcases hp.dvd_mul.mp hpq with htwo | hodd
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow htwo))
  · exact Or.inr (hodd.trans hr)

theorem prime_dvd_dyadicPeriodProduct {M q p : ℕ} (h : HasShortDyadicPeriod M q)
    (hp : p.Prime) (hpq : p ∣ q) : p ∣ dyadicPeriodProduct M := by
  obtain ⟨k, hk, hq⟩ := h
  rcases hq p hp hpq with htwo | hk'
  · rw [htwo, dyadicPeriodProduct]
    exact dvd_mul_right _ _
  · have hi : k - 1 ∈ range M := mem_range.mpr (by have := mem_Icc.mp hk; omega)
    have hEq : k - 1 + 1 = k := by have := mem_Icc.mp hk; omega
    have hFactor : 2 ^ k - 1 ∣ ∏ i ∈ range M, (2 ^ (i + 1) - 1) := by
      simpa only [hEq] using dvd_prod_of_mem (fun i : ℕ => 2 ^ (i + 1) - 1) hi
    exact hk'.trans (hFactor.trans (dvd_mul_left _ _))

theorem dyadicPeriodProduct_pos (M : ℕ) : 0 < dyadicPeriodProduct M := by
  unfold dyadicPeriodProduct
  apply Nat.mul_pos (by decide)
  apply Finset.prod_pos
  intro i _
  have h : 2 ≤ 2 ^ (i + 1) := by rw [pow_succ]; have := pow_pos (by decide : 0 < (2 : ℕ)) i; omega
  omega

theorem dyadicPeriodProduct_le (M : ℕ) : dyadicPeriodProduct M ≤ 2 ^ (M * M + 1) := by
  unfold dyadicPeriodProduct
  rw [pow_succ, mul_comm (2 ^ (M * M)) 2]
  apply Nat.mul_le_mul_left
  calc
    (∏ i ∈ range M, (2 ^ (i + 1) - 1)) ≤ ∏ _i ∈ range M, (2 : ℕ) ^ M := by
      apply Finset.prod_le_prod
      intro i hi
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
    _ = 2 ^ (M * M) := by rw [Finset.prod_const, card_range, pow_mul]

theorem card_primeFactors_dyadicPeriodProduct (M : ℕ) :
    #(dyadicPeriodProduct M).primeFactors ≤ M * M + 1 := by
  let A := dyadicPeriodProduct M
  have hpos : 0 < A := dyadicPeriodProduct_pos M
  have h : 2 ^ #A.primeFactors ≤ A := by
    calc
      2 ^ #A.primeFactors = ∏ _p ∈ A.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ A.primeFactors, p := by
        exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ A := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd A)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (h.trans (dyadicPeriodProduct_le M))

/-- A short-period denominator is smooth or has a large prime factor in the common multiple. -/
theorem card_shortDyadicPeriod_le (X M Y : ℕ) (hY : 0 < Y) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ X ∧ HasShortDyadicPeriod M q) :
    #Q ≤ #(X.smoothNumbersUpTo Y) + (M * M + 1) * (X / Y) := by
  let A := (dyadicPeriodProduct M).primeFactors.filter (fun p => Y ≤ p)
  let multiples (p : ℕ) := (range (X + 1)).filter (fun m => m ≠ 0 ∧ p ∣ m)
  have hsub : Q ⊆ (X.smoothNumbersUpTo Y) ∪ A.biUnion multiples := by
    intro q hq
    obtain ⟨hq0, hqX, hqp⟩ := hQ q hq
    rw [mem_union]
    by_cases hy : q ∈ Y.smoothNumbers
    · exact Or.inl (Nat.mem_smoothNumbersUpTo.mpr ⟨hqX, hy⟩)
    · rw [Nat.mem_smoothNumbers'] at hy
      push Not at hy
      obtain ⟨p, hp, hpq, hpY⟩ := hy
      have hpP := prime_dvd_dyadicPeriodProduct hqp hp hpq
      have hpA : p ∈ A := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hpP, (dyadicPeriodProduct_pos M).ne'⟩, hpY⟩
      exact Or.inr (mem_biUnion.mpr ⟨p, hpA, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hqX), hq0.ne', hpq⟩⟩)
  have hA : #A ≤ M * M + 1 := by
    exact (card_filter_le _ _).trans (card_primeFactors_dyadicPeriodProduct M)
  have hm : #(A.biUnion multiples) ≤ (M * M + 1) * (X / Y) := by
    calc
      #(A.biUnion multiples) ≤ ∑ p ∈ A, #(multiples p) := card_biUnion_le
      _ ≤ ∑ _p ∈ A, X / Y := by
        refine sum_le_sum fun p hp => ?_
        rw [show #(multiples p) = X / p from Nat.card_multiples' X p]
        exact Nat.div_le_div_left (mem_filter.mp hp).2 hY
      _ = #A * (X / Y) := by simp
      _ ≤ (M * M + 1) * (X / Y) := Nat.mul_le_mul_right _ hA
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hm _))

private noncomputable def reciprocalPower (s : ℝ) : ℕ →* ℝ where
  toFun k := (k : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem reciprocalPower_sum (Y : ℕ) (hY : 1 ≤ Y) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    (∑ p ∈ Y.primesBelow, (p : ℝ) ^ (-s)) ≤ (Y : ℝ) ^ (1 - s) / (1 - s) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (1 : ℝ) (Y : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy (neg_nonpos.mpr hs.le)
  have hsub : ∑ p ∈ Y.primesBelow, (p : ℝ) ^ (-s) ≤
      ∑ i ∈ Ico 1 Y, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
    apply Finset.sum_le_sum_of_injOn (fun p : ℕ => p - 1)
    · intro p hp q hq heq
      have hp' := (Nat.mem_primesBelow.mp hp).2.two_le
      have hq' := (Nat.mem_primesBelow.mp hq).2.two_le
      change p - 1 = q - 1 at heq
      omega
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      obtain ⟨hpY, hp'⟩ := Nat.mem_primesBelow.mp hp
      have hp₂ := hp'.two_le
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro p hp
      have h : p - 1 + 1 = p := by have := (Nat.mem_primesBelow.mp hp).2.two_le; omega
      rw [h]
    · intro p _ _
      positivity
  calc
    _ ≤ ∑ i ∈ Ico 1 Y, ((i + 1 : ℕ) : ℝ) ^ (-s) := hsub
    _ ≤ ∫ x in (1 : ℝ)..(Y : ℝ), x ^ (-s) := by
      simpa using AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ (-s)) hY (by simpa using hanti)
    _ ≤ _ := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -s)), Real.one_rpow,
        show -s + 1 = 1 - s by ring]
      exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr hs₁.le)

/-- An explicit Rankin bound for smooth denominators, with an elementary product estimate. -/
theorem card_smoothNumbersUpTo_rankin (X Y : ℕ) (hY : 1 ≤ Y)
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    (#(X.smoothNumbersUpTo Y) : ℝ) ≤ (X : ℝ) ^ s *
      Real.exp ((Y : ℝ) ^ (1 - s) / ((1 - s) * (1 - (2 : ℝ) ^ (-s)))) := by
  let f := reciprocalPower s
  have hf (p : ℕ) (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ) ^ (-s)‖ < 1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)
  obtain ⟨hsum, hproduct⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := f) (fun hp => hf _ hp) Y
  let Q := X.smoothNumbersUpTo Y
  have hmem (q : ℕ) (hq : q ∈ Q) : q ∈ Y.smoothNumbers := (Nat.mem_smoothNumbersUpTo.mp hq).2
  let e : {q // q ∈ Q} ↪ Y.smoothNumbers :=
    ⟨fun q => ⟨q.1, hmem q.1 q.2⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun x : Y.smoothNumbers => x.1) h)⟩
  let R := Q.attach.map e
  have hchange : (∑ q ∈ R, f q.1) = ∑ q ∈ Q, f q := by
    rw [show R = Q.attach.map e from rfl, sum_map]
    change ∑ x ∈ Q.attach, f x.1 = ∑ q ∈ Q, f q
    exact sum_attach Q f
  have hRankin : (#Q : ℝ) ≤ (X : ℝ) ^ s * (∑ q ∈ R, f q.1) := by
    have hcount : (∑ _q ∈ Q, (1 : ℝ)) = #Q := by simp
    rw [hchange, mul_sum, ← hcount]
    refine sum_le_sum fun q hq => ?_
    have hqX := (Nat.mem_smoothNumbersUpTo.mp hq).1
    have hq₀ : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hmem q hq).1
    change 1 ≤ (X : ℝ) ^ s * (q : ℝ) ^ (-s)
    calc
      1 = (q : ℝ) ^ s * (q : ℝ) ^ (-s) := by rw [← Real.rpow_add hq₀, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hq₀.le (by exact_mod_cast hqX) hs.le) (Real.rpow_nonneg hq₀.le _)
  have htotal : (∑ q ∈ R, f q.1) ≤ ∏ p ∈ Y.primesBelow, (1 - f p)⁻¹ := by
    rw [← hproduct.tsum_eq]
    exact hsum.of_norm.sum_le_tsum R (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let a := (2 : ℝ) ^ (-s)
  have ha : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have hpbound (p : ℕ) (hp : p ∈ Y.primesBelow) :
      (1 - f p)⁻¹ ≤ Real.exp (f p / (1 - a)) := by
    have hx : f p ≤ a := Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le) (neg_nonpos.mpr hs.le)
    have hx₀ : 0 ≤ f p := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hd : 0 < 1 - f p := sub_pos.mpr (hx.trans_lt ha)
    calc
      (1 - f p)⁻¹ = 1 + f p / (1 - f p) := by
        field_simp
        ring
      _ ≤ 1 + f p / (1 - a) := by
        exact add_le_add_right
          (div_le_div_of_nonneg_left hx₀ (sub_pos.mpr ha) (sub_le_sub_left hx _)) _
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (f p / (1 - a))
  have hEuler : (∏ p ∈ Y.primesBelow, (1 - f p)⁻¹) ≤
      Real.exp ((Y : ℝ) ^ (1 - s) / ((1 - s) * (1 - a))) := by
    calc
      _ ≤ ∏ p ∈ Y.primesBelow, Real.exp (f p / (1 - a)) := by
        exact prod_le_prod₀ (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr ((hf p
          (Nat.mem_primesBelow.mp hp).2).le.trans' (Real.le_norm_self _)))) hpbound
      _ = Real.exp ((∑ p ∈ Y.primesBelow, f p) / (1 - a)) := by
        rw [sum_div, Real.exp_sum]
      _ ≤ _ := by
        rw [← div_div]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (reciprocalPower_sum Y hY hs hs₁)
          (sub_nonneg.mpr ha.le))
  exact hRankin.trans (mul_le_mul_of_nonneg_left (htotal.trans hEuler) (Real.rpow_nonneg (Nat.cast_nonneg X) _))

open Filter
open scoped Topology

private theorem eventually_logOne_le_power {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, 1 + Real.log (X : ℝ) ≤ (X : ℝ) ^ δ := by
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_atTop hδ).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hgrowth := ((tendsto_rpow_atTop hδ).comp hNat).eventually_ge_atTop (2 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hNat.eventually hlog, hgrowth] with X hX hlogX hpow
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpow₀ : 0 ≤ (X : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hlog₀ := Real.log_nonneg hX₁
  change ‖Real.log (X : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(X : ℝ) ^ δ‖ at hlogX
  rw [Real.norm_of_nonneg hlog₀, Real.norm_of_nonneg hpow₀] at hlogX
  change 2 ≤ (X : ℝ) ^ δ at hpow
  linarith

/-- For arbitrary fixed exponents, polylogarithmic dyadic periods occur on a sparse set of moduli. -/
theorem eventually_card_shortDyadicPeriod_polylog (A B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, (M : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ A →
      ∀ Q : Finset ℕ, (∀ q ∈ Q, 0 < q ∧ q ≤ X ∧ HasShortDyadicPeriod M q) →
        (#Q : ℝ) ≤ 3 * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ B := by
  let K := 2 * A + B + 2
  let d : ℝ := 1 / (2 * (K : ℝ))
  let s := 1 - d
  let c := (2 : ℝ) ^ d / (d * (1 - (2 : ℝ) ^ (-s)))
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by dsimp [K]; omega)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d < 1 := by
    dsimp [d]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mpr
    linarith
  have hs : 0 < s := sub_pos.mpr hd₁
  have hs₁ : s < 1 := by dsimp [s]; linarith
  have ha : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simpa using hs)
  have hc₀ : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg hd.le (sub_nonneg.mpr ha.le))
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hNat
  have hp := eventually_logOne_le_power (δ := (d / 2) / (B + 1)) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hp,
    hlog.eventually_ge_atTop (max 1 ((4 * c / d) ^ 2))] with X hX hpX hLarge
  intro M hM Q hQ
  let L := 1 + Real.log (X : ℝ)
  let Y := ⌊L ^ K⌋₊ + 1
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  have hL₁ : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hX₁]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hLK₁ : 1 ≤ L ^ K := one_le_pow₀ hL₁
  have hYL : L ^ K ≤ (Y : ℝ) := by
    dsimp [Y]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hY2 : (Y : ℝ) ≤ 2 * L ^ K := by
    dsimp [Y]
    push_cast
    linarith [Nat.floor_le (pow_nonneg hL₀.le K)]
  have hY₀ : 0 < (Y : ℝ) := zero_lt_one.trans_le (hLK₁.trans hYL)
  have hRankin := card_smoothNumbersUpTo_rankin X Y (by dsimp [Y]; omega) hs hs₁
  have hdEq : 1 - s = d := by dsimp [s]; ring
  rw [hdEq] at hRankin
  have hYp : (Y : ℝ) ^ d ≤ (2 : ℝ) ^ d * Real.sqrt L := by
    calc
      _ ≤ (2 * L ^ K) ^ d := Real.rpow_le_rpow hY₀.le hY2 hd.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (pow_nonneg hL₀.le _), ← Real.rpow_natCast_mul hL₀.le,
          Real.sqrt_eq_rpow, show (K : ℝ) * d = (1 / 2 : ℝ) by
            dsimp [d]
            field_simp]
  change max 1 ((4 * c / d) ^ 2) ≤ Real.log (X : ℝ) at hLarge
  have hLog : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hLarge
  have hSqrt : 4 * c / d ≤ Real.sqrt L := by
    apply Real.le_sqrt_of_sq_le
    exact ((le_max_right _ _).trans hLarge).trans (by dsimp [L]; linarith)
  have hExp : c * Real.sqrt L ≤ Real.log (X : ℝ) * (d / 2) := by
    have h₁ : 4 * c ≤ Real.sqrt L * d := (div_le_iff₀ hd).mp hSqrt
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg L)
    rw [mul_right_comm (Real.sqrt L) d, ← pow_two, Real.sq_sqrt hL₀.le] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (show L ≤ 2 * Real.log (X : ℝ) by dsimp [L]; linarith) hd.le
    linarith
  have hSmooth : (#(X.smoothNumbersUpTo Y) : ℝ) ≤ (X : ℝ) ^ (s + d / 2) := by
    apply hRankin.trans
    rw [Real.rpow_add hX₀]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX₀.le _)
    rw [Real.rpow_def_of_pos hX₀]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ((2 : ℝ) ^ d * Real.sqrt L) / (d * (1 - (2 : ℝ) ^ (-s))) :=
        div_le_div_of_nonneg_right hYp (mul_nonneg hd.le (sub_nonneg.mpr ha.le))
      _ = c * Real.sqrt L := by dsimp [c]; ring
      _ ≤ _ := hExp
  change L ≤ (X : ℝ) ^ ((d / 2) / (B + 1)) at hpX
  have hLB : L ^ B ≤ (X : ℝ) ^ (d / 2) := by
    calc
      _ ≤ ((X : ℝ) ^ ((d / 2) / (B + 1))) ^ B := pow_le_pow_left₀ hL₀.le hpX _
      _ = (X : ℝ) ^ ((d / 2) / (B + 1) * (B : ℝ)) := (Real.rpow_mul_natCast hX₀.le _ _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hX₁
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : (0 : ℝ) < B + 1)).mpr
        nlinarith [hd.le]
  have hSmooth' : (#(X.smoothNumbersUpTo Y) : ℝ) ≤ (X : ℝ) / L ^ B := by
    apply hSmooth.trans
    apply (le_div_iff₀ (pow_pos hL₀ B)).mpr
    calc
      _ ≤ (X : ℝ) ^ (s + d / 2) * (X : ℝ) ^ (d / 2) :=
        mul_le_mul_of_nonneg_left hLB (Real.rpow_nonneg hX₀.le _)
      _ = X := by rw [← Real.rpow_add hX₀, show s + d / 2 + d / 2 = 1 by dsimp [s]; ring, Real.rpow_one]
  have hM₂ : (M : ℝ) * M + 1 ≤ 2 * L ^ (2 * A) := by
    have h₁ := mul_le_mul hM hM (Nat.cast_nonneg M) (pow_nonneg hL₀.le A)
    rw [← pow_add, ← two_mul] at h₁
    linarith [one_le_pow₀ (n := 2 * A) hL₁]
  have hKL : L ^ (2 * A) * L ^ B ≤ L ^ K := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hL₁ (by dsimp [K]; omega)
  have hRough : ((M * M + 1 : ℕ) : ℝ) * ((X / Y : ℕ) : ℝ) ≤ 2 * (X : ℝ) / L ^ B := by
    calc
      _ ≤ (2 * L ^ (2 * A)) * ((X : ℝ) / Y) := by
        apply mul_le_mul _ Nat.cast_div_le (Nat.cast_nonneg _) (by positivity)
        push_cast
        exact hM₂
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hY₀ (pow_pos hL₀ _)).mpr
        have hScale := mul_le_mul_of_nonneg_left (hKL.trans hYL) (show 0 ≤ 2 * (X : ℝ) by positivity)
        convert hScale using 1 <;> ring
  have hCard := card_shortDyadicPeriod_le X M Y (by dsimp [Y]; omega) Q hQ
  have hCardR : (#Q : ℝ) ≤ #(X.smoothNumbersUpTo Y) +
      ((M * M + 1 : ℕ) : ℝ) * ((X / Y : ℕ) : ℝ) := by exact_mod_cast hCard
  calc
    _ ≤ (X : ℝ) / L ^ B + 2 * (X : ℝ) / L ^ B := hCardR.trans (add_le_add hSmooth' hRough)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.card_shortDyadicPeriod_le
#print axioms Goldbach.PrivateResearch.card_smoothNumbersUpTo_rankin
#print axioms Goldbach.PrivateResearch.eventually_card_shortDyadicPeriod_polylog
