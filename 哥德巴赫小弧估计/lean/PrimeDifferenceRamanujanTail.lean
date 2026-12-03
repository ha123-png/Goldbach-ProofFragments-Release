import PrimitiveFiberDensity
import RamanujanCoprimeEvaluation
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

/-- The finite Ramanujan sum with the positive-phase convention of the
prime-difference kernel. -/
noncomputable def primeDifferenceRamanujanSum (q h : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    Complex.exp (((2 * Real.pi * (h : ℝ) * a / q : ℝ) : ℂ) * Complex.I)

private theorem stdAddChar_nat_mul_eq_exp {q : ℕ} [NeZero q] (h a : ℕ) :
    ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q)) =
      Complex.exp (((2 * Real.pi * (h : ℝ) * a / q : ℝ) : ℂ) * Complex.I) := by
  have he := ZMod.stdAddChar_coe (N := q) ((h : ℤ) * a)
  push_cast at he
  rw [he]
  congr 1
  push_cast
  ring

private theorem primeDifferenceRamanujanSum_eq_units {q : ℕ} [NeZero q] (h : ℕ) :
    primeDifferenceRamanujanSum q h =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((h : ZMod q) * (u : ZMod q)) := by
  classical
  let A := (range q).filter (fun a => a.Coprime q)
  let u (a : ℕ) (ha : a ∈ A) : (ZMod q)ˣ :=
    ((ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2).unit
  have hu (a : ℕ) (ha : a ∈ A) : (u a ha : ZMod q) = a := by dsimp [u]
  unfold primeDifferenceRamanujanSum
  apply sum_bij u
  · intro a ha
    exact mem_univ _
  · intro a ha b hb hEq
    have he := congrArg (fun v : (ZMod q)ˣ => (v : ZMod q).val) hEq
    simpa only [hu, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] using he
  · intro v _
    let a := (v : ZMod q).val
    have ha : (a : ZMod q) = v := ZMod.natCast_zmod_val _
    have hv : IsUnit (a : ZMod q) := ha.symm ▸ v.isUnit
    have haA : a ∈ A := mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      (ZMod.isUnit_iff_coprime a q).mp hv⟩
    exact ⟨a, haA, Units.ext ((hu a haA).trans ha)⟩
  · intro a ha
    rw [hu a ha, stdAddChar_nat_mul_eq_exp]

/-- Reduction to the coprime evaluation of RamanujanCoprimeEvaluation.
The fiber counts are from PrimitiveCovarianceProjection. -/
theorem primeDifferenceRamanujanSum_eq_of_squarefree {q : ℕ}
    (hq : Squarefree q) (h : ℕ) :
    primeDifferenceRamanujanSum q h =
      (μ (q / q.gcd h) : ℂ) * ((q.gcd h).totient : ℂ) := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  let g := q.gcd h
  let d := q / g
  let b := h / g
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hgh : g ∣ h := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq0
  have hdq : d * g = q := Nat.div_mul_cancel hgq
  have hbh : b * g = h := Nat.div_mul_cancel hgh
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hq0 hgq) hg
  have hDvd : d ∣ q := ⟨g, hdq.symm⟩
  have hCop : b.Coprime d := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hCopG : d.Coprime g := Nat.coprime_of_squarefree_mul (hdq.symm ▸ hq)
  have hφ : q.totient = d.totient * g.totient := by
    rw [← hdq, Nat.totient_mul hCopG]
  let : NeZero q := ⟨hq0.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let f := ZMod.unitsMap hDvd
  let V (u : (ZMod d)ˣ) := ZMod.stdAddChar ((b : ZMod d) * (u : ZMod d))
  have hRatio : (h : ℝ) / q = (b : ℝ) / d := by
    have hqR : (q : ℝ) = (d : ℝ) * (g : ℝ) := by exact_mod_cast hdq.symm
    have hhR : (h : ℝ) = (b : ℝ) * (g : ℝ) := by exact_mod_cast hbh.symm
    rw [hqR, hhR, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg.ne')]
  have hPhase (a : (ZMod q)ˣ) :
      ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q)) = V (f a) := by
    let x := (a : ZMod q).val
    have hx : (x : ZMod q) = (a : ZMod q) := ZMod.natCast_zmod_val _
    have hfx : (f a : ZMod d) = (x : ZMod d) := by
      change (ZMod.unitsMap hDvd a : ZMod d) = _
      rw [ZMod.unitsMap_val, ← hx]
      exact ZMod.cast_natCast hDvd x
    rw [← hx, stdAddChar_nat_mul_eq_exp]
    dsimp only [V]
    rw [hfx, stdAddChar_nat_mul_eq_exp]
    apply congrArg (fun z : ℝ => Complex.exp (↑z * Complex.I))
    calc
      _ = 2 * Real.pi * x * ((h : ℝ) / q) := by ring
      _ = 2 * Real.pi * x * ((b : ℝ) / d) := by rw [hRatio]
      _ = _ := by ring
  have hCard (u : (ZMod d)ˣ) : (univ.filter (fun a => f a = u)).card = g.totient := by
    have he := primitiveUnitFiber_card_mul_totient hDvd u
    change (univ.filter (fun a => f a = u)).card * d.totient = q.totient at he
    rw [hφ, mul_comm d.totient] at he
    exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hd) he
  calc
    _ = ∑ a : (ZMod q)ˣ, V (f a) := by
      rw [primeDifferenceRamanujanSum_eq_units]
      exact sum_congr rfl fun a _ => hPhase a
    _ = ∑ u : (ZMod d)ˣ, ∑ _a ∈ (univ.filter (fun a => f a = u)), V u := by
      symm
      exact sum_fiberwise_of_maps_to' (fun a _ => mem_univ (f a)) V
    _ = (g.totient : ℂ) * ∑ u : (ZMod d)ˣ, V u := by
      simp only [sum_const, hCard, nsmul_eq_mul, mul_sum]
    _ = _ := by
      change (g.totient : ℂ) * (∑ u : (ZMod d)ˣ,
        ZMod.stdAddChar ((b : ZMod d) * (u : ZMod d))) = _
      rw [← primeDifferenceRamanujanSum_eq_units b, primeDifferenceRamanujanSum,
        coprime_ramanujan_eval d b hd hCop]
      exact mul_comm _ _

/-- The real coefficient of the squared Ramanujan model. The modulus zero
contributes zero, since its Möbius factor vanishes. -/
noncomputable def primeDifferenceRamanujanCoeff (h s : ℕ) : ℝ :=
  (μ s : ℝ) ^ 2 * (μ (s / s.gcd h) : ℝ) * ((s.gcd h).totient : ℝ) /
    (s.totient : ℝ) ^ 2

theorem primeDifferenceRamanujanCoeff_eq_weighted_sum (h s : ℕ) :
    primeDifferenceRamanujanCoeff h s =
      (μ s : ℝ)^2 * (primeDifferenceRamanujanSum s h).re / (s.totient : ℝ)^2 := by
  by_cases hs : Squarefree s
  · rw [primeDifferenceRamanujanSum_eq_of_squarefree hs]
    simp [primeDifferenceRamanujanCoeff, Complex.mul_re, mul_assoc]
  · simp [primeDifferenceRamanujanCoeff, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

@[simp] theorem primeDifferenceRamanujanCoeff_modulus_zero (h : ℕ) :
    primeDifferenceRamanujanCoeff h 0 = 0 := by
  simp [primeDifferenceRamanujanCoeff]

@[simp] theorem primeDifferenceRamanujanCoeff_lag_zero (s : ℕ) :
    primeDifferenceRamanujanCoeff 0 s = (μ s : ℝ) ^ 2 / (s.totient : ℝ) := by
  by_cases hs : s = 0
  · simp [hs]
  have hφ : (s.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr
    (Nat.pos_of_ne_zero hs)).ne'
  simp only [primeDifferenceRamanujanCoeff, Nat.gcd_zero_right, Nat.div_self (Nat.pos_of_ne_zero hs),
    ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one]
  field_simp

/-- The zero-lag series must be kept out of the infinite-model replacement. -/
theorem not_summable_primeDifferenceRamanujanCoeff_lag_zero :
    ¬ Summable (primeDifferenceRamanujanCoeff 0) := by
  classical
  intro h
  apply not_summable_one_div_on_primes
  refine h.of_nonneg_of_le (fun p => Set.indicator_nonneg (fun _ _ => by positivity) p) ?_
  intro p
  rw [primeDifferenceRamanujanCoeff_lag_zero]
  by_cases hp : p.Prime
  · rw [Set.indicator_of_mem (show p ∈ {s : ℕ | s.Prime} from hp),
      ArithmeticFunction.moebius_apply_prime hp]
    norm_num only [Int.cast_neg, Int.cast_one, neg_sq, one_pow]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos))
      (Nat.cast_le.mpr (Nat.totient_le _))
  · rw [Set.indicator_of_notMem (show p ∉ {s : ℕ | s.Prime} from hp)]
    positivity

/-- Only positive lags use the infinite series. -/
noncomputable def primeDifferenceSingularSeries (h : ℕ) : ℝ :=
  ∑' s : ℕ, primeDifferenceRamanujanCoeff h s

/-- Including the modulus zero in this sum does not change the truncation. -/
noncomputable def primeDifferenceSingularSeriesCut (h J : ℕ) : ℝ :=
  ∑ s ∈ range (J + 1), primeDifferenceRamanujanCoeff h s

theorem primeDifferenceSingularSeriesCut_eq_sum_Icc (h J : ℕ) :
    primeDifferenceSingularSeriesCut h J =
      ∑ s ∈ Icc 1 J, primeDifferenceRamanujanCoeff h s := by
  unfold primeDifferenceSingularSeriesCut
  symm
  refine Finset.sum_subset (fun s hs => mem_range.mpr (by have := (mem_Icc.mp hs).2; omega)) ?_
  intro s hs hNot
  have hUpper := mem_range.mp hs
  have hNotIcc : ¬ (1 ≤ s ∧ s ≤ J) := fun hs' => hNot (mem_Icc.mpr hs')
  have hZero : s = 0 := by omega
  simp [hZero]

private theorem abs_primeDifferenceRamanujanCoeff_le {h s : ℕ} (hh : 0 < h) :
    |primeDifferenceRamanujanCoeff h s| ≤ (h : ℝ) * (1 / (s.totient : ℝ) ^ 2) := by
  have hμ (q : ℕ) : |(μ q : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hφ : ((s.gcd h).totient : ℝ) ≤ h := Nat.cast_le.mpr
    ((Nat.totient_le _).trans (Nat.le_of_dvd hh (Nat.gcd_dvd_right s h)))
  simp only [primeDifferenceRamanujanCoeff, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((s.gcd h).totient)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (s.totient))]
  rw [← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    |(μ s : ℝ)| ^ 2 * |(μ (s / s.gcd h) : ℝ)| * ↑(s.gcd h).totient ≤
        1 ^ 2 * 1 * (h : ℝ) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hμ s) 2)
        (hμ _) (abs_nonneg _) (by norm_num)) hφ (Nat.cast_nonneg _) (by norm_num)
    _ = _ := by ring

private theorem eventually_inv_totient_sq_le :
    ∀ᶠ s : ℕ in atTop, 1 / (s.totient : ℝ)^2 ≤ (s : ℝ) ^ (-(3/2) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_divisorCard_le_ambient_rpow (κ := 1/4) (by norm_num)] with s hs hDiv
  have hs0 : 0 < s := by omega
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs0
  have hφ : 0 < (s.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hs0)
  have hRatio : 1 / (s.totient : ℝ) ≤ (s : ℝ) ^ (-(3/4) : ℝ) := by
    calc
      _ ≤ (s.divisors.card : ℝ) / s := by
        apply (div_le_div_iff₀ hφ hsR).mpr
        simpa only [one_mul, mul_one, mul_comm] using
          (show (s : ℝ) ≤ (s.totient : ℝ) * (s.divisors.card : ℝ) by
            exact_mod_cast le_totient_mul_divisorCard hs0)
      _ ≤ (s : ℝ) ^ (1/4 : ℝ) / s :=
        div_le_div_of_nonneg_right (hDiv s hs0 le_rfl) hsR.le
      _ = (s : ℝ) ^ (1/4 : ℝ) / (s : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hsR]; norm_num
  calc
    _ = (1 / (s.totient : ℝ)) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ ((s : ℝ) ^ (-(3/4) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hRatio 2
    _ = _ := by rw [pow_two, ← Real.rpow_add hsR]; norm_num

theorem summable_abs_primeDifferenceRamanujanCoeff {h : ℕ} (hh : 0 < h) :
    Summable (fun s : ℕ => |primeDifferenceRamanujanCoeff h s|) := by
  have hp : Summable (fun s : ℕ => (s : ℝ) ^ (-(3/2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply (hp.mul_left (h : ℝ)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_inv_totient_sq_le] with s hs
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_primeDifferenceRamanujanCoeff_le hh).trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg h))

private theorem abs_primeDifferenceSingularSeries_sub_cut_le {h J : ℕ}
    (hh : 0 < h) (hJ : 0 < J)
    (hφ : ∀ s > J, 1 / (s.totient : ℝ)^2 ≤ (s : ℝ) ^ (-(3/2) : ℝ)) :
    |primeDifferenceSingularSeries h - primeDifferenceSingularSeriesCut h J| ≤
      (h : ℝ) * (J : ℝ) ^ (-(1/4) : ℝ) * (∑' s : ℕ, (s : ℝ) ^ (-(5/4) : ℝ)) := by
  let I := range (J+1)
  let A (s : ℕ) : Prop := s ∉ I
  let B : ℕ → ℝ := fun s => (s : ℝ) ^ (-(5/4) : ℝ)
  let c : ℝ := (h : ℝ) * (J : ℝ) ^ (-(1/4) : ℝ)
  have hB : Summable B := Real.summable_nat_rpow.mpr (by norm_num)
  have hA := summable_abs_primeDifferenceRamanujanCoeff hh
  have hNorm : Summable (fun s : ℕ => ‖primeDifferenceRamanujanCoeff h s‖) := by
    simpa only [Real.norm_eq_abs] using hA
  have hMain := hNorm.of_norm
  have hTail : primeDifferenceSingularSeries h - primeDifferenceSingularSeriesCut h J =
      ∑' s : {s // A s}, primeDifferenceRamanujanCoeff h s := by
    change (∑' s, primeDifferenceRamanujanCoeff h s) -
      (∑ s ∈ I, primeDifferenceRamanujanCoeff h s) = _
    rw [← hMain.sum_add_tsum_subtype_compl I, add_sub_cancel_left]
  have hterm (s : {s // A s}) : |primeDifferenceRamanujanCoeff h s| ≤ c * B s := by
    have hJs : J < (s : ℕ) := by
      have hs := s.property
      simp only [A, I, mem_range, not_lt] at hs
      omega
    have hpow : (s : ℝ) ^ (-(1/4) : ℝ) ≤ (J : ℝ) ^ (-(1/4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hJ) (Nat.cast_le.mpr hJs.le) (by norm_num)
    calc
      _ ≤ (h : ℝ) * (1 / ((s : ℕ).totient : ℝ)^2) := abs_primeDifferenceRamanujanCoeff_le hh
      _ ≤ (h : ℝ) * (s : ℝ) ^ (-(3/2) : ℝ) :=
        mul_le_mul_of_nonneg_left (hφ s hJs) (Nat.cast_nonneg _)
      _ = (h : ℝ) * (s : ℝ) ^ (-(1/4) : ℝ) * B s := by
        dsimp [B]
        rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (hJ.trans hJs))]
        norm_num
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
          (by dsimp [B]; positivity)
  rw [hTail]
  calc
    _ ≤ ∑' s : {s // A s}, |primeDifferenceRamanujanCoeff h s| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hNorm.subtype A)
    _ ≤ ∑' s : {s // A s}, c * B s :=
      (hA.subtype A).tsum_le_tsum hterm ((hB.mul_left c).subtype A)
    _ = c * ∑' s : {s // A s}, B s := tsum_mul_left
    _ ≤ c * ∑' s : ℕ, B s :=
      mul_le_mul_of_nonneg_left (hB.tsum_subtype_le B {s | A s} (fun s => by dsimp [B]; positivity))
        (by dsimp [c]; positivity)

/-- The tail constant is independent of the positive lag. -/
theorem eventually_abs_primeDifferenceSingularSeries_sub_cut_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop, ∀ h : ℕ, 0 < h →
      |primeDifferenceSingularSeries h - primeDifferenceSingularSeriesCut h J| ≤
        C * (h : ℝ) * (J : ℝ) ^ (-(1/4) : ℝ) := by
  let B : ℝ := ∑' s : ℕ, (s : ℝ) ^ (-(5/4) : ℝ)
  have hB : 0 ≤ B := tsum_nonneg (fun _ => by positivity)
  refine ⟨1 + B, by linarith, ?_⟩
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp eventually_inv_totient_sq_le
  filter_upwards [eventually_ge_atTop (max 1 J₀)] with J hJ
  intro h hh
  refine (abs_primeDifferenceSingularSeries_sub_cut_le hh (by omega)
    (fun s hs => hJ₀ s (by omega))).trans ?_
  have hNonneg : 0 ≤ (h : ℝ) * (J : ℝ) ^ (-(1/4) : ℝ) := by positivity
  calc
    _ = B * ((h : ℝ) * (J : ℝ) ^ (-(1/4) : ℝ)) := by ring
    _ ≤ (1 + B) * ((h : ℝ) * (J : ℝ) ^ (-(1/4) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hNonneg
    _ = _ := by ring

theorem eventually_abs_primeDifferenceSingularSeries_sub_pow_cut_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0 < h → h ≤ n →
      |primeDifferenceSingularSeries h - primeDifferenceSingularSeriesCut h (n^16)| ≤
        C / (n : ℝ)^3 := by
  obtain ⟨C, hC, hJ⟩ := eventually_abs_primeDifferenceSingularSeries_sub_cut_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hJ
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  intro h hh hhn
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hNN : N ≤ n^16 := (le_max_right _ _).trans
    (hn.trans (Nat.le_self_pow (by decide : 16 ≠ 0) n))
  refine (hN (n^16) hNN h hh).trans ?_
  calc
    _ ≤ C * (n : ℝ) * ((n^16 : ℕ) : ℝ) ^ (-(1/4) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hhn) hC.le)
        (by positivity)
    _ = C / (n : ℝ)^3 := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul hnR.le]
      have he : ((16 : ℕ) : ℝ) * -(1/4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
      rw [he, Real.rpow_neg hnR.le, Real.rpow_natCast]
      field_simp

/-- Replacing the finite model by the infinite series costs at most a constant
times the kernel bound divided by n. The sum begins at lag one. -/
theorem eventually_weighted_primeDifferenceSingularSeries_sub_pow_cut_le
    (N K : ℕ → ℕ → ℝ) {M : ℝ}
    (hN : ∀ n h, h ∈ Icc 1 n → |N n h| ≤ (n : ℝ))
    (hK : ∀ n h, h ∈ Icc 1 n → |K n h| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |∑ h ∈ Icc 1 n, (primeDifferenceSingularSeries h -
          primeDifferenceSingularSeriesCut h (n^16)) * N n h * K n h| ≤ C * M / (n : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := eventually_abs_primeDifferenceSingularSeries_sub_pow_cut_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hTail] with n hn hTail
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCard : (Icc (1 : ℕ) n).card = n := by simp [Nat.card_Icc]
  calc
    _ ≤ ∑ h ∈ Icc 1 n, |(primeDifferenceSingularSeries h -
        primeDifferenceSingularSeriesCut h (n^16)) * N n h * K n h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ Icc 1 n, (C / (n : ℝ)^3) * (n : ℝ) * M := by
      apply sum_le_sum
      intro h hh
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hTail h (mem_Icc.mp hh).1 (mem_Icc.mp hh).2)
        (hN n h hh) (abs_nonneg _) (by positivity)) (hK n h hh) (abs_nonneg _)
        (by positivity)
    _ = C * M / (n : ℝ) := by
      rw [sum_const, hCard, nsmul_eq_mul]
      field_simp

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.summable_abs_primeDifferenceRamanujanCoeff
#print axioms Goldbach.PrivateResearch.eventually_abs_primeDifferenceSingularSeries_sub_pow_cut_le
#print axioms Goldbach.PrivateResearch.primeDifferenceRamanujanCoeff_eq_weighted_sum
#print axioms Goldbach.PrivateResearch.not_summable_primeDifferenceRamanujanCoeff_lag_zero
#print axioms Goldbach.PrivateResearch.eventually_weighted_primeDifferenceSingularSeries_sub_pow_cut_le
