import PrimeDifferenceRamanujanTail

open Filter Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

private theorem abs_primeDifferenceRamanujanCoeff_le_gcd (h s : ℕ) :
    |primeDifferenceRamanujanCoeff h s| ≤
      (s.gcd h : ℝ) * (1 / (s.totient : ℝ)^2) := by
  have hμ (q : ℕ) : |(μ q : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hφ : ((s.gcd h).totient : ℝ) ≤ (s.gcd h : ℝ) :=
    Nat.cast_le.mpr (Nat.totient_le _)
  simp only [primeDifferenceRamanujanCoeff, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((s.gcd h).totient)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (s.totient))]
  rw [← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ 1 ^ 2 * 1 * (s.gcd h : ℝ) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hμ s) 2)
        (hμ _) (abs_nonneg _) (by norm_num)) hφ (Nat.cast_nonneg _) (by norm_num)
    _ = _ := by ring

/-- A divisor bound for the sum of the gcd over positive lags.
The positive interval ensures that at most n/d multiples of d occur. -/
theorem sum_gcd_positive_lags_le (n s : ℕ) (hs : 0 < s) :
    (∑ h ∈ Icc 1 n, (s.gcd h : ℝ)) ≤ (n : ℝ) * s.divisors.card := by
  classical
  have hIntervals : Icc 1 n = Ioc 0 n := by
    ext h
    simp only [mem_Icc, mem_Ioc]
    omega
  calc
    _ ≤ ∑ h ∈ Icc 1 n, ∑ d ∈ s.divisors, if d ∣ h then (d : ℝ) else 0 := by
      apply sum_le_sum
      intro h _
      have hMem : s.gcd h ∈ s.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left s h, hs.ne'⟩
      simpa only [ite_eq_left (Nat.gcd_dvd_right s h)] using
        (Finset.single_le_sum (f := fun d => if d ∣ h then (d : ℝ) else 0)
          (fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl) hMem)
    _ = ∑ d ∈ s.divisors, ∑ h ∈ Icc 1 n, if d ∣ h then (d : ℝ) else 0 := by
      rw [sum_comm]
    _ ≤ ∑ _d ∈ s.divisors, (n : ℝ) := by
      apply sum_le_sum
      intro d _
      rw [hIntervals, ← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      exact_mod_cast Nat.div_mul_le_self n d
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private theorem sum_abs_primeDifferenceRamanujanCoeff_le (n s : ℕ) (hs : 0 < s) :
    (∑ h ∈ Icc 1 n, |primeDifferenceRamanujanCoeff h s|) ≤
      (n : ℝ) * (s.divisors.card : ℝ) * (1 / (s.totient : ℝ)^2) := by
  calc
    _ ≤ ∑ h ∈ Icc 1 n, (s.gcd h : ℝ) * (1 / (s.totient : ℝ)^2) :=
      sum_le_sum (fun h _ => abs_primeDifferenceRamanujanCoeff_le_gcd h s)
    _ = (∑ h ∈ Icc 1 n, (s.gcd h : ℝ)) * (1 / (s.totient : ℝ)^2) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_gcd_positive_lags_le n s hs) (by positivity)

private theorem eventually_divisorCard_div_totient_sq_le :
    ∀ᶠ s : ℕ in atTop,
      (s.divisors.card : ℝ) * (1 / (s.totient : ℝ)^2) ≤ (s : ℝ)^(-(197/100) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_divisorCard_le_ambient_rpow (κ := 1/100) (by norm_num)] with s hs hDiv
  have hs0 : 0 < s := by omega
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs0
  have hφ : 0 < (s.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hs0)
  have hTau : (s.divisors.card : ℝ) ≤ (s : ℝ) ^ (1/100 : ℝ) := hDiv s hs0 le_rfl
  have hRatio : 1 / (s.totient : ℝ) ≤ (s : ℝ) ^ (-(99/100) : ℝ) := by
    calc
      _ ≤ (s.divisors.card : ℝ) / s := by
        apply (div_le_div_iff₀ hφ hsR).mpr
        simpa only [mul_one, mul_comm] using
          (show (s : ℝ) ≤ (s.totient : ℝ) * s.divisors.card by
            exact_mod_cast le_totient_mul_divisorCard hs0)
      _ ≤ (s : ℝ) ^ (1/100 : ℝ) / s := div_le_div_of_nonneg_right hTau hsR.le
      _ = (s : ℝ) ^ (1/100 : ℝ) / (s : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hsR]; norm_num
  calc
    _ = (s.divisors.card : ℝ) * (1 / (s.totient : ℝ))^2 := by rw [div_pow, one_pow]
    _ ≤ (s : ℝ) ^ (1/100 : ℝ) * ((s : ℝ) ^ (-(99/100) : ℝ))^2 :=
      mul_le_mul hTau (pow_le_pow_left₀ (by positivity) hRatio 2) (by positivity) (by positivity)
    _ = _ := by rw [pow_two, ← Real.rpow_add hsR, ← Real.rpow_add hsR]; norm_num

/-- Averaging the absolute tail over all positive lags makes a cutoff at
the ambient length sufficient for a kernel with even a small power saving.
The exponent 1/25 is a convenient loss from the divisor bound. -/
theorem eventually_sum_abs_primeDifferenceSingularSeries_sub_cut_at_length_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ h ∈ Icc 1 n, |primeDifferenceSingularSeries h -
        primeDifferenceSingularSeriesCut h n|) ≤ C * (n : ℝ)^(1/25 : ℝ) := by
  let B (s : ℕ) : ℝ := (s : ℝ)^(-(101/100) : ℝ)
  have hB : Summable B := Real.summable_nat_rpow.mpr (by norm_num)
  let C : ℝ := 1 + ∑' s : ℕ, B s
  have hBpos : ∀ s, 0 ≤ B s := fun s => Real.rpow_nonneg (Nat.cast_nonneg s) _
  have hBsum : 0 ≤ ∑' s : ℕ, B s := tsum_nonneg hBpos
  have hC : 0 < C := by dsimp [C]; linarith only [hBsum]
  refine ⟨C, hC, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_divisorCard_div_totient_sq_le
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  let A (s : ℕ) : Prop := s ∉ range (n+1)
  let c : ℝ := (n : ℝ)^(1/25 : ℝ)
  have hIndex (s : {s // A s}) : n < (s : ℕ) := by
    have hs := s.property
    simp only [A, mem_range, not_lt] at hs
    omega
  have hCoeff (h : ℕ) (hh : h ∈ Icc 1 n) :
      Summable (fun s : {s // A s} => |primeDifferenceRamanujanCoeff h s|) :=
    (summable_abs_primeDifferenceRamanujanCoeff (mem_Icc.mp hh).1).subtype A
  have hTail (h : ℕ) (hh : h ∈ Icc 1 n) :
      |primeDifferenceSingularSeries h - primeDifferenceSingularSeriesCut h n| ≤
        ∑' s : {s // A s}, |primeDifferenceRamanujanCoeff h s| := by
    have hNorm : Summable (fun s : ℕ => ‖primeDifferenceRamanujanCoeff h s‖) := by
      simpa only [Real.norm_eq_abs] using
        summable_abs_primeDifferenceRamanujanCoeff (mem_Icc.mp hh).1
    have hf := hNorm.of_norm
    unfold primeDifferenceSingularSeries primeDifferenceSingularSeriesCut
    rw [← hf.sum_add_tsum_subtype_compl (range (n+1)), add_sub_cancel_left]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hNorm.subtype A)
  have hBound (s : {s // A s}) :
      (∑ h ∈ Icc 1 n, |primeDifferenceRamanujanCoeff h s|) ≤ c * B s := by
    have hs := hIndex s
    have hs0 : 0 < (s : ℕ) := hn0.trans hs
    have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs0
    have hPow : (s : ℝ) ^ (-(96/100) : ℝ) ≤ (n : ℝ) ^ (-(96/100) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hnR (Nat.cast_le.mpr hs.le) (by norm_num)
    calc
      _ ≤ (n : ℝ) * (((s : ℕ).divisors.card : ℝ) * (1 / ((s : ℕ).totient : ℝ)^2)) := by
        simpa only [mul_assoc] using sum_abs_primeDifferenceRamanujanCoeff_le n s hs0
      _ ≤ (n : ℝ) * (s : ℝ)^(-(197/100) : ℝ) :=
        mul_le_mul_of_nonneg_left (hN s (by have hi := hIndex s; omega)) hnR.le
      _ = ((n : ℝ) * (s : ℝ)^(-(96/100) : ℝ)) * B s := by
        dsimp [B]
        rw [mul_assoc, ← Real.rpow_add hsR]
        norm_num
      _ ≤ ((n : ℝ) * (n : ℝ)^(-(96/100) : ℝ)) * B s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hnR.le) (hBpos _)
      _ = _ := by
        dsimp [c]
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR]
        norm_num
  calc
    _ ≤ ∑ h ∈ Icc 1 n, ∑' s : {s // A s}, |primeDifferenceRamanujanCoeff h s| :=
      sum_le_sum hTail
    _ = ∑' s : {s // A s}, ∑ h ∈ Icc 1 n, |primeDifferenceRamanujanCoeff h s| :=
      (Summable.tsum_finsetSum hCoeff).symm
    _ ≤ ∑' s : {s // A s}, c * B s :=
      (summable_sum hCoeff).tsum_le_tsum hBound ((hB.mul_left c).subtype A)
    _ = c * ∑' s : {s // A s}, B s := tsum_mul_left
    _ ≤ c * ∑' s : ℕ, B s :=
      mul_le_mul_of_nonneg_left (hB.tsum_subtype_le B {s | A s} hBpos) (by dsimp [c]; positivity)
    _ ≤ C * (n : ℝ)^(1/25 : ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
        (by dsimp [c]; positivity)

/-- A power bound on a lag kernel absorbs the ambient-cutoff model error. -/
theorem eventually_abs_weighted_primeDifferenceSingularSeries_sub_cut_at_length_le
    (N K : ℕ → ℕ → ℝ)
    (hN : ∀ n h, h ∈ Icc 1 n → |N n h| ≤ (n : ℝ))
    (hK : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Icc 1 n, |K n h| ≤ (n : ℝ)^(-(1/20) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |∑ h ∈ Icc 1 n, (primeDifferenceSingularSeries h -
        primeDifferenceSingularSeriesCut h n) * N n h * K n h| ≤ C * (n : ℝ)^(99/100 : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := eventually_sum_abs_primeDifferenceSingularSeries_sub_cut_at_length_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hK, hTail] with n hn hK hTail
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E (h : ℕ) := primeDifferenceSingularSeries h - primeDifferenceSingularSeriesCut h n
  calc
    _ ≤ ∑ h ∈ Icc 1 n, |E h * N n h * K n h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Icc 1 n, |E h| * (n : ℝ) * (n : ℝ)^(-(1/20) : ℝ) := by
      apply sum_le_sum
      intro h hh
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hN n h hh) (abs_nonneg _))
        (hK h hh) (abs_nonneg _) (by positivity)
    _ = (∑ h ∈ Icc 1 n, |E h|) * (n : ℝ) * (n : ℝ)^(-(1/20) : ℝ) := by
      rw [← sum_mul, ← sum_mul]
    _ ≤ (C * (n : ℝ)^(1/25 : ℝ)) * (n : ℝ) * (n : ℝ)^(-(1/20) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTail hnR.le) (by positivity)
    _ = _ := by
      have hnEq : (n : ℝ) = (n : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
      calc
        _ = C * ((n : ℝ)^(1/25 : ℝ) * ((n : ℝ) * (n : ℝ)^(-(1/20) : ℝ))) := by ring
        _ = C * ((n : ℝ)^(1/25 : ℝ) * ((n : ℝ)^(1 : ℝ) * (n : ℝ)^(-(1/20) : ℝ))) := by
          conv_lhs => rhs; rhs; lhs; rw [hnEq]
        _ = _ := by rw [← Real.rpow_add hnR, ← Real.rpow_add hnR]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_gcd_positive_lags_le
#print axioms Goldbach.PrivateResearch.eventually_sum_abs_primeDifferenceSingularSeries_sub_cut_at_length_le
#print axioms Goldbach.PrivateResearch.eventually_abs_weighted_primeDifferenceSingularSeries_sub_cut_at_length_le
