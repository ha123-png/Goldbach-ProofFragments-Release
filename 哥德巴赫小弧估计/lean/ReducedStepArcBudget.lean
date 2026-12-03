import FejerTriangularModelBudget
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.NumberTheory.Harmonic.Bounds

open Filter Finset

namespace Goldbach.PrivateResearch

noncomputable def reducedStepArcHeight (U : ℝ) (d q : ℕ) : ℕ :=
  ⌈U * (q : ℝ) / (d : ℝ)⌉₊

/-- The normalized reduced arc contains the original return radius, with
rounding enlargement bounded by one unit of reduced height. -/
theorem reducedStepArcRadius_bounds {n d q : ℕ} {H : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hq : 0 < q) (hH : 0 < H) :
    let U := (n : ℝ) / (8 * H)
    let R := (reducedStepArcHeight U d q : ℝ) / ((q : ℝ) * n)
    0 < reducedStepArcHeight U d q ∧
      1 / (8 * H * (d : ℝ)) ≤ R ∧ R < 1 / (8 * H * (d : ℝ)) + 1 / ((q : ℝ) * n) := by
  intro U R
  let v := U * (q : ℝ) / (d : ℝ)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hv : 0 < v := by dsimp only [v, U]; positivity
  have hlow : v ≤ (reducedStepArcHeight U d q : ℝ) := Nat.le_ceil v
  have hhigh : (reducedStepArcHeight U d q : ℝ) < v + 1 := Nat.ceil_lt_add_one hv.le
  have hRadius : v / ((q : ℝ) * n) = 1 / (8 * H * (d : ℝ)) := by
    dsimp only [v, U]
    field_simp
  refine ⟨Nat.cast_pos.mp (hv.trans_le hlow), ?_, ?_⟩
  · rw [← hRadius]
    exact div_le_div_of_nonneg_right hlow (by positivity)
  · rw [← hRadius, ← add_div]
    exact div_lt_div_of_pos_right hhigh (by positivity)

/-- Rational reduction preserves the center and the original radius. The
new height puts the same return inside the conventional reduced arc. -/
theorem exists_reducedStepArc_of_return {n d : ℕ} {H t : ℝ} {z : ℤ}
    (hn : 0 < n) (hd : 0 < d) (hH : 0 < H)
    (hReturn : |(d : ℝ) * t - z| ≤ 1 / (8 * H)) :
    ∃ (q : ℕ) (a : ℤ), q ∈ d.divisors ∧ a.natAbs.Coprime q ∧
      (a : ℝ) / (q : ℝ) = (z : ℝ) / (d : ℝ) ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (8 * H * (d : ℝ)) ∧
      |(q : ℝ) * t - (a : ℝ)| ≤ (reducedStepArcHeight ((n : ℝ) / (8 * H)) d q : ℝ) / n := by
  let r : ℚ := Rat.divInt z (d : ℤ)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hqR : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hDvd : r.den ∣ d := Int.natCast_dvd_natCast.mp (Rat.den_dvd z (d : ℤ))
  have hCenter : (r.num : ℝ) / (r.den : ℝ) = (z : ℝ) / (d : ℝ) := by
    rw [← Rat.cast_def r]
    simpa only [r, Int.cast_natCast] using Rat.cast_divInt_of_ne_zero (α := ℝ) z
      (show (((d : ℤ) : ℝ)) ≠ 0 by exact_mod_cast hd.ne')
  have hArc : |t - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / (8 * H * (d : ℝ)) := by
    rw [hCenter, ← div_div]
    have heq : t - (z : ℝ) / (d : ℝ) = ((d : ℝ) * t - z) / (d : ℝ) := by field_simp
    rw [heq, abs_div, abs_of_pos hdR]
    exact div_le_div_of_nonneg_right hReturn hdR.le
  refine ⟨r.den, r.num, Nat.mem_divisors.mpr ⟨hDvd, hd.ne'⟩, r.reduced, hCenter, hArc, ?_⟩
  have hScaled := hArc.trans (reducedStepArcRadius_bounds hn hd r.den_pos hH).2.1
  have heq : (r.den : ℝ) * t - (r.num : ℝ) =
      (r.den : ℝ) * (t - (r.num : ℝ) / (r.den : ℝ)) := by field_simp
  rw [heq, abs_mul, abs_of_pos hqR]
  calc
    _ ≤ (r.den : ℝ) * ((reducedStepArcHeight ((n : ℝ) / (8 * H)) d r.den : ℝ) /
        ((r.den : ℝ) * n)) := mul_le_mul_of_nonneg_left hScaled hqR.le
    _ = _ := by field_simp

/-- Complementary divisors convert the total fractional height to a harmonic
sum. Each ceiling contributes at most one additional unit. -/
theorem sum_reducedStepArcHeight_le {U : ℝ} (hU : 0 ≤ U) {d : ℕ} (hd : 0 < d) :
    (∑ q ∈ d.divisors, (reducedStepArcHeight U d q : ℝ)) ≤
      U * (1 + Real.log d) + d := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsub : d.divisors ⊆ Icc 1 d := by
    intro q hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq, Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hq)⟩
  have hFrac (q : ℕ) (hq : q ∈ d.divisors) :
      U * (q : ℝ) / (d : ℝ) = U * ((d / q : ℕ) : ℝ)⁻¹ := by
    let r := d / q
    have hqd := Nat.dvd_of_mem_divisors hq
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hq)
    have hEq : (r : ℝ) * (q : ℝ) = d := by exact_mod_cast Nat.div_mul_cancel hqd
    have hr : (r : ℝ) ≠ 0 := by
      intro he
      rw [he, zero_mul] at hEq
      exact hdR.ne' hEq.symm
    change U * (q : ℝ) / (d : ℝ) = U * (r : ℝ)⁻¹
    calc
      _ = U * (q : ℝ) / ((r : ℝ) * (q : ℝ)) := by rw [hEq]
      _ = _ := by field_simp
  have hCard : (d.divisors.card : ℝ) ≤ d := by
    exact_mod_cast (card_le_card hsub).trans_eq (by simp [Nat.card_Icc] : (Icc 1 d).card = d)
  have hHarm : (∑ q ∈ d.divisors, (q : ℝ)⁻¹) ≤ 1 + Real.log d := calc
    _ ≤ ∑ q ∈ Icc 1 d, (q : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic d : ℝ) := by rw [harmonic_eq_sum_Icc]; simp
    _ ≤ _ := harmonic_le_one_add_log d
  calc
    _ ≤ ∑ q ∈ d.divisors, (U * (q : ℝ) / (d : ℝ) + 1) := by
      apply sum_le_sum
      intro q _
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ U * (q : ℝ) / (d : ℝ))).le
    _ = U * (∑ q ∈ d.divisors, (q : ℝ)⁻¹) + (d.divisors.card : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum,
        ← Nat.sum_div_divisors d (fun q : ℕ => (U * (q : ℝ)⁻¹))]
      exact congrArg (fun a : ℝ => a + (d.divisors.card : ℝ)) (sum_congr rfl hFrac)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hHarm hU) hCard

/-- Summing the per-denominator energy estimate over a finite family of steps. -/
theorem sum_reducedStepArcEnergy_le (D : Finset ℕ) (E : ℕ → ℕ → ℝ)
    {U C W A : ℝ} (hU : 0 ≤ U) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ A)
    (hE : ∀ d ∈ D, ∀ q ∈ d.divisors, E d q ≤ C * W * (reducedStepArcHeight U d q : ℝ)) :
    (∑ d ∈ D, ∑ q ∈ d.divisors, E d q) ≤
      C * W * (D.card : ℝ) * (U * (1 + Real.log A) + A) := by
  calc
    _ ≤ ∑ d ∈ D, C * W * (U * (1 + Real.log A) + A) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd₀, hdA⟩ := hD d hd
      have hHeight := sum_reducedStepArcHeight_le hU hd₀
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hd₀) hdA
      calc
        _ ≤ ∑ q ∈ d.divisors, C * W * (reducedStepArcHeight U d q : ℝ) := sum_le_sum (hE d hd)
        _ = C * W * (∑ q ∈ d.divisors, (reducedStepArcHeight U d q : ℝ)) := (mul_sum ..).symm
        _ ≤ C * W * (U * (1 + Real.log d) + d) := mul_le_mul_of_nonneg_left hHeight (mul_nonneg hC hW)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hU) hdA) (mul_nonneg hC hW)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- A logarithmic-square number of steps and heights derived from
`H` at least a constant times the tenth logarithmic power fit any prescribed budget. -/
theorem eventually_sum_reducedStepArcEnergy_le_log_budget {C C₀ cH ε : ℝ}
    (hC : 0 < C) (hC₀ : 0 < C₀) (hcH : 0 < cH) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Finset ℕ) (H : ℝ) (E : ℕ → ℕ → ℝ),
      let L := 1 + Real.log (n : ℝ)
      let U := (n : ℝ) / (8 * H)
      cH * L^10 ≤ H → (D.card : ℝ) ≤ C₀ * L^2 →
      (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ (n : ℝ)^(1 / 2 : ℝ)) →
      (∀ d ∈ D, ∀ q ∈ d.divisors,
        E d q ≤ C * L^4 * (reducedStepArcHeight U d q : ℝ)) →
      (∑ d ∈ D, ∑ q ∈ d.divisors, E d q) ≤ ε * n / L^2 := by
  let K := C * C₀
  have hK : 0 < K := mul_pos hC hC₀
  have hLogLarge := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (K / (4 * cH * ε))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLogLarge,
    eventually_logScale_le_rpow (ε := 1 / 24) (a := 1) (by norm_num) (by norm_num),
    eventually_const_rpow_le_log_budget (β := 3 / 4) hK (by norm_num) (half_pos hε)]
    with n hn hLarge hLog hTail
  intro D H E L U hH hCard hD hE
  let x : ℝ := n
  let A := x^(1 / 2 : ℝ)
  have hx₁ : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hL₁ : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hH₀ : 0 < H := (show 0 < cH * L^10 by positivity).trans_le hH
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hA₁ : 1 ≤ A := Real.one_le_rpow hx₁ (by norm_num)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA₁
  have hAx : A ≤ x := by
    simpa only [A, Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hAlog : 1 + Real.log A ≤ L := add_le_add le_rfl (Real.log_le_log hA₀ hAx)
  have hAlog₀ : 0 ≤ 1 + Real.log A := by linarith only [Real.log_nonneg hA₁]
  have hHeightTerm : U * L^7 ≤ x / (8 * cH * L^3) := calc
    _ ≤ (x / (8 * (cH * L^10))) * L^7 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left hx.le (by positivity)
        (mul_le_mul_of_nonneg_left hH (by norm_num))
    _ = _ := by field_simp
  have hBound : (∑ d ∈ D, ∑ q ∈ d.divisors, E d q) ≤
       K * (x / (8 * cH * L^3) + A * L^6) := calc
    _ ≤ C * L^4 * (D.card : ℝ) * (U * (1 + Real.log A) + A) :=
      sum_reducedStepArcEnergy_le D E hU hC.le (by positivity) hD hE
    _ ≤ C * L^4 * (C₀ * L^2) * (U * L + A) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hCard (by positivity))
        (add_le_add (mul_le_mul_of_nonneg_left hAlog hU) le_rfl) (by positivity) (by positivity)
    _ = K * (U * L^7 + A * L^6) := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hHeightTerm le_rfl) hK.le
  change K / (4 * cH * ε) ≤ Real.log (n : ℝ) at hLarge
  have hLogThreshold : K / (4 * cH * ε) ≤ L := hLarge.trans (by dsimp only [L]; linarith)
  have hMain : K * (x / (8 * cH * L^3)) ≤ (ε / 2) * x / L^2 := calc
    _ = (K / (8 * cH * L)) * (x / L^2) := by field_simp
    _ ≤ (ε / 2) * (x / L^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [(div_le_iff₀ (show 0 < 4 * cH * ε by positivity)).mp hLogThreshold]
    _ = _ := by ring
  have hLpow : L^6 ≤ x^(1 / 4 : ℝ) := calc
    _ ≤ (x^(1 / 24 : ℝ))^6 := pow_le_pow_left₀ (by positivity)
      (by simpa only [one_mul] using hLog) 6
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hRounding : K * (A * L^6) ≤ (ε / 2) * x / L^2 := calc
    _ ≤ K * (A * x^(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLpow hA₀.le) hK.le
    _ = K * x^(3 / 4 : ℝ) := by dsimp only [A]; rw [← Real.rpow_add hx]; norm_num
    _ ≤ _ := hTail
  have hResult : (∑ d ∈ D, ∑ q ∈ d.divisors, E d q) ≤ ε * x / L^2 :=
    hBound.trans (by rw [mul_add]; exact (add_le_add hMain hRounding).trans_eq (by ring))
  simpa only [div_eq_mul_inv, inv_pow, x] using hResult

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.reducedStepArcRadius_bounds
#print axioms Goldbach.PrivateResearch.exists_reducedStepArc_of_return
#print axioms Goldbach.PrivateResearch.sum_reducedStepArcHeight_le
#print axioms Goldbach.PrivateResearch.sum_reducedStepArcEnergy_le
#print axioms Goldbach.PrivateResearch.eventually_sum_reducedStepArcEnergy_le_log_budget
