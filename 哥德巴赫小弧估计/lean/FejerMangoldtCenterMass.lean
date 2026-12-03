import FejerSmallCenterModel
import NearRootRationalModel
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset

namespace Goldbach.PrivateResearch

/-- Total absolute coefficient mass of the finite Mangoldt center model. -/
noncomputable def smallDenominatorMangoldtCenterMass (Q : ℕ) : ℝ :=
  ∑ i ∈ smallDenominatorModelCenters Q, ‖smallDenominatorMangoldtCenterCoeff i‖

theorem smallDenominatorMangoldtCenterMass_eq (Q : ℕ) :
    smallDenominatorMangoldtCenterMass Q =
      ∑ q ∈ Icc 1 Q, (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) := by
  simp only [smallDenominatorMangoldtCenterMass, smallDenominatorModelCenters, Finset.sum_filter,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q hq
  have hqQ := (Finset.mem_Icc.mp hq).2
  have hφ : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1).ne'
  have hCenters : (range Q).filter (fun a => a < q ∧ a.Coprime q) =
      (range q).filter (fun a => q.Coprime a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm (m := a)]
    exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le hqQ, h⟩⟩
  rw [← Finset.sum_filter, hCenters]
  simp only [smallDenominatorMangoldtCenterCoeff, norm_pow, norm_div, Complex.norm_intCast,
    Complex.norm_natCast, div_pow, sq_abs]
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime]
  field_simp [hφ]

theorem smallDenominatorMangoldtCenterMass_le_divisorSum (Q : ℕ) :
    smallDenominatorMangoldtCenterMass Q ≤ ∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ) := by
  rw [smallDenominatorMangoldtCenterMass_eq]
  apply Finset.sum_le_sum
  intro q hq
  have hq₀ : 0 < q := (Finset.mem_Icc.mp hq).1
  have hm : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hm₂ : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₀)
  calc
    _ ≤ 1 / (q.totient : ℝ) := div_le_div_of_nonneg_right hm₂ hφ.le
    _ ≤ _ := by
      apply (div_le_div_iff₀ hφ (Nat.cast_pos.mpr hq₀)).mpr
      rw [one_mul, mul_comm]
      exact_mod_cast le_totient_mul_divisorCard hq₀

theorem sum_divisorCard_div_le_harmonic_sq (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)) ≤ (harmonic Q : ℝ) ^ 2 := by
  let A := Icc 1 Q
  let P := A ×ˢ A
  let weight (p : ℕ × ℕ) := (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹
  have hA : Ioc 0 Q = A := by
    ext q
    simp only [A, Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  have hPair (q : ℕ) (hq : q ∈ A) : (q.divisors.card : ℝ) / (q : ℝ) =
      ∑ p ∈ P.filter (fun p => p.1 * p.2 = q), weight p := by
    have hq₀ : 0 < q := (Finset.mem_Icc.mp hq).1
    have hP := Nat.divisorsAntidiagonal_eq_prod_filter_of_le hq₀.ne' (Finset.mem_Icc.mp hq).2
    rw [hA] at hP
    change q.divisorsAntidiagonal = P.filter (fun p => p.1 * p.2 = q) at hP
    have hCard : q.divisorsAntidiagonal.card = q.divisors.card := by
      rw [← Nat.map_div_left_divisors, Finset.card_map]
    rw [← hCard, ← hP]
    calc
      _ = ∑ _p ∈ q.divisorsAntidiagonal, (q : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, mul_inv_rev, mul_comm]
  calc
    _ = ∑ q ∈ A, ∑ p ∈ P.filter (fun p => p.1 * p.2 = q), weight p := Finset.sum_congr rfl hPair
    _ = ∑ p ∈ P, if p.1 * p.2 ∈ A then weight p else 0 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq]
    _ ≤ ∑ p ∈ P, weight p := by
      apply Finset.sum_le_sum
      intro p _
      split
      · exact le_rfl
      · dsimp only [weight]
        positivity
    _ = _ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, P, Finset.sum_product, weight, ← Finset.mul_sum, ← Finset.sum_mul,
        pow_two, A]

theorem smallDenominatorMangoldtCenterMass_le_log_sq (Q : ℕ) :
    smallDenominatorMangoldtCenterMass Q ≤ (1 + Real.log Q) ^ 2 := by
  have hHarm : 0 ≤ (harmonic Q : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg (fun q _ => by positivity)
  exact (smallDenominatorMangoldtCenterMass_le_divisorSum Q).trans
    ((sum_divisorCard_div_le_harmonic_sq Q).trans
      (pow_le_pow_left₀ hHarm (harmonic_le_one_add_log Q) 2))

/-- For every fixed power bound on the cutoff, the model mass is eventually
bounded uniformly by any prescribed positive power of `n`. -/
theorem eventually_smallDenominatorMangoldtCenterMass_le_rpow (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, (Q : ℝ) ≤ (n : ℝ) ^ A →
      smallDenominatorMangoldtCenterMass Q ≤ (n : ℝ) ^ δ := by
  let C := max 1 A
  have hC₁ : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_logScale_le_rpow
    (ε := δ / 2) (a := C⁻¹) (by positivity) (inv_pos.mpr hC)] with n hn hnLog
  intro Q hQ
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  by_cases hQ₀ : Q = 0
  · subst Q
    simpa [smallDenominatorMangoldtCenterMass, smallDenominatorModelCenters] using
      (Real.rpow_nonneg hn₀.le δ)
  have hQpos : 0 < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ₀)
  have hLog : 1 + Real.log Q ≤ (n : ℝ) ^ (δ / 2) := calc
    _ ≤ 1 + Real.log ((n : ℝ) ^ C) := add_le_add le_rfl
      (Real.log_le_log hQpos (hQ.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (le_max_right 1 A))))
    _ = 1 + C * Real.log n := by rw [Real.log_rpow hn₀]
    _ ≤ C * (1 + Real.log n) := by linarith only [hC₁]
    _ ≤ C * (C⁻¹ * (n : ℝ) ^ (δ / 2)) := mul_le_mul_of_nonneg_left hnLog hC.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  calc
    _ ≤ (1 + Real.log Q) ^ 2 := smallDenominatorMangoldtCenterMass_le_log_sq Q
    _ ≤ ((n : ℝ) ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg Q]) hLog 2
    _ = _ := by rw [← Real.rpow_mul_natCast hn₀.le]; congr 1; norm_num

theorem norm_smallDenominatorMangoldtCorrelation_le_centerMass (Q : ℕ) (h : ℤ) :
    ‖smallDenominatorMangoldtCorrelation Q h‖ ≤ smallDenominatorMangoldtCenterMass Q := by
  unfold smallDenominatorMangoldtCorrelation finiteRationalPhaseModel smallDenominatorMangoldtCenterMass
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro p _
  rw [norm_mul, integerFourierPhase, Complex.norm_exp_ofReal_mul_I, mul_one]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.smallDenominatorMangoldtCenterMass_eq
#print axioms Goldbach.PrivateResearch.smallDenominatorMangoldtCenterMass_le_divisorSum
#print axioms Goldbach.PrivateResearch.sum_divisorCard_div_le_harmonic_sq
#print axioms Goldbach.PrivateResearch.smallDenominatorMangoldtCenterMass_le_log_sq
#print axioms Goldbach.PrivateResearch.eventually_smallDenominatorMangoldtCenterMass_le_rpow
#print axioms Goldbach.PrivateResearch.norm_smallDenominatorMangoldtCorrelation_le_centerMass
