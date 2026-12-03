import FejerMangoldtCenterMass
import FejerSquarefreeGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- A bound on the mean over every full numerator grid controls the model-weighted
sum over reduced numerators, with the denominator loss bounded by `D`. -/
theorem sum_mangoldtCenterWeight_le_of_rationalGridAverage (Q : ℕ) (w : ℝ → ℝ)
    (hw : ∀ x, 0 ≤ w x) {η D : ℝ} (hη : 0 ≤ η)
    (hD : ∀ q ∈ Icc 1 Q, (q : ℝ) ≤ (q.totient : ℝ) * D)
    (hAverage : ∀ q ∈ Icc 1 Q, Squarefree q → (∑ a ∈ range q, w ((a : ℝ) / q)) ≤ (q : ℝ) * η) :
    (∑ i ∈ smallDenominatorModelCenters Q,
      ‖smallDenominatorMangoldtCenterCoeff i‖ * w (smallDenominatorModelPoint i)) ≤
        (D * η) * smallDenominatorMangoldtCenterMass Q := by
  rw [smallDenominatorMangoldtCenterMass_eq, Finset.mul_sum]
  simp only [smallDenominatorModelCenters, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_filter]
  simp only [smallDenominatorMangoldtCenterCoeff, smallDenominatorModelPoint, norm_pow, norm_div,
    Complex.norm_intCast, Complex.norm_natCast, div_pow, sq_abs, ← Finset.mul_sum]
  by_cases hSq : Squarefree q
  swap
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hSq]
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1)
  have hSub : (range Q).filter (fun a => a < q ∧ a.Coprime q) ⊆ range q := by
    intro a ha
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.1
  have hSum := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => w ((a : ℝ) / q))
    hSub (fun a _ _ => hw _)).trans (hAverage q hq hSq)
  calc
    _ ≤ ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) * ((q : ℝ) * η) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ ≤ ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) * (((q.totient : ℝ) * D) * η) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD q hq) hη) (by positivity)
    _ = _ := by field_simp [hφ.ne']

private theorem eventually_le_totient_mul_rpow (A : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (n : ℝ) ^ A →
      (q : ℝ) ≤ (q.totient : ℝ) * (n : ℝ) ^ ρ := by
  let L := max 1 A
  let σ := ρ / (2 * L)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  obtain ⟨K, hK, hDiv⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow hσ
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (show 0 < ρ / 2 by positivity)).comp hNat).eventually_ge_atTop K
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow] with n hn hGrowth
  intro q hq hqA
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hqn : (q : ℝ) ≤ (n : ℝ) ^ L := hqA.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (le_max_right 1 A))
  have hqPow : (q : ℝ) ^ σ ≤ (n : ℝ) ^ (ρ / 2) := calc
    _ ≤ ((n : ℝ) ^ L) ^ σ := Real.rpow_le_rpow (Nat.cast_nonneg _) hqn hσ.le
    _ = _ := by
      rw [← Real.rpow_mul hn₀.le]
      congr 1
      dsimp only [σ]
      field_simp [hL.ne']
  have hτ : (q.divisors.card : ℝ) ≤ (n : ℝ) ^ ρ := calc
    _ ≤ K * (q : ℝ) ^ σ := hDiv q hq.ne'
    _ ≤ (n : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (ρ / 2) := mul_le_mul hGrowth hqPow (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring
  exact (by exact_mod_cast le_totient_mul_divisorCard hq :
    (q : ℝ) ≤ (q.totient : ℝ) * (q.divisors.card : ℝ)).trans
      (mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _))

/-- Any fixed polynomial cutoff is admissible when the full rational grid
averages have a fixed power saving. -/
theorem eventually_mangoldt_center_model_budget_of_grid_average_add (A : ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (Q : ℕ) (d : ℝ), (Q : ℝ) ≤ (n : ℝ) ^ A →
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      (∀ q ∈ Icc 1 Q, Squarefree q → (∑ a ∈ range q, w ((a : ℝ) / q + d)) ≤ (q : ℝ) * (n : ℝ) ^ (-δ)) →
      ‖triangularFejerModelPair n M J (smallDenominatorModelCenters Q)
        (fun i => smallDenominatorModelPoint i + d) smallDenominatorMangoldtCenterCoeff‖ ≤
          ε * n / (1 + Real.log n) ^ 2 := by
  let ρ : ℝ := min (δ / 4) (1 / 100)
  let β : ℝ := max (1 - δ / 2) (93 / 100)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρδ : ρ ≤ δ / 4 := min_le_left _ _
  have hρ₀ : ρ ≤ 1 / 100 := min_le_right _ _
  have hβ : β < 1 := max_lt (by linarith) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_packetFejer_bandwidth_le_rpow,
    eventually_smallDenominatorMangoldtCenterMass_le_rpow A hρ, eventually_le_totient_mul_rpow A hρ,
    eventually_const_rpow_le_log_budget (K := 7) (by norm_num) hβ hε] with n hn hBand hMassBound hRatio hBudget
  intro J Q d hQ M w hMean hAverage
  let I := smallDenominatorModelCenters Q
  let x := fun i => smallDenominatorModelPoint i + d
  let α := smallDenominatorMangoldtCenterCoeff
  let μ := ∫ t in (0 : ℝ)..1, w t
  let B : ℤ := 64 * ((M : ℤ) - 1)
  let S := Icc (-B) B
  let V := smallDenominatorMangoldtCenterMass Q
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hM : 0 < M := packetFejerMesh_pos n
  have hw (t : ℝ) : 0 ≤ w t := (fejer_weight_between_zero_and_grid hM J t).1
  have hμ : 0 ≤ μ := intervalIntegral.integral_nonneg zero_le_one (fun t _ => hw t)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hB₀ : 0 ≤ B := by dsimp only [B]; omega
  have hB : (B : ℝ) ≤ (n : ℝ) ^ (13 / 25 : ℝ) := by simpa [B, M] using hBand
  have hCountInt : (S.card : ℤ) = B + 1 - (-B) := Int.card_Icc_of_le (-B) B (by omega)
  have hCount : (S.card : ℝ) = (B : ℝ) + 1 - (-(B : ℝ)) := by exact_mod_cast hCountInt
  have hCountBound : (S.card : ℝ) ≤ 3 * (n : ℝ) ^ (13 / 25 : ℝ) := by
    have hP := Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 13 / 25)
    linarith only [hCount, hP, hB]
  have hWeighted : (∑ i ∈ I, ‖α i‖ * w (x i)) ≤ (n : ℝ) ^ (-(δ / 2)) := calc
    _ ≤ ((n : ℝ) ^ ρ * (n : ℝ) ^ (-δ)) * V :=
      sum_mangoldtCenterWeight_le_of_rationalGridAverage Q (fun t => w (t + d)) (fun t => hw _) (by positivity)
        (fun q hq => hRatio q (Finset.mem_Icc.mp hq).1
          ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hQ)) hAverage
    _ ≤ ((n : ℝ) ^ ρ * (n : ℝ) ^ (-δ)) * (n : ℝ) ^ ρ :=
      mul_le_mul_of_nonneg_left (hMassBound Q hQ) (by positivity)
    _ = (n : ℝ) ^ (ρ - δ + ρ) := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, sub_eq_add_neg]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [hρδ])
  have hMain : (n : ℝ) * (∑ i ∈ I, ‖α i‖ * w (x i)) ≤ (n : ℝ) ^ β := calc
    _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hWeighted hn₀.le
    _ = (n : ℝ) ^ (1 - δ / 2) := by rw [← Real.rpow_add hn₀, sub_eq_add_neg]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (le_max_left _ _)
  have hEdge : (S.card : ℝ) * ((B : ℝ) * μ * V) ≤ 6 * (n : ℝ) ^ β := by
    have hBr : 0 ≤ (B : ℝ) := by exact_mod_cast hB₀
    calc
      _ ≤ (3 * (n : ℝ) ^ (13 / 25 : ℝ)) *
          (((n : ℝ) ^ (13 / 25 : ℝ)) * (2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * (n : ℝ) ^ ρ) :=
        mul_le_mul hCountBound
          (mul_le_mul (mul_le_mul hB hMean hμ (by positivity)) (hMassBound Q hQ) hV (by positivity))
          (mul_nonneg (mul_nonneg hBr hμ) hV) (by positivity)
      _ = 6 * ((n : ℝ) ^ (13 / 25 : ℝ) * (n : ℝ) ^ (13 / 25 : ℝ) *
          (n : ℝ) ^ (-(3 / 25) : ℝ) * (n : ℝ) ^ ρ) := by ring
      _ = 6 * (n : ℝ) ^ (23 / 25 + ρ) := by
        rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁
        ((show (23 / 25 : ℝ) + ρ ≤ 93 / 100 by linarith only [hρ₀]).trans (le_max_right _ _))) (by norm_num)
  change ‖triangularFejerModelPair n M J I x α‖ ≤ _
  calc
    _ ≤ (n : ℝ) * (∑ i ∈ I, ‖α i‖ * w (x i)) + (S.card : ℝ) * ((B : ℝ) * μ * V) :=
      norm_triangularFejerModelPair_le_sum n M J I x α
    _ ≤ (n : ℝ) ^ β + 6 * (n : ℝ) ^ β := add_le_add hMain hEdge
    _ = 7 * (n : ℝ) ^ β := by ring
    _ ≤ _ := hBudget

theorem eventually_mangoldt_center_model_budget_of_grid_average (A : ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (Q : ℕ), (Q : ℝ) ≤ (n : ℝ) ^ A →
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      (∀ q ∈ Icc 1 Q, Squarefree q → (∑ a ∈ range q, w ((a : ℝ) / q)) ≤ (q : ℝ) * (n : ℝ) ^ (-δ)) →
      let B : ℤ := 64 * ((M : ℤ) - 1)
      ‖∑ h ∈ Icc (-B) B, ((n : ℂ) - (↑|h| : ℂ)) *
        (intervalWeightFourierMoment w h * smallDenominatorMangoldtCorrelation Q h)‖ ≤
          ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_mangoldt_center_model_budget_of_grid_average_add A hδ hε] with n hBudget
  intro J Q
  simpa only [add_zero, triangularFejerModelPair, smallDenominatorMangoldtCorrelation] using hBudget J Q 0

/-- Small denominators are supplied by near-root separation; for larger ones
only a bound averaged over numerators is required. -/
theorem eventually_nearRoot_mangoldt_center_model_budget_of_large_grid_average (A : ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ) (Q : ℕ), (Q : ℝ) ≤ (n : ℝ) ^ A →
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
        |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      (∀ q ∈ Icc 1 Q, Squarefree q → (n : ℝ) ^ (1 / 500 : ℝ) < (q : ℝ) →
        (∑ a ∈ range q, w ((a : ℝ) / q)) ≤ (q : ℝ) * (n : ℝ) ^ (-δ)) →
      let B : ℤ := 64 * ((M : ℤ) - 1)
      ‖∑ h ∈ Icc (-B) B, ((n : ℂ) - (↑|h| : ℂ)) *
        (intervalWeightFourierMoment w h * smallDenominatorMangoldtCorrelation Q h)‖ ≤
          ε * n / (1 + Real.log n) ^ 2 := by
  let η : ℝ := min δ (1 / 2)
  have hη : 0 < η := lt_min hδ (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nearRoot_fejerPow64_small_rational_le,
    eventually_mangoldt_center_model_budget_of_grid_average A hη hε] with n hn hLeak hBudget
  intro H J Q hQ M w hJ hNear hBack hMean hLarge
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  apply hBudget J Q hQ hMean
  intro q hq hSq
  by_cases hqSmall : (q : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ)
  · have hCenter (a : ℕ) : w ((a : ℝ) / q) ≤ (n : ℝ) ^ (-η) := by
      have hDist : |(a : ℝ) / q - ((a : ℤ) : ℝ) / q| ≤ 1 / (4 * (q : ℝ) * Real.sqrt n) := by
        simp only [Int.cast_natCast, sub_self, abs_zero]
        positivity
      exact (hLeak H J hJ hNear hBack q (a : ℤ) ((a : ℝ) / q) (Finset.mem_Icc.mp hq).1 hqSmall hDist).trans
        (Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg (min_le_right δ (1 / 2))))
    calc
      _ ≤ ∑ _a ∈ range q, (n : ℝ) ^ (-η) := Finset.sum_le_sum (fun a _ => hCenter a)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · exact (hLarge q hq hSq (lt_of_not_ge hqSmall)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg (min_le_left _ _))) (Nat.cast_nonneg q))

/-- The near-root half-packet grid gives the full triangular model budget for
every fixed polynomial cutoff. -/
theorem eventually_nearRoot_mangoldt_center_model_budget (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ) (Q : ℕ), (Q : ℝ) ≤ (n : ℝ) ^ A →
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M →
      (∀ x ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) x) →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
        |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      let B : ℤ := 64 * ((M : ℤ) - 1)
      ‖∑ h ∈ Icc (-B) B, ((n : ℂ) - (↑|h| : ℂ)) *
        (intervalWeightFourierMoment w h * smallDenominatorMangoldtCorrelation Q h)‖ ≤
          ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_fejer_squarefree_grid_average_le,
    eventually_nearRoot_mangoldt_center_model_budget_of_large_grid_average A
      (δ := 1 / 512000) (by norm_num) hε] with n hSquarefree hBudget
  intro H J Q hQ M w hJ hPacket hNear hBack hMean
  apply hBudget H J Q hQ hJ hNear hBack hMean
  intro q hq hSq hLarge
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
  exact ((div_le_iff₀ hq₀).mp (hSquarefree H J hJ hPacket hBack q hSq hLarge.le)).trans_eq (mul_comm _ _)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_mangoldtCenterWeight_le_of_rationalGridAverage
#print axioms Goldbach.PrivateResearch.eventually_mangoldt_center_model_budget_of_grid_average_add
#print axioms Goldbach.PrivateResearch.eventually_mangoldt_center_model_budget_of_grid_average
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_mangoldt_center_model_budget_of_large_grid_average
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_mangoldt_center_model_budget
