import FejerCenterAverageBudget
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

theorem integerFourierPhase_add_half (h : ℤ) (t : ℝ) :
    integerFourierPhase h (t + 1 / 2) = (-1 : ℂ) ^ h * integerFourierPhase h t := by
  unfold integerFourierPhase
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem finiteRationalPhaseModel_add_half {ι : Type*} (I : Finset ι)
    (x : ι → ℝ) (α : ι → ℂ) (h : ℤ) :
    finiteRationalPhaseModel I (fun i => x i + 1 / 2) α h =
      (-1 : ℂ) ^ (-h) * finiteRationalPhaseModel I x α h := by
  simp only [finiteRationalPhaseModel, integerFourierPhase_add_half, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A parity indicator pairs the original phase model with its half-period translate. -/
theorem triangularFejerModelPair_filter_eq {ι : Type*} (n M : ℕ) (J : Finset ℕ) (I : Finset ι)
    (x : ι → ℝ) (α : ι → ℂ) (p : ℤ → Prop) [DecidablePred p] (s : ℂ)
    (hs : ∀ h : ℤ, (if p h then (1 : ℂ) else 0) = (1 + s * (-1 : ℂ) ^ (-h)) / 2) :
    let B : ℤ := 64 * ((M : ℤ) - 1)
    (∑ h ∈ (Icc (-B) B).filter p, ((n : ℂ) - (↑|h| : ℂ)) *
        (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h)) =
      (triangularFejerModelPair n M J I x α +
        s * triangularFejerModelPair n M J I (fun i => x i + 1 / 2) α) / 2 := by
  intro B
  let S := Icc (-B) B
  let V (h : ℤ) := ((n : ℂ) - (↑|h| : ℂ)) *
    (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h)
  let V' (h : ℤ) := ((n : ℂ) - (↑|h| : ℂ)) *
    (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h *
      finiteRationalPhaseModel I (fun i => x i + 1 / 2) α h)
  have hTranslate (h : ℤ) : V' h = (-1 : ℂ) ^ (-h) * V h := by
    dsimp only [V', V]
    rw [finiteRationalPhaseModel_add_half]
    ring
  change (∑ h ∈ S.filter p, V h) = ((∑ h ∈ S, V h) + s * (∑ h ∈ S, V' h)) / 2
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  rw [hTranslate]
  calc
    (if p h then V h else 0) = (if p h then (1 : ℂ) else 0) * V h := by
      split <;> simp
    _ = _ := by rw [hs]; ring

theorem odd_indicator_eq (h : ℤ) :
    (if Odd h then (1 : ℂ) else 0) = (1 + (-1 : ℂ) * (-1 : ℂ) ^ (-h)) / 2 := by
  by_cases he : Even (-h)
  · have he' : Even h := by simpa using he.neg
    norm_num [Int.not_odd_iff_even.mpr he', he.neg_one_zpow]
  · have ho := Int.not_even_iff_odd.mp he
    have ho' : Odd h := by simpa using ho.neg
    norm_num [ho', ho.neg_one_zpow]

theorem even_indicator_eq (h : ℤ) :
    (if Even h then (1 : ℂ) else 0) = (1 + (1 : ℂ) * (-1 : ℂ) ^ (-h)) / 2 := by
  by_cases he : Even (-h)
  · have he' : Even h := by simpa using he.neg
    norm_num [he', he.neg_one_zpow]
  · have he' : ¬ Even h := fun hh => he hh.neg
    have ho := Int.not_even_iff_odd.mp he
    norm_num [he', ho.neg_one_zpow]

theorem norm_half_signed_sum_le {x y : ℂ} {s A : ℝ} (hs : |s| = 1)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) :
    ‖(x + (s : ℂ) * y) / 2‖ ≤ A := by
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs, one_mul]
  linarith only [hx, hy]

theorem norm_triangularFejerModelPair_parity_le {ι : Type*} (n M : ℕ) (J : Finset ℕ)
    (I : Finset ι) (x : ι → ℝ) (α : ι → ℂ) {A : ℝ}
    (hOriginal : ‖triangularFejerModelPair n M J I x α‖ ≤ A)
    (hShifted : ‖triangularFejerModelPair n M J I (fun i => x i + 1 / 2) α‖ ≤ A) :
    let B : ℤ := 64 * ((M : ℤ) - 1)
    let V (h : ℤ) := ((n : ℂ) - (↑|h| : ℂ)) *
      (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h)
    ‖∑ h ∈ (Icc (-B) B).filter Odd, V h‖ ≤ A ∧ ‖∑ h ∈ (Icc (-B) B).filter Even, V h‖ ≤ A := by
  intro B V
  constructor
  · change ‖∑ h ∈ (Icc (-B) B).filter Odd, ((n : ℂ) - (↑|h| : ℂ)) *
      (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h)‖ ≤ _
    rw [triangularFejerModelPair_filter_eq n M J I x α Odd (-1) odd_indicator_eq]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      norm_half_signed_sum_le (s := -1) (by norm_num) hOriginal hShifted
  · change ‖∑ h ∈ (Icc (-B) B).filter Even, ((n : ℂ) - (↑|h| : ℂ)) *
      (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * finiteRationalPhaseModel I x α h)‖ ≤ _
    rw [triangularFejerModelPair_filter_eq n M J I x α Even 1 even_indicator_eq]
    simpa only [Complex.ofReal_one] using norm_half_signed_sum_le (s := 1) (by norm_num) hOriginal hShifted

/-- The small-denominator triangular Mangoldt model pays an arbitrary logarithmic
budget separately on odd and even lags. Both phase models have denominator at most `2Q`. -/
theorem eventually_nearRoot_smallDenominatorMangoldtCorrelation_parity_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range (packetFejerMesh n) →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ,
        |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      ∀ Q : ℕ, 2 * (Q : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) →
        let B : ℤ := 64 * ((packetFejerMesh n : ℤ) - 1)
        let V (h : ℤ) := ((n : ℂ) - (↑|h| : ℂ)) *
          (intervalWeightFourierMoment (shiftedFejerPowerSum (packetFejerMesh n) J 64) h *
            smallDenominatorMangoldtCorrelation Q h)
        ‖∑ h ∈ (Icc (-B) B).filter Odd, V h‖ ≤ ε * n / (1 + Real.log n) ^ 2 ∧
        ‖∑ h ∈ (Icc (-B) B).filter Even, V h‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_packetFejer_bandwidth_le_rpow,
    eventually_nearRoot_fejerPow64_small_rational_le,
    eventually_smallDenominator_triangularFejerModelPair_at_le hε] with n hn hBand hLeak hBudget
  intro H J hJ hNear hBack hMean Q hQ B V
  let M := packetFejerMesh n
  let I := smallDenominatorModelCenters Q
  let x := smallDenominatorModelPoint
  let α := smallDenominatorMangoldtCenterCoeff
  have hBounds (i : ℕ × ℕ) (hi : i ∈ I) : 0 < i.1 ∧ i.1 ≤ Q :=
    mem_Icc.mp (mem_product.mp (mem_filter.mp hi).1).1
  have hPair (k : ℤ) : ‖triangularFejerModelPair n M J I (fun i => x i + (k : ℝ) / 2) α‖ ≤
      ε * n / (1 + Real.log n) ^ 2 := by
    apply hBudget M Q J _ α (packetFejerMesh_pos n) (by linarith [Nat.cast_nonneg (α := ℝ) Q]) hBand hMean
    · exact fun i hi => norm_smallDenominatorMangoldtCenterCoeff_le (hBounds i hi).1
    intro i hi
    obtain ⟨hi₀, hiQ⟩ := hBounds i hi
    have hiR : 0 < (i.1 : ℝ) := Nat.cast_pos.mpr hi₀
    have hDen : ((2 * i.1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) := by
      push_cast
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hiQ) (by norm_num)).trans hQ
    let a : ℤ := 2 * (i.2 : ℤ) + k * (i.1 : ℤ)
    have hCenter : x i + (k : ℝ) / 2 = (a : ℝ) / ((2 * i.1 : ℕ) : ℝ) := by
      dsimp only [x, smallDenominatorModelPoint, a]
      push_cast
      field_simp [hiR.ne']
    have hAt := hLeak H J hJ hNear hBack (2 * i.1) a (x i + (k : ℝ) / 2)
      (by omega) hDen (by rw [hCenter, sub_self, abs_zero]; positivity)
    exact hAt.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))
  have hOriginal : ‖triangularFejerModelPair n M J I x α‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
    simpa using hPair 0
  have hShifted : ‖triangularFejerModelPair n M J I (fun i => x i + 1 / 2) α‖ ≤
      ε * n / (1 + Real.log n) ^ 2 := by
    simpa only [Int.cast_one] using hPair 1
  exact norm_triangularFejerModelPair_parity_le n M J I x α hOriginal hShifted

/-- On a near-root half-packet grid, both parities fit any fixed logarithmic
budget for every fixed polynomial cutoff. -/
theorem eventually_nearRoot_mangoldt_center_model_parity_budget (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ) (Q : ℕ), (Q : ℝ) ≤ (n : ℝ) ^ A →
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M →
      (∀ x ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) x) →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      (∫ t in (0 : ℝ)..1, w t) ≤ 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) →
      let B : ℤ := 64 * ((M : ℤ) - 1)
      let V (h : ℤ) := ((n : ℂ) - (↑|h| : ℂ)) *
        (intervalWeightFourierMoment w h * smallDenominatorMangoldtCorrelation Q h)
      ‖∑ h ∈ (Icc (-B) B).filter Odd, V h‖ ≤ ε * n / (1 + Real.log n) ^ 2 ∧
      ‖∑ h ∈ (Icc (-B) B).filter Even, V h‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1024000)).comp hNat).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nearRoot_fejer_squarefree_grid_sums_le,
    eventually_mangoldt_center_model_budget_of_grid_average_add A
      (δ := 1 / 1024000) (by norm_num) hε, hGrow] with n hn hGrid hBudget hGrowth
  intro H J Q hQ M w hJ hPacket hNear hBack hMean
  let I := smallDenominatorModelCenters Q
  let x := smallDenominatorModelPoint
  let α := smallDenominatorMangoldtCenterCoeff
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hAbsorb : 2 * (n : ℝ) ^ (-(1 / 512000) : ℝ) ≤ (n : ℝ) ^ (-(1 / 1024000) : ℝ) := calc
    _ ≤ (n : ℝ) ^ (1 / 1024000 : ℝ) * (n : ℝ) ^ (-(1 / 512000) : ℝ) :=
      mul_le_mul_of_nonneg_right hGrowth (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hOriginal : ‖triangularFejerModelPair n M J I x α‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
    have hUnshifted (q : ℕ) (hq : q ∈ Icc 1 Q) (hSq : Squarefree q) :
        (∑ a ∈ range q, w ((a : ℝ) / q + 0)) ≤ (q : ℝ) * (n : ℝ) ^ (-(1 / 1024000) : ℝ) := by
      simp only [add_zero]
      exact (hGrid H J hJ hPacket hNear hBack q (Finset.mem_Icc.mp hq).1 hSq).1.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (Nat.cast_nonneg q))
    simpa only [add_zero] using hBudget J Q 0 hQ hMean hUnshifted
  have hShifted : ‖triangularFejerModelPair n M J I (fun i => x i + 1 / 2) α‖ ≤
      ε * n / (1 + Real.log n) ^ 2 := by
    apply hBudget J Q (1 / 2) hQ hMean
    intro q hq hSq
    exact (hGrid H J hJ hPacket hNear hBack q (Finset.mem_Icc.mp hq).1 hSq).2.trans
      (mul_le_mul_of_nonneg_left hAbsorb (Nat.cast_nonneg q))
  exact norm_triangularFejerModelPair_parity_le n M J I x α hOriginal hShifted

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.triangularFejerModelPair_filter_eq
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_smallDenominatorMangoldtCorrelation_parity_budget
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_mangoldt_center_model_parity_budget
