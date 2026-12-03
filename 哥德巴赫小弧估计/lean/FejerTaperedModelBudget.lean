import FejerTaperedCenterModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The exact-overlap Mangoldt model tested by one common lag taper. -/
noncomputable def fejerTaperedMangoldtModelPair (n M Q : ℕ) (J : Finset ℕ)
    (T : ℤ → ℝ) (p : ℤ → Prop) [DecidablePred p] : ℂ :=
  let B : ℤ := 64 * ((M : ℤ) - 1)
  ∑ h ∈ (Icc (-B) B).filter p, (T h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
    (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * smallDenominatorMangoldtCorrelation Q h))

private theorem sum_center_taper_filter_eq (n : ℕ) (B : ℤ) (w : ℝ → ℝ) (T : ℤ → ℝ)
    (x : ℝ) (p : ℤ → Prop) [DecidablePred p] (s : ℂ)
    (hs : ∀ h : ℤ, (if p h then (1 : ℂ) else 0) = (1 + s * (-1 : ℂ) ^ (-h)) / 2) :
    (∑ h ∈ (Icc (-B) B).filter p, (T h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
        (intervalWeightFourierMoment w h * integerFourierPhase (-h) x))) =
      (taperedCenterPhasePair n B w T x + s * taperedCenterPhasePair n B w T (x + 1 / 2)) / 2 := by
  let S := Icc (-B) B
  let V (x : ℝ) (h : ℤ) := (T h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
    (intervalWeightFourierMoment w h * integerFourierPhase (-h) x))
  change (∑ h ∈ S.filter p, V x h) = ((∑ h ∈ S, V x h) + s * (∑ h ∈ S, V (x + 1 / 2) h)) / 2
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  have hShift : V (x + 1 / 2) h = (-1 : ℂ) ^ (-h) * V x h := by
    dsimp only [V]
    rw [integerFourierPhase_add_half]
    ring
  rw [hShift]
  calc
    (if p h then V x h else 0) = (if p h then (1 : ℂ) else 0) * V x h := by split <;> simp
    _ = _ := by rw [hs]; ring

private theorem norm_fejerTaperedMangoldtModelPair_le_mass_mul (n M Q : ℕ) (J : Finset ℕ)
    (T : ℤ → ℝ) (p : ℤ → Prop) [DecidablePred p] {K : ℝ}
    (hPoint : ∀ x : ℝ,
      let B : ℤ := 64 * ((M : ℤ) - 1)
      ‖∑ h ∈ (Icc (-B) B).filter p, (T h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
        (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * integerFourierPhase (-h) x))‖ ≤ K) :
    ‖fejerTaperedMangoldtModelPair n M Q J T p‖ ≤ smallDenominatorMangoldtCenterMass Q * K := by
  let B : ℤ := 64 * ((M : ℤ) - 1)
  let S := (Icc (-B) B).filter p
  let I := smallDenominatorModelCenters Q
  let x := smallDenominatorModelPoint
  let α := smallDenominatorMangoldtCenterCoeff
  let U (y : ℝ) (h : ℤ) := (T h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
    (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * integerFourierPhase (-h) y))
  have hExpand : fejerTaperedMangoldtModelPair n M Q J T p = ∑ i ∈ I, α i * ∑ h ∈ S, U (x i) h := by
    unfold fejerTaperedMangoldtModelPair smallDenominatorMangoldtCorrelation finiteRationalPhaseModel
    change (∑ h ∈ S, (T h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
      (intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h *
        ∑ i ∈ I, α i * integerFourierPhase (-h) (x i)))) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [U]
    ring
  rw [hExpand, smallDenominatorMangoldtCenterMass, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hPoint (x i)) (norm_nonneg _)

/-- The sliding-window taper pays the full or parity-filtered singular-series
model with the same bandwidth as for the genuine coefficients. -/
theorem eventually_triangular_fejer_mangoldt_model_budget (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      J ⊆ range M →
      (∀ x ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) x) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      ∀ (R Q : ℕ), 0 < R → R ≤ packetBandRadius n → (Q : ℝ) ≤ (n : ℝ) ^ A →
        let T := triangularLagWeight R
        let K := ε * n / (1 + Real.log n) ^ 2
        ‖fejerTaperedMangoldtModelPair n M Q J T (fun _ => True)‖ ≤ K ∧
        ‖fejerTaperedMangoldtModelPair n M Q J T Odd‖ ≤ K ∧
        ‖fejerTaperedMangoldtModelPair n M Q J T Even‖ ≤ K := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_packet_band_radius_scale,
    eventually_triangularFejerGram_nonneg_and_le,
    eventually_smallDenominatorMangoldtCenterMass_le_rpow A (δ := 1 / 40000) (by norm_num),
    eventually_const_rpow_le_log_budget (K := 1) (β := 1 - 1 / 40000) (by norm_num) (by norm_num) hε]
    with n hn hRadius hGram hMass hLog
  intro H J M hJ hPeak hBack R Q hR hRmax hQ
  let B : ℤ := 64 * ((M : ℤ) - 1)
  let w := shiftedFejerPowerSum M J 64
  let T := triangularLagWeight R
  let K : ℝ := (n : ℝ) ^ (-(1 / 20000) : ℝ) * (n : ℝ)
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hRn : R ≤ n := hRmax.trans (Nat.cast_le.mp (hRadius.2.1.trans (calc
    (n : ℝ) ^ (6 / 25 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    _ = _ := Real.rpow_one _)))
  have hBand (h : ℤ) (hh : B < |h|) : intervalWeightFourierMoment w h = 0 :=
    integral_shiftedFejerPow64_mul_phase_eq_zero M J h hh
  have hCenter (x : ℝ) : ‖taperedCenterPhasePair n B w T x‖ ≤ K := by
    let c (k : ℕ) := if k < n then integerFourierPhase (-(k : ℤ)) x else 0
    rw [triangular_centerPhasePair_eq_weightedGram hRn B w hBand x]
    obtain ⟨hNonneg, hGramBound⟩ := hGram H J hJ hPeak hBack R hR hRmax c
    have hCoeff : (∑ k ∈ range (n + 1), ‖c k‖ ^ 2) = (n : ℝ) := by
      rw [Finset.sum_range_succ]
      simp only [c, lt_irrefl, ite_false, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      calc
        _ = ∑ _k ∈ range n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ite_eq_left (Finset.mem_range.mp hk), integerFourierPhase, Complex.norm_exp_ofReal_mul_I, one_pow]
        _ = _ := by simp
    change ‖(triangularGramSum n R (weightedGramEntry w c) : ℂ)‖ ≤ K
    rw [Complex.norm_real, Real.norm_of_nonneg hNonneg]
    exact hGramBound.trans_eq (congrArg (fun y : ℝ => (n : ℝ) ^ (-(1 / 20000) : ℝ) * y) hCoeff)
  have hBudget : smallDenominatorMangoldtCenterMass Q * K ≤ ε * n / (1 + Real.log n) ^ 2 := calc
    _ ≤ (n : ℝ) ^ (1 / 40000 : ℝ) * K := mul_le_mul_of_nonneg_right (hMass Q hQ) (by dsimp [K]; positivity)
    _ = (n : ℝ) ^ (1 - 1 / 40000 : ℝ) := by
      dsimp only [K]
      calc
        _ = ((n : ℝ) ^ (1 / 40000 : ℝ) * (n : ℝ) ^ (-(1 / 20000) : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one, mul_assoc]
        _ = _ := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num
    _ ≤ _ := by simpa only [one_mul] using hLog
  have hParity (p : ℤ → Prop) [DecidablePred p] (s : ℝ) (hs₀ : |s| = 1)
      (hs : ∀ h : ℤ, (if p h then (1 : ℂ) else 0) = (1 + (s : ℂ) * (-1 : ℂ) ^ (-h)) / 2) :
      ‖fejerTaperedMangoldtModelPair n M Q J T p‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
    apply (norm_fejerTaperedMangoldtModelPair_le_mass_mul n M Q J T p (K := K) ?_).trans hBudget
    intro x
    change ‖∑ h ∈ (Icc (-B) B).filter p, (T h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
      (intervalWeightFourierMoment w h * integerFourierPhase (-h) x))‖ ≤ K
    rw [sum_center_taper_filter_eq n B w T x p (s : ℂ) hs]
    exact norm_half_signed_sum_le hs₀ (hCenter x) (hCenter (x + 1 / 2))
  refine ⟨?_, hParity Odd (-1) (by norm_num) ?_, hParity Even 1 (by norm_num) ?_⟩
  · apply (norm_fejerTaperedMangoldtModelPair_le_mass_mul n M Q J T (fun _ => True) (K := K) ?_).trans hBudget
    intro x
    simpa only [Finset.filter_true, taperedCenterPhasePair] using hCenter x
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one] using odd_indicator_eq
  · simpa only [Complex.ofReal_one] using even_indicator_eq

theorem fejerTaperedMangoldtModelPair_plateau_eq (n M Q r : ℕ) (J : Finset ℕ)
    (p : ℤ → Prop) [DecidablePred p] :
    fejerTaperedMangoldtModelPair n M Q J (plateauLagWeight r) p =
      2 * fejerTaperedMangoldtModelPair n M Q J (triangularLagWeight (2 * r)) p -
        fejerTaperedMangoldtModelPair n M Q J (triangularLagWeight r) p := by
  simp only [fejerTaperedMangoldtModelPair, plateauLagWeight, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The flat top pays the same budget on every lag and separately on each
parity, leaving the error tapered by `1 - plateauLagWeight r`. -/
theorem eventually_plateau_fejer_mangoldt_model_budget (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      J ⊆ range M →
      (∀ x ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) x) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      ∀ (r Q : ℕ), 0 < r → 2 * r ≤ packetBandRadius n → (Q : ℝ) ≤ (n : ℝ) ^ A →
        let T := plateauLagWeight r
        let K := ε * n / (1 + Real.log n) ^ 2
        ‖fejerTaperedMangoldtModelPair n M Q J T (fun _ => True)‖ ≤ K ∧
        ‖fejerTaperedMangoldtModelPair n M Q J T Odd‖ ≤ K ∧
        ‖fejerTaperedMangoldtModelPair n M Q J T Even‖ ≤ K := by
  filter_upwards [eventually_triangular_fejer_mangoldt_model_budget A (ε := ε / 3) (by positivity)] with n hTri
  intro H J M hJ hPeak hBack r Q hr hrRadius hQ
  obtain ⟨hFull, hOdd, hEven⟩ := hTri H J hJ hPeak hBack r Q hr (by omega) hQ
  obtain ⟨hFull', hOdd', hEven'⟩ := hTri H J hJ hPeak hBack (2 * r) Q (by omega) hrRadius hQ
  let η := (ε / 3) * n / (1 + Real.log n) ^ 2
  have hPay (p : ℤ → Prop) [DecidablePred p]
      (h₁ : ‖fejerTaperedMangoldtModelPair n M Q J (triangularLagWeight r) p‖ ≤ η)
      (h₂ : ‖fejerTaperedMangoldtModelPair n M Q J (triangularLagWeight (2 * r)) p‖ ≤ η) :
      ‖fejerTaperedMangoldtModelPair n M Q J (plateauLagWeight r) p‖ ≤ ε * n / (1 + Real.log n) ^ 2 := by
    rw [fejerTaperedMangoldtModelPair_plateau_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ 2 * η + η := add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h₁
      _ = _ := by dsimp only [η]; ring
  exact ⟨hPay (fun _ => True) hFull hFull', hPay Odd hOdd hOdd', hPay Even hEven hEven'⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_triangular_fejer_mangoldt_model_budget
#print axioms Goldbach.PrivateResearch.fejerTaperedMangoldtModelPair_plateau_eq
#print axioms Goldbach.PrivateResearch.eventually_plateau_fejer_mangoldt_model_budget
