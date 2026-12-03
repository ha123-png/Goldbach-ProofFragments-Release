import UnconditionalSmallDenominatorTransport
import UnconditionalTailGeometry

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

def frozenQ (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

theorem standard_radius_le_outer_height {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    1 / ((q : ℝ) * Real.sqrt n) ≤ GoldbachGRHArcs.radius n (n.sqrt + 1) q :=
  standard_radius_le_rounded_height hn hq

private theorem eventually_frozenQ_ge (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ (frozenQ n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 ^ ⌈B⌉₊ : ℕ)] with n hn
  have h : ⌈B⌉₊ ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_add_right n 2))
  have hSelf : Nat.log 2 (n + 2) ≤ frozenQ n := by
    unfold frozenQ
    exact Nat.le_self_pow (by decide : 2 ≠ 0) _
  exact (Nat.le_ceil B).trans (Nat.cast_le.mpr (h.trans hSelf))

/-- Deduce the tail budget from the residual and the numerical bounds on its radius. -/
theorem eventually_frozen_smallDenominatorTail_energy_le_of_profile
    (g : ℕ → ℝ) (P : ℕ → ℕ) (δ : ℕ → ℝ)
    (hg : Tendsto g atTop atTop)
    (hProfile : ∀ᶠ n : ℕ in atTop,
      frozenQ n ^ 2 ≤ n.sqrt + 1 ∧ frozenQ n ≤ P n ∧
      0 ≤ δ n ∧ δ n ≤ 1 / 2 ∧ ((n.sqrt + 1 : ℕ) : ℝ) / n ≤ δ n ∧
      1 + Real.log (n : ℝ) ≤ g n ∧ 4 * (g n) ^ 2 ≤ (n : ℝ) ^ (1 / 6 : ℝ) ∧
      totalSpectrumError n (P n) (δ n) ≤ 12288 * (n : ℝ) / (g n) ^ 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in smallDenominatorTail n (frozenQ n) (n.sqrt + 1) (frozenQ n ^ 2),
        ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  obtain ⟨D, hD, hRatio⟩ := sum_totientRatio_le_linear
  have hε3 : 0 < ε / 3 := by positivity
  have hRise := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLogLarge := hg.eventually_ge_atTop (max 1 (8 * 12288 / (ε / 3)))
  filter_upwards [hProfile, eventually_ge_atTop (1 : ℕ), hLogLarge,
    eventually_frozenQ_ge (max 1 (4 * D / (ε / 3))),
    hRise.eventually_ge_atTop (1 / (ε / 3))] with n hData hn hG hQ hRiseN
  obtain ⟨hWH, hQP, hδ0, hδhalf, hWidth, hL, hCube, hRes⟩ := hData
  let Q := frozenQ n
  let s := Real.sqrt (n : ℝ)
  let u := (n : ℝ) ^ (1/3 : ℝ)
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hQ1 : (1 : ℝ) ≤ Q := (le_max_left _ _).trans hQ
  have hQ0 : 0 < Q := Nat.cast_pos.mp (zero_lt_one.trans_le hQ1)
  have hg1 : 1 ≤ g n := (le_max_left _ _).trans hG
  have hg0 : 0 < g n := zero_lt_one.trans_le hg1
  have hQW : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hMain := shell_energy_le_common_residual (by omega : 0 < n) hQ0 hQW hWH hQP
    hδ0 hδhalf hWidth (hRatio Q)
  have hModel :
      4 * D * (n : ℝ) * Q / ((Q ^ 2 : ℕ) : ℝ) = 4 * D * n / Q := by
    push_cast
    field_simp [(zero_lt_one.trans_le hQ1).ne']
  have hVarSmall : 8 * (12288 * (n : ℝ) / (g n) ^ 4) ≤ (ε / 3) * n := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hg0 4)).mpr
    have hg4 : g n ≤ (g n) ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hg1 (by decide : 1 ≤ 4)
    have hscale : 8 * 12288 / (ε / 3) ≤ g n := (le_max_right _ _).trans hG
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε3).mp (hscale.trans hg4)) hn₀.le
    nlinarith only [h]
  have hModelSmall : 4 * D * (n : ℝ) / Q ≤ (ε / 3) * n := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hQ1)).mpr
    have hscale : 4 * D / (ε / 3) ≤ (Q : ℝ) := (le_max_right _ _).trans hQ
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε3).mp hscale) hn₀.le
    nlinarith only [h]
  have hPrefixSmall : 2 * (u + 1) * (1 + Real.log (n : ℝ)) ^ 2 ≤ (ε / 3) * n := by
    have hU : 1 ≤ u := Real.one_le_rpow hn₁ (by norm_num)
    have hLog0 : 0 ≤ 1 + Real.log (n : ℝ) := by
      linarith only [Real.log_natCast_nonneg n]
    have hs1 : 1 / (ε / 3) ≤ s := by
      simpa only [s, Real.sqrt_eq_rpow, Function.comp_def] using hRiseN
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn₀.le
    have hsGrow := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε3).mp hs1) hs0
    calc
      _ ≤ 4 * u * (g n) ^ 2 := by
        have hg₂ := pow_le_pow_left₀ hLog0 hL 2
        have hu₂ : 2 * (u + 1) ≤ 4 * u := by linarith only [hU]
        exact mul_le_mul hu₂ hg₂ (sq_nonneg _) (by positivity)
      _ = u * (4 * (g n) ^ 2) := by ring
      _ ≤ u * (n : ℝ) ^ (1/6 : ℝ) := mul_le_mul_of_nonneg_left hCube (by linarith only [hU])
      _ = s := by
        unfold u s
        rw [← Real.rpow_add hn₀, Real.sqrt_eq_rpow]
        norm_num
      _ ≤ _ := by
        rw [← hs2]
        nlinarith only [hsGrow]
  calc
    _ ≤ 8 * totalSpectrumError n (P n) (δ n) +
        4 * D * n * Q / ((Q ^ 2 : ℕ) : ℝ) + 2 * (u + 1) * (1 + Real.log (n : ℝ)) ^ 2 := hMain
    _ ≤ 8 * (12288 * n / (g n) ^ 4) + 4 * D * n / Q +
        2 * (u + 1) * (1 + Real.log (n : ℝ)) ^ 2 := by
      rw [hModel]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRes (by norm_num)) le_rfl) le_rfl
    _ ≤ ε * (n : ℝ) := by linarith only [hVarSmall, hModelSmall, hPrefixSmall]

/-- The exact external radius 1/(q sqrt(n)) used by the standard approximation. -/
noncomputable def standardSmallDenominatorTail (n : ℕ) : Set ℝ :=
  Set.Icc 0 1 ∩
    ({t | ∃ i ∈ GoldbachGRHArcs.centers (frozenQ n),
      |t - GoldbachGRHArcs.center i| ≤ 1 / ((i.1 : ℝ) * Real.sqrt n)} \
      GoldbachGRHArcs.cap n (frozenQ n ^ 2) (frozenQ n ^ 2))

theorem eventually_standardSmallDenominatorTail_of_rounded {ε : ℝ}
    (hRounded : ∀ᶠ n : ℕ in atTop,
      (∫ t in smallDenominatorTail n (frozenQ n) (n.sqrt + 1) (frozenQ n ^ 2),
        ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤ ε * (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in standardSmallDenominatorTail n, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
        ε * (n : ℝ) := by
  filter_upwards [hRounded, eventually_ge_atTop (1 : ℕ)] with n hN hn
  have hSub : standardSmallDenominatorTail n ⊆
      smallDenominatorTail n (frozenQ n) (n.sqrt + 1) (frozenQ n ^ 2) := by
    intro t ht
    obtain ⟨i, hi, hd⟩ := ht.2.1
    have hq := (GoldbachGRHArcs.mem_centers.mp hi).1
    exact ⟨ht.1, GoldbachGRHArcs.mem_cap.mpr
      ⟨i, hi, hd.trans (standard_radius_le_outer_height hn hq)⟩, ht.2.2⟩
  have hCont : Continuous (fun t => ‖frozenCubePrimeLogSeries n t‖ ^ 2) := by
    unfold frozenCubePrimeLogSeries fullPrimeLogSeries cubePrefixPrimeLogSeries primeSeriesPhase
    fun_prop
  exact (setIntegral_mono_set (hCont.integrableOn_Icc.mono_set Set.inter_subset_left)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hSub)).trans hN

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_frozen_smallDenominatorTail_energy_le_of_profile
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_standardSmallDenominatorTail_of_rounded
