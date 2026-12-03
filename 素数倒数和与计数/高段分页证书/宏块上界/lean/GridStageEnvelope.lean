import GridStageEnvelopeData
import GridLiMacroIntegration

namespace MertensStageEnvelope

open Finset MertensGlobalLmo MertensGridEdges MertensPiPsi

def stageWithNat {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem stageWithNat_eq {α : Type} (f : ℕ → α) (n : ℕ) : stageWithNat f n = f n := by
  cases n <;> rfl

def stageSummaryCheck (p : ℕ) : Bool :=
  stageWithNat (fun row =>
    let info := stagePanelSummary p
    decide (info.intercept = (∑ c : Fin 26, (stageChannelCode row c).1) ∧
      info.slope = (∑ c : Fin 26, (stageChannelCode row c).2))) (stagePanelWord p)

theorem stage_summary_of_check {p : ℕ} (h : stageSummaryCheck p = true) :
    (stagePanelSummary p).intercept = (∑ c : Fin 26, (stageChannelCode (stagePanelWord p) c).1) ∧
      (stagePanelSummary p).slope = (∑ c : Fin 26, (stageChannelCode (stagePanelWord p) c).2) := by
  simpa only [stageSummaryCheck, stageWithNat_eq, decide_eq_true_eq] using h

def stageBlockGap (info : StagePanelSummary) (first : ℕ) (code : ℤ × ℤ) (i : ℕ) : ℤ :=
  let q : ℤ := stageDenominator info
  q * (2456 + info.intercept - (code.1 + code.2) - certifiedStageSpare) +
    (first : ℤ) * info.slope - 26 * (q - 1) +
      (i : ℤ) * (info.slope - q * code.2)

def stageBlockCheck (t : ℕ) : Bool :=
  let p := stagePanelFor t
  let info := stagePanelSummary p
  let start := 1024 * t
  let width := macroWidth t
  let first := start - info.start
  let code := certifiedMacroLiUpper128 t
  decide (p < stagePanelCount ∧ info.start ≤ start ∧ start + width ≤ info.start + info.width ∧
    0 ≤ stageBlockGap info first code 0 ∧ 0 ≤ stageBlockGap info first code (width - 1))

def stageCheckRange (check : ℕ → Bool) (first count : ℕ) : Bool :=
  (List.range count).all (fun i => check (first + i))

theorem stage_check_range_sound {check : ℕ → Bool} {first count i : ℕ} (hi : i < count)
    (h : stageCheckRange check first count = true) : check (first + i) = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem affine_nonneg_between (a b : ℤ) {i last : ℕ} (hi : i ≤ last)
    (hleft : 0 ≤ a) (hright : 0 ≤ a + (last : ℤ) * b) : 0 ≤ a + (i : ℤ) * b := by
  have hiR : (i : ℤ) ≤ last := by exact_mod_cast hi
  by_cases hb : 0 ≤ b
  · exact add_nonneg hleft (mul_nonneg (Int.natCast_nonneg _) hb)
  · exact hright.trans (add_le_add_right (mul_le_mul_of_nonpos_right hiR (le_of_not_ge hb)) a)

private theorem stage_block_gap_between (info : StagePanelSummary) (first : ℕ)
    (code : ℤ × ℤ) {i last : ℕ} (hi : i ≤ last)
    (hleft : 0 ≤ stageBlockGap info first code 0)
    (hright : 0 ≤ stageBlockGap info first code last) :
    0 ≤ stageBlockGap info first code i := by
  unfold stageBlockGap at hleft hright ⊢
  simp only [Nat.cast_zero, zero_mul, add_zero] at hleft
  exact affine_nonneg_between _ _ hi hleft hright

private theorem stage_floor_loss (u q : ℤ) (hq : 0 < q) : u - (q - 1) ≤ q * (u / q) := by
  have hr := Int.emod_lt_of_pos u hq
  have hq' := Int.emod_add_mul_ediv u q
  omega

private theorem stage_sum_floor_loss (a b : Fin 26 → ℤ) (x q : ℤ) (hq : 0 < q) :
    q * (∑ c, a c) + (∑ c, b c) * x - 26 * (q - 1) ≤
      q * ∑ c, (a c + b c * x / q) := by
  have h (c : Fin 26) : q * a c + b c * x - (q - 1) ≤ q * (a c + b c * x / q) := by
    rw [mul_add]
    have hh := stage_floor_loss (b c * x) q hq
    omega
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 26))) (fun c _ => h c)
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_sub] using hs

private theorem stage_scaled_goal (info : StagePanelSummary) (first : ℕ) (code : ℤ × ℤ) (i : ℕ)
    (hg : 0 ≤ stageBlockGap info first code i) :
    (stageDenominator info : ℤ) * (code.1 + ((i + 1 : ℕ) : ℤ) * code.2 + certifiedStageSpare) +
      26 * ((stageDenominator info : ℤ) - 1) ≤
    (stageDenominator info : ℤ) * (2456 + info.intercept) + ((first + i : ℕ) : ℤ) * info.slope := by
  apply sub_nonneg.mp
  convert hg using 1
  simp only [stageBlockGap, Nat.cast_add, Nat.cast_one]
  ring

abbrev StageChannelEstimates (channel : Fin 26 → ℕ → ℤ) : Prop :=
  ∀ p < stagePanelCount, ∀ i < (stagePanelSummary p).width, ∀ c : Fin 26,
    stageChannelLower p i c ≤ channel c (highFirst + (stagePanelSummary p).start + i)

abbrev StageResidualDecomposition (channel : Fin 26 → ℕ → ℤ) : Prop :=
  ∀ k, highFirst ≤ k → k < highPast → 2456 + (∑ c : Fin 26, channel c k) ≤ residual k

theorem stage_spare_from_checks (channel : Fin 26 → ℕ → ℤ)
    (hsums : ∀ p < stagePanelCount, stageSummaryCheck p = true)
    (hblocks : ∀ t < highMacros, stageBlockCheck t = true)
    (hstages : StageChannelEstimates channel) (hresidual : StageResidualDecomposition channel)
    (t : ℕ) (ht : t < highMacros) (i : ℕ) (hi : i < macroWidth t) :
    (certifiedMacroLiUpper128 t).1 + ((i + 1 : ℕ) : ℤ) * (certifiedMacroLiUpper128 t).2 +
      certifiedStageSpare ≤ residual (macroIndex t + i) := by
  let p := stagePanelFor t
  let info := stagePanelSummary p
  let first := 1024 * t - info.start
  let code := certifiedMacroLiUpper128 t
  let q : ℤ := stageDenominator info
  let u := first + i
  let k := macroIndex t + i
  have hq : 0 < q := by
    change (0 : ℤ) < (stageDenominator info : ℤ)
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) (le_max_right _ _))
  have hb := hblocks t ht
  simp only [stageBlockCheck, decide_eq_true_eq] at hb
  change p < stagePanelCount ∧ info.start ≤ 1024 * t ∧
    1024 * t + macroWidth t ≤ info.start + info.width ∧
    0 ≤ stageBlockGap info first code 0 ∧ 0 ≤ stageBlockGap info first code (macroWidth t - 1) at hb
  obtain ⟨hp, hstart, hstop, hlo, hhi⟩ := hb
  have hu : u < info.width := by dsimp only [u, first]; omega
  have hk : highFirst + info.start + u = k := by
    dsimp only [k, u, first, macroIndex]
    omega
  have hklo : highFirst ≤ k := by rw [← hk]; omega
  have hkhi : k < highPast := by
    dsimp only [k, macroIndex, macroWidth, highFirst, highPast, highMacros] at hi ht ⊢
    omega
  obtain ⟨hint, hslope⟩ := stage_summary_of_check (hsums p hp)
  have hscaled := stage_scaled_goal info first code i
    (stage_block_gap_between info first code (show i ≤ macroWidth t - 1 by omega) hlo hhi)
  have hc (c : Fin 26) : stageChannelLower p u c ≤ channel c k := by
    rw [← hk]
    exact hstages p hp u hu c
  have hfloor := stage_sum_floor_loss (fun c => (stageChannelCode (stagePanelWord p) c).1)
    (fun c => (stageChannelCode (stagePanelWord p) c).2) (u : ℤ) q hq
  have hfloor' : q * info.intercept + info.slope * (u : ℤ) - 26 * (q - 1) ≤
      q * (∑ c : Fin 26, stageChannelLower p u c) := by
    simpa only [stageChannelLower, show info.intercept = _ from hint, show info.slope = _ from hslope]
      using hfloor
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 26))) (fun c _ => hc c)
  have hr := hresidual k hklo hkhi
  have hcombined : 2456 + (∑ c : Fin 26, stageChannelLower p u c) ≤ residual k :=
    (add_le_add_right hs 2456).trans hr
  have hmul := mul_le_mul_of_nonneg_left hcombined hq.le
  change q * (code.1 + ((i + 1 : ℕ) : ℤ) * code.2 + certifiedStageSpare) +
    26 * (q - 1) ≤ q * (2456 + info.intercept) + (u : ℤ) * info.slope at hscaled
  rw [show q * (2456 + info.intercept) = q * 2456 + q * info.intercept from mul_add _ _ _,
    mul_comm (u : ℤ) info.slope] at hscaled
  rw [mul_add] at hmul
  change code.1 + ((i + 1 : ℕ) : ℤ) * code.2 + certifiedStageSpare ≤ residual k
  exact Int.le_of_mul_le_mul_left (a := q) (by omega) hq

theorem high_from_stage_envelopes (channel : Fin 26 → ℕ → ℤ)
    (hsums : ∀ p < stagePanelCount, stageSummaryCheck p = true)
    (hblocks : ∀ t < highMacros, stageBlockCheck t = true)
    (hstages : StageChannelEstimates channel) (hresidual : StageResidualDecomposition channel)
    (n : ℕ) (hn : 100000692368 < n) (hn' : n ≤ 10 ^ 12) : HighMeshCount n := by
  apply high_range_of_certified_macros _ n hn hn'
  intro t ht i hi
  have h := stage_spare_from_checks channel hsums hblocks hstages hresidual t ht i hi
  have hsp : 0 ≤ certifiedStageSpare := by decide
  omega

#print axioms stage_spare_from_checks
#print axioms high_from_stage_envelopes

end MertensStageEnvelope
