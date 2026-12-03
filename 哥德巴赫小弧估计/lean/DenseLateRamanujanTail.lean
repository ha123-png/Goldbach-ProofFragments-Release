import SparseNearRootGridCount
import GuardedLateDirichletPrefix
import FrozenDyadicShallowSplit

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.Moebius Interval Topology

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)
open GoldbachBeaumontParameters BeaumontLowScales
open UnconditionalSmallDenominatorTail (eventual_dirichletPrefix_parameters)

/-- The shallow depth loses only a logarithmic factor from the full binary length. -/
theorem eventually_sqrt_le_lateModelCutoff : ∀ᶠ n : ℕ in atTop,
    Real.sqrt (n : ℝ) ≤ ((2 ^ (2 * (length n - shallowPacketDepth n)) : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_shallowPacketDepth_le,
    eventual_dirichletPrefix_parameters,
    eventually_mul_logScale_power_le_rpow 256 (by norm_num) 80 (1 / 2) (by norm_num)]
    with n hn hj hParam hPower
  obtain ⟨_, _, _, _, _, _, _, _, hL, _, _⟩ := hParam
  let k := length n
  let j := shallowPacketDepth n
  let s := k - j
  let N : ℕ := 2 ^ (2 * s)
  let g : ℝ := logScale n
  let L := 1 + Real.log (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL₀ : 0 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hd : (2 : ℝ) ^ j ≤ 8 * g ^ (40 : ℕ) := calc
    _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    _ ≤ 8 * L ^ (40 : ℕ) := (shallowPacketDepth_bounds n).2.2
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hL _) (by norm_num)
  have hDenom : 4 * ((2 : ℝ) ^ j) ^ 2 ≤ Real.sqrt (n : ℝ) := by
    calc
      _ ≤ 4 * (8 * g ^ (40 : ℕ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by norm_num)
      _ = 256 * g ^ (80 : ℕ) := by
        rw [mul_pow, ← pow_mul, show 40 * 2 = (80 : ℕ) by decide]
        ring
      _ ≤ _ := by simpa only [g, Real.sqrt_eq_rpow] using hPower
  have hN : (N : ℝ) = ((2 : ℝ) ^ s) ^ 2 := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
    rw [Nat.mul_comm 2 s, pow_mul]
  have hFour : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    calc
      _ = ((2 : ℝ) ^ (2 : ℕ)) ^ k := by norm_num
      _ = _ := by rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
  have hBlock : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ s := by
    rw [← pow_add, show j + s = k from Nat.add_sub_of_le hj]
  have hScale : (n : ℝ) ≤ (4 * ((2 : ℝ) ^ j) ^ 2) * (N : ℝ) := calc
    _ ≤ 4 * (4 : ℝ) ^ k := (packet_length_bounds hn).2
    _ = _ := by rw [hFour, hBlock, mul_pow, hN, mul_assoc]
  change Real.sqrt (n : ℝ) ≤ (N : ℝ)
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 hnR)
  rw [Real.mul_self_sqrt hnR.le]
  exact hScale.trans (mul_le_mul_of_nonneg_right hDenom (Nat.cast_nonneg _))

/-- The phase kernel keeps the original set of integer indices and its actual
real displacement. Its integral over a full circle is the cardinality. This
is the same Parseval calculation in `RamanujanModelTail.lean`
and `LateRationalModelEnergy.lean`. -/
private theorem denseLate_phase_energy_integral (S : Finset ℕ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2), ‖ramanujanPhaseSum S β‖ ^ 2) = S.card := by
  have hPer : Function.Periodic (fun β => ‖ramanujanPhaseSum S β‖ ^ 2) 1 := by
    intro β
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    unfold ramanujanPhaseSum
    apply sum_congr rfl
    intro k _
    have he : (((2 * Real.pi * ((k : ℝ) * (β + 1)) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((k : ℝ) * β) : ℝ) : ℂ) * Complex.I) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have h := hPer.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, zero_add] at h
  rw [h]
  simpa [ramanujanPhaseSum] using finite_polynomial_parseval S (fun _ => (1 : ℂ))

private noncomputable def denseLateRowWeight (q : ℕ) : ℝ :=
  (q : ℝ) * ‖(μ q : ℂ) / (q.totient : ℂ)‖ ^ 2

private theorem denseLateRowWeight_nonneg (q : ℕ) : 0 ≤ denseLateRowWeight q := by
  unfold denseLateRowWeight
  positivity

private theorem sum_denseLateRowWeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∑ q ∈ Icc 1 n, denseLateRowWeight q) ≤ C * (n : ℝ) ^ (3 / 100 : ℝ) := by
  obtain ⟨D, hD, hDiv⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 100) (by norm_num)
  let W (q : ℕ) := (q : ℝ) ^ (-(101 / 100) : ℝ)
  let C := D ^ 2 * (1 + ∑' q : ℕ, W q)
  have hW₀ (q : ℕ) : 0 ≤ W q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hW : Summable W := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨C, mul_pos (sq_pos_of_pos hD) (by linarith only [tsum_nonneg hW₀]), ?_⟩
  intro n
  have hEach (q : ℕ) (hq : q ∈ Icc 1 n) :
      denseLateRowWeight q ≤ D ^ 2 * (n : ℝ) ^ (3 / 100 : ℝ) * W q := by
    obtain ⟨hq₁, hqn⟩ := mem_Icc.mp hq
    have hq₀ : 0 < q := by omega
    have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₀
    have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₀)
    have hMu : (|μ q| : ℝ) ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
    have hFactor : ‖(μ q : ℂ) / (q.totient : ℂ)‖ ≤ D * (q : ℝ) ^ (-(99 / 100) : ℝ) := by
      rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
      calc
        _ ≤ 1 / (q.totient : ℝ) := div_le_div_of_nonneg_right hMu hφ.le
        _ ≤ (q.divisors.card : ℝ) / q := by
          apply (div_le_div_iff₀ hφ hqR).mpr
          rw [one_mul, mul_comm]
          exact_mod_cast le_totient_mul_divisorCard hq₀
        _ ≤ D * (q : ℝ) ^ (1 / 100 : ℝ) / q :=
          div_le_div_of_nonneg_right (hDiv q hq₀.ne') hqR.le
        _ = _ := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hqR.ne']
          norm_num
    have hPow : (q : ℝ) * ((q : ℝ) ^ (-(99 / 100) : ℝ)) ^ 2 =
        (q : ℝ) ^ (3 / 100 : ℝ) * W q := by
      dsimp [W]
      conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_mul_natCast hqR.le, ← Real.rpow_add hqR, ← Real.rpow_add hqR]
      norm_num
    calc
      _ ≤ (q : ℝ) * (D * (q : ℝ) ^ (-(99 / 100) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hFactor 2) hqR.le
      _ = D ^ 2 * ((q : ℝ) * ((q : ℝ) ^ (-(99 / 100) : ℝ)) ^ 2) := by rw [mul_pow]; ring
      _ = D ^ 2 * (q : ℝ) ^ (3 / 100 : ℝ) * W q := by rw [hPow, mul_assoc]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqR.le (Nat.cast_le.mpr hqn) (by norm_num))
            (sq_nonneg _)) (hW₀ q)
  calc
    _ ≤ ∑ q ∈ Icc 1 n, D ^ 2 * (n : ℝ) ^ (3 / 100 : ℝ) * W q := sum_le_sum hEach
    _ = D ^ 2 * (n : ℝ) ^ (3 / 100 : ℝ) * ∑ q ∈ Icc 1 n, W q := by rw [mul_sum]
    _ ≤ D ^ 2 * (n : ℝ) ^ (3 / 100 : ℝ) * (1 + ∑' q : ℕ, W q) :=
      mul_le_mul_of_nonneg_left ((hW.sum_le_tsum _ (fun q _ => hW₀ q)).trans (by linarith))
        (by positivity)
    _ = _ := by dsimp [C]; ring

private theorem denseLate_row_le {q : ℕ} {K : ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (S A : Finset ℕ)
    (hCount : ∀ β : ℝ,
      (((A.filter fun a => ((a : ℝ) / q + β) ∈ E).card : ℕ) : ℝ) ≤ K * (q : ℝ)) :
    shiftedRamanujanModelArcEnergy S A q (E.indicator (fun _ => (1 : ℝ))) (1 / 2) ≤
      K * denseLateRowWeight q * (S.card : ℝ) := by
  classical
  let w : ℝ → ℝ := E.indicator (fun _ => 1)
  let F (β : ℝ) := (∑ a ∈ A, w ((a : ℝ) / q + β)) * ‖shiftedRamanujanModel S q β‖ ^ 2
  let H (β : ℝ) := K * denseLateRowWeight q * ‖ramanujanPhaseSum S β‖ ^ 2
  have hw : Measurable w := measurable_const.indicator hE
  have hSum (β : ℝ) : (∑ a ∈ A, w ((a : ℝ) / q + β)) =
      ((A.filter fun a => ((a : ℝ) / q + β) ∈ E).card : ℝ) := by
    simp_rw [w, Set.indicator_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hFH (β : ℝ) : F β ≤ H β := by
    calc
      _ ≤ (K * (q : ℝ)) * ‖shiftedRamanujanModel S q β‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((hSum β).trans_le (hCount β)) (sq_nonneg _)
      _ = _ := by
        dsimp only [H, denseLateRowWeight, shiftedRamanujanModel]
        rw [norm_mul, mul_pow]
        ring
  have hF₀ (β : ℝ) : 0 ≤ F β := by
    unfold F
    rw [hSum]
    positivity
  have hF : Measurable F := by
    dsimp only [F, shiftedRamanujanModel, ramanujanPhaseSum]
    fun_prop
  have hH : Continuous H := by
    dsimp only [H, ramanujanPhaseSum]
    fun_prop
  have hInt : IntervalIntegrable F volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (hH.intervalIntegrable _ _).mono_fun' hF.aestronglyMeasurable <|
      Eventually.of_forall fun β => by
        change ‖F β‖ ≤ H β
        rw [Real.norm_of_nonneg (hF₀ β)]
        exact hFH β
  change (∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) ≤ _
  calc
    _ ≤ ∫ β in (-(1 / 2 : ℝ))..(1 / 2), H β :=
      intervalIntegral.integral_mono (by norm_num) hInt (hH.intervalIntegrable _ _) hFH
    _ = _ := by dsimp only [H]; rw [intervalIntegral.integral_const_mul, denseLate_phase_energy_integral]

private theorem eventually_denseLate_log_weight_le :
    ∀ᶠ n : ℕ in atTop, (1 + Real.log (n : ℝ)) ^ (12 : ℕ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hComp := (isLittleO_log_rpow_rpow_atTop ((12 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 20)).bound (show (0 : ℝ) < 1 / 4096 by norm_num)
  filter_upwards [hLog.eventually_ge_atTop 1, hNat.eventually hComp] with n hLarge hSmall
  change 1 ≤ Real.log (n : ℝ) at hLarge
  change ‖Real.log (n : ℝ) ^ ((12 : ℕ) : ℝ)‖ ≤
    (1 / 4096 : ℝ) * ‖(n : ℝ) ^ (1 / 20 : ℝ)‖ at hSmall
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hSmall
  calc
    _ ≤ (2 * Real.log (n : ℝ)) ^ (12 : ℕ) :=
      pow_le_pow_left₀ (by linarith only [hLarge]) (by linarith only [hLarge]) 12
    _ = 4096 * Real.log (n : ℝ) ^ (12 : ℕ) := by rw [mul_pow]; norm_num
    _ ≤ _ := by linarith only [hSmall]

/-- Large denominators past the cutoff that encodes the late packet length
are paid over a full displacement circle, with the actual late mask and
the original retained-index kernel. -/
theorem eventually_dense_late_ramanujan_model_tail_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let N := 2 ^ (2 * (length n - j))
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ latePacketSet (length n) j →
      ∀ S : Finset ℕ, S ⊆ range (n + 1) →
      ∀ A : ℕ → Finset ℕ, (∀ q, A q ⊆ range q) →
      (∑ q ∈ Ioc N n,
        shiftedRamanujanModelArcEnergy S (A q) q (E.indicator (fun _ => (1 : ℝ))) (1 / 2)) ≤
        ε * (n : ℝ) := by
  obtain ⟨C, hC, hWeights⟩ := sum_denseLateRowWeight_le
  let D := sparseNearRootGridConstant * C
  have hD : 0 < D := by dsimp only [D, sparseNearRootGridConstant]; positivity
  have hDecay := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 21 / 500)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_shallowPacketDepth_le,
    eventually_sqrt_le_lateModelCutoff, eventually_sparseNearRoot_shifted_grid_count,
    eventually_denseLate_log_weight_le,
    hDecay.eventually_lt_const (show 0 < ε / (2 * D) by positivity)]
    with n hn hj hN hCount hLog hSmall
  dsimp only
  intro E hE hLate S hS A hA
  let j := shallowPacketDepth n
  let N : ℕ := 2 ^ (2 * (length n - j))
  let L := 1 + Real.log (n : ℝ)
  let K := sparseNearRootGridConstant * (n : ℝ) ^ (-(61 / 500) : ℝ) * L ^ (12 : ℕ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hK : 0 ≤ K := by
    dsimp only [K, L, sparseNearRootGridConstant]
    positivity
  have hDepth : (j : ℝ) ≤ 56 * Real.log L + 2 := by
    have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
    have hc := (Nat.ceil_lt_add_one (show 0 ≤ 56 * Real.log L by positivity)).le
    change ((⌈56 * Real.log L⌉₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith only [hc]
  have hRow (q : ℕ) (hq : q ∈ Ioc N n) :
      shiftedRamanujanModelArcEnergy S (A q) q (E.indicator (fun _ => (1 : ℝ))) (1 / 2) ≤
        K * denseLateRowWeight q * (S.card : ℝ) := by
    have hNq : (N : ℝ) ≤ q := Nat.cast_le.mpr (mem_Ioc.mp hq).1.le
    have hqDense : (n : ℝ) ^ (49 / 100 : ℝ) ≤ (q : ℝ) := by
      refine (Real.rpow_le_rpow_of_exponent_le hn₁ (show (49 / 100 : ℝ) ≤ 1 / 2 by norm_num)).trans ?_
      rw [← Real.sqrt_eq_rpow]
      exact hN.trans hNq
    apply denseLate_row_le hE S (A q)
    intro β
    let Aβ := (A q).filter (fun a => ((a : ℝ) / q + β) ∈ E)
    have hAβ : Aβ ⊆ range q := (filter_subset _ _).trans (hA q)
    have hPacket (a : ℕ) (ha : a ∈ Aβ) : ((length n - j : ℕ) : ℝ) / 2 <
        packet (length n - j) ((2 : ℝ) ^ j * ((a : ℝ) / q + β)) := by
      have hMem : (a : ℝ) / q + β ∈ latePacketSet (length n) j := hLate (mem_filter.mp ha).2
      change ((length n - j : ℕ) : ℝ) / 2 <
        packet (length n - j) ((2 : ℝ) ^ j * ((a : ℝ) / q + β)) at hMem
      exact hMem
    change (Aβ.card : ℝ) ≤ K * (q : ℝ)
    exact (hCount q j hqDense hj hDepth β Aβ hAβ hPacket).trans_eq (by dsimp only [K, L]; ring)
  have hWSum : (∑ q ∈ Ioc N n, denseLateRowWeight q) ≤ C * (n : ℝ) ^ (3 / 100 : ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg (show Ioc N n ⊆ Icc 1 n by
      intro q hq
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hq
      exact mem_Icc.mpr ⟨by omega, hhi⟩) (fun q _ _ => denseLateRowWeight_nonneg q)).trans
    exact hWeights n
  have hCard : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
    have h := card_le_card hS
    rw [card_range] at h
    exact_mod_cast h
  have hnTwo : (n : ℝ) + 1 ≤ 2 * n := by linarith only [hn₁]
  have hPow : (n : ℝ) ^ (-(61 / 500) : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ) *
      (n : ℝ) ^ (1 / 20 : ℝ) = (n : ℝ) ^ (-(21 / 500) : ℝ) := by
    rw [← Real.rpow_add hnR, ← Real.rpow_add hnR]
    norm_num
  have hSmall' : (n : ℝ) ^ (-(21 / 500) : ℝ) ≤ ε / (2 * D) := hSmall.le
  calc
    _ ≤ ∑ q ∈ Ioc N n, K * denseLateRowWeight q * (S.card : ℝ) := sum_le_sum hRow
    _ = K * (∑ q ∈ Ioc N n, denseLateRowWeight q) * (S.card : ℝ) := by rw [mul_sum, sum_mul]
    _ ≤ K * (C * (n : ℝ) ^ (3 / 100 : ℝ)) * ((n : ℝ) + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hWSum hK) hCard (Nat.cast_nonneg _) (by positivity)
    _ = D * ((n : ℝ) ^ (-(61 / 500) : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ) * L ^ (12 : ℕ)) *
        ((n : ℝ) + 1) := by dsimp only [K, D]; ring
    _ ≤ D * ((n : ℝ) ^ (-(61 / 500) : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ)) *
        ((n : ℝ) + 1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLog (by positivity)) hD.le)
        (by positivity)
    _ = D * (n : ℝ) ^ (-(21 / 500) : ℝ) * ((n : ℝ) + 1) := by rw [hPow]
    _ ≤ D * (ε / (2 * D)) * (2 * (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSmall' hD.le) hnTwo (by positivity) (by positivity)
    _ = _ := by field_simp [hD.ne'] <;> ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_dense_late_ramanujan_model_tail_le
