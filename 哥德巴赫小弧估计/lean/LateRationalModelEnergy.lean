import LateRationalGrid

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.Moebius Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

-- These two model estimates follow RamanujanModelTail.
-- Only the numerator count changes. The kernel and its integration variable
-- retain the original frequencies and displacement.
private theorem ramanujanPhaseEnergy_integral (S : Finset ℕ) :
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

private theorem late_model_factor_le {q : ℕ} (hq : 0 < q) {D : ℝ}
    (hDiv : (q.divisors.card : ℝ) ≤ D * (q : ℝ) ^ (1 / 48000 : ℝ)) :
    ‖(μ q : ℂ) / (q.totient : ℂ)‖ ≤ D * (q : ℝ) ^ (1 / 48000 : ℝ) / q := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hTotient : q ≤ q.totient * q.divisors.card := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient := by
        apply sum_le_sum
        intro d hd
        exact Nat.le_of_dvd (Nat.totient_pos.mpr
          (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)))
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have hMu : (|μ q| : ℝ) ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  calc
    _ ≤ 1 / (q.totient : ℝ) := div_le_div_of_nonneg_right hMu hφ.le
    _ ≤ (q.divisors.card : ℝ) / q := by
      apply (div_le_div_iff₀ hφ hqR).mpr
      rw [one_mul, mul_comm]
      exact_mod_cast hTotient
    _ ≤ _ := div_le_div_of_nonneg_right hDiv hqR.le

/-- A late packet pays the same per-denominator model budget on its dilated
numerator grid. The finite index set `S` keeps the original spectral size.
Only the packet length and denominator range use the auxiliary parameter `N`. -/
theorem shifted_late_ramanujan_model_arc_energy_le {N s q : ℕ}
    (hq : 2 ^ 49 ≤ q) (hqN : q ≤ N) (hLength : length N = s) (j : ℕ)
    {D : ℝ} (hDiv : (q.divisors.card : ℝ) ≤ D * (q : ℝ) ^ (1 / 48000 : ℝ))
    (S A : Finset ℕ) (hA : A ⊆ range q)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hMeas : Measurable f)
    (hf₀ : ∀ t, 0 ≤ f t) (hf₁ : ∀ t, f t ≤ 1)
    (hLow : ∀ t, packet s t ≤ (s : ℝ) / 2 - 2 → f t ≤ 0)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 2) :
    shiftedRamanujanModelArcEnergy S A q (fun t => f ((2 : ℝ) ^ j * t)) ρ ≤
      (48 * Real.exp 1 * D ^ 2 * (q : ℝ) ^ (-1 - 1 / 24000 : ℝ)) * S.card := by
  let K := 48 * Real.exp 1 * D ^ 2 * (q : ℝ) ^ (-1 - 1 / 24000 : ℝ)
  let F (β : ℝ) := (∑ a ∈ A, f ((2 : ℝ) ^ j * ((a : ℝ) / q + β))) *
    ‖shiftedRamanujanModel S q β‖ ^ 2
  let G (β : ℝ) := K * ‖ramanujanPhaseSum S β‖ ^ 2
  have hq₀ : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₀
  have hFG (β : ℝ) : F β ≤ G β := by
    by_cases hSq : Squarefree q
    · have hCount := (sum_le_sum_of_subset_of_nonneg hA
          (fun a _ _ => hf₀ ((2 : ℝ) ^ j * ((a : ℝ) / q + β)))).trans
          (squarefree_shifted_late_packet_grid_count_le hq hqN hSq hLength j hf hf₁ hLow β)
      have hM : ‖shiftedRamanujanModel S q β‖ ^ 2 ≤
          (D * (q : ℝ) ^ (1 / 48000 : ℝ) / q) ^ 2 * ‖ramanujanPhaseSum S β‖ ^ 2 := by
        rw [shiftedRamanujanModel, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (late_model_factor_le hq₀ hDiv) 2) (sq_nonneg _)
      have hPow : (q : ℝ) ^ (1 - 1 / 12000 : ℝ) *
          ((q : ℝ) ^ (1 / 48000 : ℝ) / q) ^ 2 =
          (q : ℝ) ^ (-1 - 1 / 24000 : ℝ) := by
        rw [← Real.rpow_sub_one hqR.ne', ← Real.rpow_mul_natCast hqR.le, ← Real.rpow_add hqR]
        norm_num
      calc
        _ ≤ (48 * Real.exp 1 * (q : ℝ) ^ (1 - 1 / 12000 : ℝ)) *
            ((D * (q : ℝ) ^ (1 / 48000 : ℝ) / q) ^ 2 * ‖ramanujanPhaseSum S β‖ ^ 2) :=
          mul_le_mul hCount hM (sq_nonneg _) (by positivity)
        _ = (48 * Real.exp 1 * D ^ 2) * ((q : ℝ) ^ (1 - 1 / 12000 : ℝ) *
            ((q : ℝ) ^ (1 / 48000 : ℝ) / q) ^ 2) * ‖ramanujanPhaseSum S β‖ ^ 2 := by ring
        _ = G β := by simp only [hPow, G, K]
    · dsimp only [F, G, K, shiftedRamanujanModel]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hSq]
      simp only [Int.cast_zero, zero_div, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      positivity
  have hF₀ (β : ℝ) : 0 ≤ F β := mul_nonneg (sum_nonneg fun _ _ => hf₀ _) (sq_nonneg _)
  have hF : Measurable F := by dsimp [F, shiftedRamanujanModel, ramanujanPhaseSum]; fun_prop
  have hG : Continuous G := by dsimp [G, ramanujanPhaseSum]; fun_prop
  have hG₀ (β : ℝ) : 0 ≤ G β := by dsimp only [G, K]; positivity
  have hFI : IntervalIntegrable F volume (-ρ) ρ :=
    (hG.intervalIntegrable _ _).mono_fun' hF.aestronglyMeasurable
      (Eventually.of_forall fun β => by
        change ‖F β‖ ≤ G β
        rw [Real.norm_of_nonneg (hF₀ β)]
        exact hFG β)
  change (∫ β in -ρ..ρ, F β) ≤ K * (S.card : ℝ)
  calc
    _ ≤ ∫ β in -ρ..ρ, G β :=
      intervalIntegral.integral_mono (by linarith only [hρ₀]) hFI (hG.intervalIntegrable _ _) hFG
    _ ≤ ∫ β in (-(1 / 2 : ℝ))..(1 / 2), G β :=
      intervalIntegral.integral_mono_interval (by linarith only [hρ₁])
        (by linarith only [hρ₀]) hρ₁ (Eventually.of_forall hG₀) (hG.intervalIntegrable _ _)
    _ = _ := by dsimp only [G]; rw [intervalIntegral.integral_const_mul, ramanujanPhaseEnergy_integral]

-- The finite tail calculation uses the same shifted integer intervals as
-- the original RamanujanModelTail summation.
private theorem sum_model_power_tail (R Q : ℕ) (hR : 0 < R) :
    (∑ q ∈ Ioc R Q, (q : ℝ) ^ (-1 - 1 / 24000 : ℝ)) ≤
      24000 * (R : ℝ) ^ (-(1 / 24000) : ℝ) := by
  let p : ℝ := -1 - 1 / 24000
  have hp : p < -1 := by dsimp [p]; norm_num
  have hR₀ : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  change (∑ q ∈ Ioc R Q, (q : ℝ) ^ p) ≤ _
  have hReindex : (∑ q ∈ Ico R Q, ((q + 1 : ℕ) : ℝ) ^ p) =
      ∑ q ∈ Ioc R Q, (q : ℝ) ^ p := by
    apply sum_nbij (fun q => q + 1)
    · intro q hq
      simp only [mem_Ico] at hq
      simp only [mem_Ioc]
      omega
    · intro a _ b _ h
      change a + 1 = b + 1 at h
      omega
    · intro q hq
      change q ∈ Ioc R Q at hq
      simp only [mem_Ioc] at hq
      refine ⟨q - 1, ?_, ?_⟩
      · change q - 1 ∈ Ico R Q
        simp only [mem_Ico]
        omega
      · change q - 1 + 1 = q
        omega
    · intro q _
      rfl
  rw [← hReindex]
  have hAnti : AntitoneOn (fun x : ℝ => x ^ p) (Set.Icc (R : ℝ) (Q : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hR₀.trans_le hx.1) hxy (by linarith only [hp])
  calc
    _ ≤ ∫ x in Set.Ioi (R : ℝ), x ^ p :=
      hAnti.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt hp hR₀)
        (fun x hx => Real.rpow_nonneg (hR₀.le.trans (le_of_lt hx)) _)
    _ = _ := by rw [integral_Ioi_rpow_of_lt hp hR₀]; dsimp [p]; ring_nf

/-- The tail retains the original cutoff `n` for the size of the model's
frequency set. The independent cutoff `N` only supplies the late packet length. -/
theorem shifted_late_ramanujan_model_tail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n N R Q s : ℕ}, 2 ^ 49 ≤ R → Q ≤ N →
      length N = s → ∀ j : ℕ,
      ∀ S : Finset ℕ, S ⊆ range (n + 1) →
      ∀ A : ℕ → Finset ℕ, (∀ q, A q ⊆ range q) →
      ∀ {f : ℝ → ℝ}, Function.Periodic f 1 → Measurable f →
        (∀ t, 0 ≤ f t) → (∀ t, f t ≤ 1) →
        (∀ t, packet s t ≤ (s : ℝ) / 2 - 2 → f t ≤ 0) →
      ∀ ρ : ℕ → ℝ, (∀ q, 0 ≤ ρ q) → (∀ q, ρ q ≤ 1 / 2) →
      (∑ q ∈ Ioc R Q,
        shiftedRamanujanModelArcEnergy S (A q) q (fun t => f ((2 : ℝ) ^ j * t)) (ρ q)) ≤
        C * ((n : ℝ) + 1) * (R : ℝ) ^ (-(1 / 24000) : ℝ) := by
  obtain ⟨D, hD, hDiv⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 48000) (by norm_num)
  let B := 48 * Real.exp 1 * D ^ 2
  refine ⟨B * 24000, by dsimp only [B]; positivity, ?_⟩
  intro n N R Q s hR hQ hLength j S hS A hA f hf hMeas hf₀ hf₁ hLow ρ hρ₀ hρ₁
  have hCard : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
    have h := card_le_card hS
    rw [card_range] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ q ∈ Ioc R Q, (B * (q : ℝ) ^ (-1 - 1 / 24000 : ℝ)) * ((n : ℝ) + 1) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hRq, hqQ⟩ := mem_Ioc.mp hq
      have hq₀ : 0 < q := by omega
      exact (shifted_late_ramanujan_model_arc_energy_le (hR.trans hRq.le) (hqQ.trans hQ)
        hLength j (hDiv q hq₀.ne') S (A q) (hA q) hf hMeas hf₀ hf₁ hLow (hρ₀ q) (hρ₁ q)).trans
        (mul_le_mul_of_nonneg_left hCard (by positivity))
    _ = (B * ((n : ℝ) + 1)) * ∑ q ∈ Ioc R Q, (q : ℝ) ^ (-1 - 1 / 24000 : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ (B * ((n : ℝ) + 1)) * (24000 * (R : ℝ) ^ (-(1 / 24000) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_model_power_tail R Q (by omega)) (by dsimp only [B]; positivity)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shifted_late_ramanujan_model_arc_energy_le
#print axioms Goldbach.PrivateResearch.shifted_late_ramanujan_model_tail_le
