import CofactorFejerGrid
import NearRootRationalModel

open Filter Finset

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- Reduced numerators whose common real translate lies above half packet height. -/
noncomputable def primitivePacketNumerators (m q : ℕ) (β : ℝ) : Finset ℕ :=
  (range q).filter (fun a : ℕ => a.Coprime q ∧ (m : ℝ) / 2 < packet m ((a : ℝ) / q + β))

theorem mem_primitivePacketNumerators {m q a : ℕ} {β : ℝ} :
    a ∈ primitivePacketNumerators m q β ↔
      a < q ∧ a.Coprime q ∧ (m : ℝ) / 2 < packet m ((a : ℝ) / q + β) := by
  simp only [primitivePacketNumerators, mem_filter, mem_range]

/-- A short prefix controls the number of primitive numerators at every common translate. -/
theorem primitivePacketNumerators_card_div_le_exp {m q j : ℕ}
    (hq : 0 < q) (hj : j ≤ m) (hScale : 16 * (2 : ℝ) ^ j ≤ (q : ℝ)) (β : ℝ) :
    ((primitivePacketNumerators m q β).card : ℝ) / (q : ℝ) ≤
      Real.exp ((j : ℝ) / 5000 - ((j : ℝ) - (m : ℝ) / 2 - 3) / 50) := by
  let w (t : ℝ) : ℝ := if (m : ℝ) / 2 < packet m t then 1 else 0
  have hSmall (t : ℝ) (ht : packet j t ≤ (j : ℝ) - (m : ℝ) / 2 - 2) : w t ≤ 0 := by
    have hSplit := packet_prefix_tail j (m - j) t
    rw [Nat.add_sub_of_le hj] at hSplit
    have hTail := packet_le_length (m - j) ((2 : ℝ) ^ j * t)
    rw [Nat.cast_sub hj] at hTail
    have hHalf : packet m t ≤ (m : ℝ) / 2 := by linarith only [hSplit, hTail, ht]
    simp [w, not_lt_of_ge hHalf]
  have hBound (t : ℝ) : w t ≤ 1 := by unfold w; split <;> norm_num
  have hAvg := cofactor_grid_average_le_exp hq hScale (β * (q : ℝ)) 0 hSmall hBound le_rfl
  have hArg (a : ℕ) : (β * (q : ℝ) + (a : ℝ)) / (q : ℝ) = (a : ℝ) / q + β := by
    rw [add_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hq.ne'), add_comm]
  simp_rw [hArg, zero_add] at hAvg
  apply le_trans _ hAvg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
  calc
    _ = ∑ _a ∈ primitivePacketNumerators m q β, (1 : ℝ) := by simp
    _ ≤ _ := by
      rw [primitivePacketNumerators, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro a _
      by_cases hPeak : (m : ℝ) / 2 < packet m ((a : ℝ) / q + β)
      · simp [w, hPeak]
        split <;> norm_num
      · simp [w, hPeak]

/-- Uniform power saving as a fraction of the primitive numerators, including even
and nonsquarefree denominators. -/
theorem eventually_primitivePacketNumerators_density_le :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (n : ℝ) ^ (13 / 50 : ℝ) ≤ (q : ℝ) →
      (q : ℝ) ≤ (n : ℝ) → ∀ β : ℝ,
      ((primitivePacketNumerators (length n) q β).card : ℝ) / (q.totient : ℝ) ≤
        (n : ℝ) ^ (-(1 / 100000) : ℝ) := by
  obtain ⟨C, hC, hDiv⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε := 1 / 100000) (by norm_num)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hScaleT := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp hNat
  have hScaleGrow := hScaleT.eventually_ge_atTop 16
  have hAbsorbT := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).comp hNat
  have hAbsorb := hAbsorbT.eventually_ge_atTop (C * Real.exp 1)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hScaleGrow, hAbsorb] with n hn hGrow hConst
  intro q hqLo hqHi β
  let m := length n
  let j := 51 * m / 100
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR : 0 < (q : ℝ) := (Real.rpow_pos_of_pos hn₀ _).trans_le hqLo
  have hq : 0 < q := Nat.cast_pos.mp hqR
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hj : j ≤ m := by dsimp [j]; omega
  have hjLo : (51 : ℝ) * (m : ℝ) ≤ 100 * (j : ℝ) + 99 := by
    exact_mod_cast (show 51 * m ≤ 100 * j + 99 by dsimp [j]; omega)
  have hjHi : (100 : ℝ) * (j : ℝ) ≤ 51 * (m : ℝ) := by
    exact_mod_cast (show 100 * j ≤ 51 * m by dsimp [j]; omega)
  obtain ⟨hmLo, hmHi⟩ := packet_length_log_bounds hn
  change 2 * (m : ℝ) * Real.log 2 ≤ Real.log n at hmLo
  change Real.log n ≤ (2 * (m : ℝ) + 2) * Real.log 2 at hmHi
  have hLogPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogLe : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hPow : (2 : ℝ) ^ j ≤ (n : ℝ) ^ (51 / 200 : ℝ) := by
    have hLogExp : (j : ℝ) * Real.log 2 ≤ Real.log n * (51 / 200 : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hjHi hLogPos.le
      nlinarith only [hmLo, hh]
    rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_nat_mul,
      Real.rpow_def_of_pos hn₀]
    exact Real.exp_le_exp.mpr hLogExp
  have hScale : 16 * (2 : ℝ) ^ j ≤ (q : ℝ) := calc
    _ ≤ (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (51 / 200 : ℝ) :=
      mul_le_mul hGrow hPow (by positivity) (by positivity)
    _ = (n : ℝ) ^ (13 / 50 : ℝ) := by rw [← Real.rpow_add hn₀]; norm_num
    _ ≤ _ := hqLo
  have hLogN : Real.log n ≤ 2 * (m : ℝ) + 2 := hmHi.trans
    (mul_le_of_le_one_right (by positivity) hLogLe)
  have hExp : (j : ℝ) / 5000 - ((j : ℝ) - (m : ℝ) / 2 - 3) / 50 ≤
      1 + Real.log n * (-(3 / 100000) : ℝ) := by
    linarith only [hjLo, hLogN, Nat.cast_nonneg (α := ℝ) m]
  have hFull : ((primitivePacketNumerators m q β).card : ℝ) / (q : ℝ) ≤
      Real.exp 1 * (n : ℝ) ^ (-(3 / 100000) : ℝ) := calc
    _ ≤ _ := primitivePacketNumerators_card_div_le_exp hq hj hScale β
    _ ≤ Real.exp (1 + Real.log n * (-(3 / 100000) : ℝ)) := Real.exp_le_exp.mpr hExp
    _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hn₀]
  have hTotient : (q : ℝ) / (q.totient : ℝ) ≤ C * (n : ℝ) ^ (1 / 100000 : ℝ) := by
    have hQ : (q : ℝ) ≤ (q.totient : ℝ) * (q.divisors.card : ℝ) := by
      exact_mod_cast le_totient_mul_divisorCard hq
    have hTau : (q.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 100000 : ℝ) :=
      (hDiv q hq.ne').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hqR.le hqHi (by norm_num)) hC.le)
    exact ((div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hQ)).trans hTau
  change ((primitivePacketNumerators m q β).card : ℝ) / (q.totient : ℝ) ≤ _
  calc
    _ = (((primitivePacketNumerators m q β).card : ℝ) / (q : ℝ)) *
        ((q : ℝ) / (q.totient : ℝ)) := by field_simp [hqR.ne', hφ.ne']
    _ ≤ (Real.exp 1 * (n : ℝ) ^ (-(3 / 100000) : ℝ)) *
        (C * (n : ℝ) ^ (1 / 100000 : ℝ)) := mul_le_mul hFull hTotient (by positivity) (by positivity)
    _ = (C * Real.exp 1) * ((n : ℝ) ^ (-(3 / 100000) : ℝ) *
        (n : ℝ) ^ (1 / 100000 : ℝ)) := by ring
    _ = (C * Real.exp 1) * (n : ℝ) ^ (-(2 / 100000) : ℝ) := by
      rw [← Real.rpow_add hn₀]
      norm_num
    _ ≤ (n : ℝ) ^ (1 / 100000 : ℝ) * (n : ℝ) ^ (-(2 / 100000) : ℝ) :=
      mul_le_mul_of_nonneg_right hConst (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

/-- The primitive numerator saving in the complete near-root denominator band. -/
theorem eventually_nearRoot_primitivePacketNumerators_density_le :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      Real.sqrt (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 8 ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.sqrt (n : ℝ) → ∀ β : ℝ,
      ((primitivePacketNumerators (length n) q β).card : ℝ) / (q.totient : ℝ) ≤
        (n : ℝ) ^ (-(1 / 100000) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_primitivePacketNumerators_density_le,
    eventually_logScale_le_rpow (ε := 3 / 100) (a := 1) (by norm_num) (by norm_num)]
    with n hn hDensity hLog
  intro q hqLo hqHi β
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_nonneg hn₁]
  have hLN : L ≤ (n : ℝ) ^ (3 / 100 : ℝ) := by simpa only [L, one_mul] using hLog
  have hScaled : (n : ℝ) ^ (13 / 50 : ℝ) * L ^ (8 : ℕ) ≤ Real.sqrt (n : ℝ) := calc
    _ ≤ (n : ℝ) ^ (13 / 50 : ℝ) * ((n : ℝ) ^ (3 / 100 : ℝ)) ^ (8 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLN 8) (by positivity)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]; norm_num
  have hLower : (n : ℝ) ^ (13 / 50 : ℝ) ≤ (q : ℝ) :=
    ((le_div_iff₀ (pow_pos hL 8)).mpr hScaled).trans hqLo
  have hUpper : (q : ℝ) ≤ (n : ℝ) := hqHi.trans (Real.sqrt_le_self_iff.mpr (Or.inr hn₁))
  exact hDensity q hLower hUpper β

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_primitivePacketNumerators_density_le
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_primitivePacketNumerators_density_le
