import ConductorWeightTotalVariation
import GuardedCofactorDifferences

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

theorem retainedPrimeDifferenceMass_nonneg (n h : ℕ) :
    0 ≤ retainedPrimeDifferenceMass n h := by
  classical
  unfold retainedPrimeDifferenceMass
  apply sum_nonneg
  intro p _
  split
  · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · exact le_rfl

theorem retainedPrimeDifferenceMass_le (n h : ℕ) :
    retainedPrimeDifferenceMass n h ≤ Real.log 4 * n * Real.log n := by
  classical
  have hPrime : cubeRetainedPrimes n ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hr, hp', _⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hr), hp'⟩
  calc
    _ ≤ ∑ p ∈ cubeRetainedPrimes n, Real.log (p : ℝ) * Real.log n := by
      unfold retainedPrimeDifferenceMass
      apply sum_le_sum
      intro p _
      split
      · rename_i hp
        have hpn := Nat.mem_primesLE.mp (hPrime hp)
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr hpn.2.pos) (Nat.cast_le.mpr hpn.1))
          (Real.log_natCast_nonneg p)
      · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ = (∑ p ∈ cubeRetainedPrimes n, Real.log (p : ℝ)) * Real.log n := (sum_mul ..).symm
    _ ≤ Chebyshev.theta n * Real.log n := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hPrime (fun p _ _ => Real.log_natCast_nonneg p))
        (Real.log_natCast_nonneg n)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
      (Real.log_natCast_nonneg n)

private theorem abs_guardedDifferenceRow_le {n q : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) (h : ℤ) :
    |guardedDifferenceRow n q S h| ≤ (2 + (q.divisors.card : ℝ)^2) * S.card := by
  let _ : NeZero q := ⟨hq.ne'⟩
  unfold guardedDifferenceRow
  rw [dite_eq_right hq.ne']
  split
  · exact abs_signedPrimitiveLag_staticLongHighConductorWeight_le S hS h
  · rw [abs_zero]
    positivity

noncomputable def guardedSelectedWidth (n : ℕ) (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q * (A q).card

theorem guardedSelectedWidth_nonneg (n : ℕ) (A : ℕ → Finset ℕ) :
    0 ≤ guardedSelectedWidth n A := by
  unfold guardedSelectedWidth
  exact sum_nonneg (fun _ _ => by unfold staticDirichletWidth; positivity)

theorem abs_guardedDifferenceKernel_le (n : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q) (h : ℕ) :
    |guardedDifferenceKernel n A h| ≤
      2 * (2 + (conductorLogScale n : ℝ)^24) * guardedSelectedWidth n A := by
  let T := conductorLogScale n
  unfold guardedDifferenceKernel
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold guardedSelectedWidth
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro q hq
  have hq0 : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hτ : (q.divisors.card : ℝ) ≤ (T : ℝ)^12 := by
    exact_mod_cast (mem_filter.mp hq).2.1
  have hτ₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q.divisors.card) hτ 2
  rw [← pow_mul] at hτ₂
  have hw : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
  rw [abs_mul, abs_of_nonneg hw, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hw
  exact (abs_guardedDifferenceRow_le hq0 (A q) (hA q hq) h).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hτ₂) (Nat.cast_nonneg _))

theorem eventually_guardedSelectedWidth_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ regularLongDenominators n, A q ⊆ selectedNumerators n q) →
      guardedSelectedWidth n A ≤ ε * (n : ℝ) ^ (-sharpHalfPacketExponent) := by
  filter_upwards [eventually_selectedCenters_total_width_sharp hε] with n hWidth
  intro A hA
  unfold guardedSelectedWidth
  calc
    _ ≤ ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        (selectedNumerators n q).card := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hA q hq)))
      unfold staticDirichletWidth
      positivity
    _ ≤ ∑ q ∈ longDenominators n, staticDirichletWidth n q * (selectedNumerators n q).card := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro q _ _
      unfold staticDirichletWidth
      positivity
    _ ≤ _ := by
      rw [selectedCenters_sum] at hWidth
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using hWidth

private theorem conductorLogScale_le_four_log {n : ℕ} (hn : 2 ≤ n) :
    (conductorLogScale n : ℝ) ≤ 4 * (1 + Real.log n) := by
  have hn₂ : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let k := Nat.log 2 (n+2)
  have hp : (2 : ℝ)^k ≤ (n : ℝ)+2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have hLog := Real.log_le_log (by positivity : 0 < (n : ℝ)+2)
    (show (n : ℝ)+2 ≤ 2*n by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne'] at hLog
  have h2 := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hn₂
  have hlower : (1/2 : ℝ) ≤ Real.log 2 :=
    by linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hh := mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg (α := ℝ) k)
  change (↑(2+k : ℕ) : ℝ) ≤ _
  push_cast
  linarith only [hl, hLog, h2, hh]

private theorem eventually_conductorLogScale_pow_le_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (conductorLogScale n : ℝ)^k ≤ (n : ℝ)^δ := by
  have hδ' : 0 < δ / ((k : ℝ)+1) := div_pos hδ (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_logScale_le_rpow hδ' (a := 1/4) (by norm_num)] with n hn hLog
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hT₁ : (1 : ℝ) ≤ conductorLogScale n :=
    Nat.one_le_cast.mpr (by unfold conductorLogScale; omega)
  have hT : (conductorLogScale n : ℝ) ≤ (n : ℝ)^(δ / ((k : ℝ)+1)) :=
    (conductorLogScale_le_four_log hn).trans (by linarith only [hLog])
  calc
    _ ≤ (conductorLogScale n : ℝ)^(k+1) := pow_le_pow_right₀ hT₁ (by omega)
    _ ≤ ((n : ℝ)^(δ / ((k : ℝ)+1)))^(k+1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hT _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hn₁), Nat.cast_add, Nat.cast_one,
        div_mul_cancel₀ _ (by positivity : (k : ℝ)+1 ≠ 0)]

theorem guardedDifference_sparse_mass_le (n : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q) (D : Finset ℕ) :
    (∑ h ∈ D, |retainedPrimeDifferenceMass n h * guardedDifferenceKernel n A h|) ≤
      (6 * Real.log 4) * n * guardedSelectedWidth n A *
        (conductorLogScale n : ℝ)^25 * D.card := by
  let T := (conductorLogScale n : ℝ)
  have hT : 1 ≤ T := Nat.one_le_cast.mpr (by unfold conductorLogScale; omega)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hT24 : 1 ≤ T^24 := one_le_pow₀ hT
  have hlog : Real.log n ≤ T := by linarith only [conductorLogScale_log_le n]
  have hB : 2 + T^24 ≤ 3 * T^24 := by linarith only [hT24]
  have hLog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hWidth := guardedSelectedWidth_nonneg n A
  calc
    _ ≤ ∑ _h ∈ D, (Real.log 4 * n * Real.log n) *
        (2 * (2 + T^24) * guardedSelectedWidth n A) := by
      apply sum_le_sum
      intro h _
      rw [abs_mul, abs_of_nonneg (retainedPrimeDifferenceMass_nonneg n h)]
      exact mul_le_mul (retainedPrimeDifferenceMass_le n h)
        (abs_guardedDifferenceKernel_le n A hA h) (abs_nonneg _)
        (by positivity)
    _ ≤ ∑ _h ∈ D, (Real.log 4 * n * T) * (2 * (3 * T^24) * guardedSelectedWidth n A) := by
      apply sum_le_sum
      intro h _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hWidth)
        (by positivity) (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      change (D.card : ℝ) * _ = (6 * Real.log 4) * n * guardedSelectedWidth n A * T^25 * D.card
      ring

/-- Any family of fewer than the critical power of positive differences has
arbitrarily small linear total mass in the guarded sum. -/
theorem eventually_guardedDifference_sparse_mass_le {ε γ : ℝ} (hε : 0 < ε)
    (hγ : γ < sharpHalfPacketExponent) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : ℕ → Finset ℕ) (D : Finset ℕ),
      (∀ q ∈ regularLongDenominators n, A q ⊆ selectedNumerators n q) →
      (D.card : ℝ) ≤ (n : ℝ)^γ →
      (∑ h ∈ D, |retainedPrimeDifferenceMass n h * guardedDifferenceKernel n A h|) ≤ ε*n := by
  classical
  let c : ℝ := 6 * Real.log 4
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_guardedSelectedWidth_le (div_pos hε hc),
    eventually_conductorLogScale_pow_le_rpow 25 (sub_pos.mpr hγ)] with n hn hWidth hScale
  intro A D hA hD
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWidth0 := guardedSelectedWidth_nonneg n A
  have hReduced : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q :=
    fun q hq => (hA q hq).trans (filter_subset _ _)
  calc
    _ ≤ c * n * guardedSelectedWidth n A * (conductorLogScale n : ℝ)^25 * D.card :=
      guardedDifference_sparse_mass_le n A hReduced D
    _ ≤ c * n * ((ε/c) * (n : ℝ)^(-sharpHalfPacketExponent)) *
        (n : ℝ)^(sharpHalfPacketExponent-γ) * (n : ℝ)^γ := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hWidth A hA) (by positivity))
          hScale (by positivity) (by positivity)) hD (Nat.cast_nonneg _) (by positivity)
    _ = ε*n := by
      have hPow : (n : ℝ)^(-sharpHalfPacketExponent) *
          (n : ℝ)^(sharpHalfPacketExponent-γ) * (n : ℝ)^γ = 1 := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0,
          show -sharpHalfPacketExponent + (sharpHalfPacketExponent-γ) + γ = 0 by ring,
          Real.rpow_zero]
      calc
        _ = (c * (ε/c) * n) * ((n : ℝ)^(-sharpHalfPacketExponent) *
            (n : ℝ)^(sharpHalfPacketExponent-γ) * (n : ℝ)^γ) := by ring
        _ = _ := by rw [hPow, mul_one, mul_comm c, div_mul_cancel₀ _ hc.ne']

theorem eventually_abs_guardedCofactorRemainder_sub_sparse_le {ε γ : ℝ} (hε : 0 < ε)
    (hγ : γ < sharpHalfPacketExponent) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : ℕ → Finset ℕ) (D : Finset ℕ),
      (∀ q ∈ regularLongDenominators n, A q ⊆ selectedNumerators n q) →
      (D.card : ℝ) ≤ (n : ℝ)^γ →
      |guardedCofactorRemainder n A - ∑ h ∈ (Icc 1 n) \ D,
        retainedPrimeDifferenceMass n h * guardedDifferenceKernel n A h| ≤ ε*n := by
  classical
  filter_upwards [eventually_guardedDifference_sparse_mass_le hε hγ] with n hSparse
  intro A D hA hD
  let f (h : ℕ) := retainedPrimeDifferenceMass n h * guardedDifferenceKernel n A h
  let F := (Icc 1 n).filter (fun h => h ∈ D)
  have hReduced : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q :=
    fun q hq => (hA q hq).trans (filter_subset _ _)
  have hComplement : (Icc 1 n).filter (fun h => h ∉ D) = (Icc 1 n) \ D := by
    ext h
    simp [and_comm]
  have hSplit : (∑ h ∈ F, f h) + (∑ h ∈ (Icc 1 n) \ D, f h) = ∑ h ∈ Icc 1 n, f h := by
    rw [← hComplement]
    exact sum_filter_add_sum_filter_not _ _ _
  have hCard : (F.card : ℝ) ≤ (n : ℝ)^γ :=
    (Nat.cast_le.mpr (card_le_card (fun h hh => (mem_filter.mp hh).2))).trans hD
  change |guardedCofactorRemainder n A - ∑ h ∈ (Icc 1 n) \ D, f h| ≤ _
  rw [guardedCofactorRemainder_eq_positive_differences n A hReduced]
  change |(∑ h ∈ Icc 1 n, f h) - ∑ h ∈ (Icc 1 n) \ D, f h| ≤ _
  rw [← hSplit, add_sub_cancel_right]
  exact (abs_sum_le_sum_abs _ _).trans (hSparse A F hA hCard)

/-- Absolute values of signed sums of at most k of the packet frequencies. -/
noncomputable def fixedOrderDyadicDifferences (n k : ℕ) : Finset ℕ := by
  classical
  exact (univ : Finset (Fin k → Option (Bool × Fin (ImprovedPacketTail.length n)))).image
    (fun u => (∑ i : Fin k, match u i with
      | none => (0 : ℤ)
      | some (b, j) => if b then (2 : ℤ)^(j.val+1) else -(2 : ℤ)^(j.val+1)).natAbs)

theorem fixedOrderDyadicDifferences_card_le (n k : ℕ) :
    (fixedOrderDyadicDifferences n k).card ≤ conductorLogScale n ^ k := by
  classical
  have hLog : Nat.log 2 n ≤ Nat.log 2 (n+2) := Nat.log_mono_right (Nat.le_add_right n 2)
  have hOne : 1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by simp)
  have hLen : 2 * ImprovedPacketTail.length n + 1 ≤ conductorLogScale n := by
    unfold ImprovedPacketTail.length conductorLogScale
    omega
  unfold fixedOrderDyadicDifferences
  refine card_image_le.trans ?_
  rw [card_univ]
  have hCount : Fintype.card (Fin k → Option (Bool × Fin (ImprovedPacketTail.length n))) =
      (2 * ImprovedPacketTail.length n + 1)^k := by simp
  rw [hCount]
  exact Nat.pow_le_pow_left hLen k

theorem eventually_abs_guardedCofactorRemainder_sub_dyadic_le (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ regularLongDenominators n, A q ⊆ selectedNumerators n q) →
      |guardedCofactorRemainder n A - ∑ h ∈ (Icc 1 n) \ fixedOrderDyadicDifferences n k,
        retainedPrimeDifferenceMass n h * guardedDifferenceKernel n A h| ≤ ε*n := by
  have hγ : (0 : ℝ) < sharpHalfPacketExponent / 2 := by
    norm_num [sharpHalfPacketExponent]
  have hγ' : sharpHalfPacketExponent / 2 < sharpHalfPacketExponent := by linarith
  filter_upwards [eventually_abs_guardedCofactorRemainder_sub_sparse_le hε hγ',
    eventually_conductorLogScale_pow_le_rpow k hγ] with n hSparse hScale
  intro A hA
  have hCard : ((fixedOrderDyadicDifferences n k).card : ℝ) ≤ (conductorLogScale n : ℝ)^k := by
    exact_mod_cast fixedOrderDyadicDifferences_card_le n k
  exact hSparse A _ hA (hCard.trans hScale)

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.abs_guardedDifferenceKernel_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_abs_guardedCofactorRemainder_sub_sparse_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_abs_guardedCofactorRemainder_sub_dyadic_le
