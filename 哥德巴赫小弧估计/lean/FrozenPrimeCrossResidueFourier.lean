import FrozenPrimeCrossResidue
import MaskedFourierEnergy

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The log-weighted frozen prime pairs with positive difference `h`. -/
noncomputable def frozenPrimeDifferenceWeight (n : ℕ) (h : ℤ) : ℝ :=
  if 0 < h then
    ∑ p ∈ frozenPrimeSupport n,
      if p + h.toNat ∈ frozenPrimeSupport n then
        Real.log (p : ℝ) * Real.log ((p + h.toNat : ℕ) : ℝ)
      else 0
  else 0

/-- The positive differences left after subtracting the dyadic trace. -/
def frozenPrimeCrossFrequencies (n j : ℕ) : Finset ℤ :=
  (Icc 1 (n : ℤ)).filter (fun h => ¬ (2 : ℕ) ^ (j + 1) ∣ h.toNat)

private theorem frozenSupport_le {n p : ℕ} (hp : p ∈ frozenPrimeSupport n) : p ≤ n :=
  Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)

theorem abs_frozenPrimeDifferenceWeight_le (n : ℕ) (h : ℤ) :
    |frozenPrimeDifferenceWeight n h| ≤ ((n : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 := by
  by_cases hh : 0 < h
  · have hLog (p : ℕ) (hp : p ∈ frozenPrimeSupport n) :
        0 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      have hPrime : p.Prime := (mem_filter.mp hp).2.1
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hPrime.one_lt.le
      have hpn : (p : ℝ) ≤ n := by exact_mod_cast frozenSupport_le hp
      exact ⟨Real.log_nonneg hp1,
        (Real.log_le_log (by linarith) hpn).trans (by linarith)⟩
    let term (p : ℕ) := if p + h.toNat ∈ frozenPrimeSupport n then
      Real.log (p : ℝ) * Real.log ((p + h.toNat : ℕ) : ℝ) else 0
    have hTerm (p : ℕ) (hp : p ∈ frozenPrimeSupport n) :
        0 ≤ term p ∧ term p ≤ (1 + Real.log (n : ℝ)) ^ 2 := by
      by_cases hq : p + h.toNat ∈ frozenPrimeSupport n
      · simp only [term, ite_eq_left hq]
        obtain ⟨hp0, hpL⟩ := hLog p hp
        obtain ⟨hq0, hqL⟩ := hLog (p + h.toNat) hq
        rw [pow_two]
        exact ⟨mul_nonneg hp0 hq0, mul_le_mul hpL hqL hq0 (hp0.trans hpL)⟩
      · simp only [term, ite_eq_right hq]
        exact ⟨le_rfl, sq_nonneg _⟩
    have hCard : (frozenPrimeSupport n).card ≤ n + 1 := by
      simpa [frozenPrimeSupport] using
        (card_le_card (filter_subset (fun p : ℕ => p.Prime ∧ n < p ^ 3) (range (n + 1))))
    rw [frozenPrimeDifferenceWeight, ite_eq_left hh]
    change |∑ p ∈ frozenPrimeSupport n, term p| ≤ _
    rw [abs_of_nonneg (sum_nonneg (fun p hp => (hTerm p hp).1))]
    calc
      _ ≤ ∑ _p ∈ frozenPrimeSupport n, (1 + Real.log (n : ℝ)) ^ 2 :=
        sum_le_sum (fun p hp => (hTerm p hp).2)
      _ = ((frozenPrimeSupport n).card : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (sq_nonneg _)
  · rw [frozenPrimeDifferenceWeight, ite_eq_right hh, abs_zero]
    positivity

/-- The real coefficient is the cosine integral, with the sign convention of
`MaskedFourierEnergy`. -/
theorem maskFourierCoeff_re_eq_integral_cos {H : Set ℝ} (hH : H ⊆ Set.Icc 0 1) (h : ℤ) :
    (maskFourierCoeff H h).re = ∫ t in H, Real.cos (2 * Real.pi * ((h : ℝ) * t)) := by
  have hCont : Continuous (integerFourierPhase (-h)) := by
    unfold integerFourierPhase
    fun_prop
  have hInt : Integrable (integerFourierPhase (-h)) (volume.restrict H) :=
    hCont.continuousOn.integrableOn_Icc.mono_set hH
  rw [maskFourierCoeff, ← RCLike.re_eq_complex_re, ← integral_re hInt]
  simp only [integerFourierPhase, RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re,
    Int.cast_neg, neg_mul, mul_neg, Real.cos_neg]

private theorem sum_frozen_pairs_eq_twice_differences (n : ℕ) (K : ℤ → ℝ) (hK : K 0 = 0) :
    (∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n,
      Real.log (p : ℝ) * Real.log (q : ℝ) * K ↑((p : ℤ) - (q : ℤ)).natAbs) =
      2 * ∑ h ∈ Icc 1 (n : ℤ), frozenPrimeDifferenceWeight n h * K h := by
  let C (p q : ℕ) := if p < q then
    Real.log (p : ℝ) * Real.log (q : ℝ) * K ((q : ℤ) - (p : ℤ)) else 0
  have hPair (p q : ℕ) :
      Real.log (p : ℝ) * Real.log (q : ℝ) * K ↑((p : ℤ) - (q : ℤ)).natAbs = C p q + C q p := by
    obtain hpq | rfl | hqp := lt_trichotomy p q
    · have hAbs : (((p : ℤ) - (q : ℤ)).natAbs : ℤ) = (q : ℤ) - (p : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_nonpos (by omega), neg_sub]
      simp only [C, ite_eq_left hpq, ite_eq_right hpq.not_gt, hAbs, add_zero]
    · simp [C, hK]
    · have hAbs : (((p : ℤ) - (q : ℤ)).natAbs : ℤ) = (p : ℤ) - (q : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
      simp only [C, ite_eq_left hqp, ite_eq_right hqp.not_gt, hAbs, zero_add,
        mul_comm (Real.log (p : ℝ)) (Real.log (q : ℝ))]
  have hSwap : (∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n, C q p) =
      ∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n, C p q := sum_comm
  have hReindex (p : ℕ) :
      (∑ q ∈ frozenPrimeSupport n, C p q) = ∑ h ∈ Icc 1 (n : ℤ),
        if p + h.toNat ∈ frozenPrimeSupport n then
          Real.log (p : ℝ) * Real.log ((p + h.toNat : ℕ) : ℝ) * K h else 0 := by
    unfold C
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fun q : ℕ => (q : ℤ) - p) (fun h : ℤ => p + h.toNat) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqS, hpq⟩ := mem_filter.mp hq
      have hqn := frozenSupport_le hqS
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simpa only [show p + ((q : ℤ) - p).toNat = q by omega] using hqS
    · intro h hh
      obtain ⟨hhRange, hhS⟩ := mem_filter.mp hh
      have hh1 := (mem_Icc.mp hhRange).1
      exact mem_filter.mpr ⟨hhS, by omega⟩
    · intro q hq
      have hpq := (mem_filter.mp hq).2
      omega
    · intro h hh
      have hh1 := (mem_Icc.mp (mem_filter.mp hh).1).1
      omega
    · intro q hq
      have hpq := (mem_filter.mp hq).2
      simp only [show p + ((q : ℤ) - p).toNat = q by omega]
  calc
    _ = (∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n, C p q) +
        (∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n, C q p) := by
      simp_rw [hPair, sum_add_distrib]
    _ = 2 * (∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n, C p q) := by
      rw [hSwap, two_mul]
    _ = _ := by
      congr 1
      simp_rw [hReindex]
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      have hh0 : 0 < h := by
        have hh1 := (mem_Icc.mp hh).1
        omega
      rw [frozenPrimeDifferenceWeight, ite_eq_left hh0, sum_mul]
      apply sum_congr rfl
      intro p _
      split <;> simp [*]

/-- The actual integral of the signed cross-residue term grouped by positive
differences. The two orders of each pair supply the factor of two. -/
theorem integral_frozenPrimeCrossResidue_eq_fourier {H : Set ℝ} (hH : H ⊆ Set.Icc 0 1)
    (n j : ℕ) :
    (∫ t in H, frozenPrimeCrossResidue n j t) =
      2 * ∑ h ∈ frozenPrimeCrossFrequencies n j,
        frozenPrimeDifferenceWeight n h * (maskFourierCoeff H h).re := by
  let K (h : ℤ) := if ¬ (2 : ℕ) ^ (j + 1) ∣ h.toNat then (maskFourierCoeff H h).re else 0
  have hK : K 0 = 0 := by simp [K]
  let F (p q : ℕ) (t : ℝ) :=
    if ¬ (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs then
      Real.log (p : ℝ) * Real.log (q : ℝ) *
        Real.cos (2 * Real.pi * ((((p : ℤ) - (q : ℤ)).natAbs : ℝ) * t))
    else 0
  have hInt (p q : ℕ) : Integrable (F p q) (volume.restrict H) := by
    have hCont : Continuous (F p q) := by
      by_cases hd : (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs
      · simp only [F, ite_eq_right (not_not.mpr hd)]
        exact continuous_const
      · simp only [F, ite_eq_left hd]
        fun_prop
    exact hCont.continuousOn.integrableOn_Icc.mono_set hH
  have hOne (p q : ℕ) : (∫ t in H, F p q t) =
      Real.log (p : ℝ) * Real.log (q : ℝ) * K ↑((p : ℤ) - (q : ℤ)).natAbs := by
    by_cases hd : (2 : ℕ) ^ (j + 1) ∣ ((p : ℤ) - (q : ℤ)).natAbs
    · simp only [F, K, Int.toNat_natCast, ite_eq_right (not_not.mpr hd), integral_zero, mul_zero]
    · simp only [F, K, Int.toNat_natCast, ite_eq_left hd, integral_const_mul,
        maskFourierCoeff_re_eq_integral_cos hH, Int.cast_natCast]
  change (∫ t in H, ∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n, F p q t) = _
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hInt p q))]
  calc
    _ = ∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n,
        Real.log (p : ℝ) * Real.log (q : ℝ) * K ↑((p : ℤ) - (q : ℤ)).natAbs := by
      apply sum_congr rfl
      intro p _
      rw [integral_finsetSum _ (fun q _ => hInt p q)]
      exact sum_congr rfl (fun q _ => hOne p q)
    _ = 2 * ∑ h ∈ Icc 1 (n : ℤ), frozenPrimeDifferenceWeight n h * K h :=
      sum_frozen_pairs_eq_twice_differences n K hK
    _ = _ := by
      congr 1
      rw [frozenPrimeCrossFrequencies, sum_filter]
      apply sum_congr rfl
      intro h _
      by_cases hd : (2 : ℕ) ^ (j + 1) ∣ h.toNat <;> simp [K, hd]

/-- Every paid window can be deleted with its absolute Fourier budget,
leaving the signed sum on the unhandled differences. -/
theorem integral_frozenPrimeCrossResidue_le_sdiff {H : Set ℝ} (hH : H ⊆ Set.Icc 0 1)
    (n j : ℕ) (S : Finset ℤ) :
    (∫ t in H, frozenPrimeCrossResidue n j t) ≤
      2 * ((∑ h ∈ frozenPrimeCrossFrequencies n j \ S,
        frozenPrimeDifferenceWeight n h * (maskFourierCoeff H h).re) +
      ∑ h ∈ S, |frozenPrimeDifferenceWeight n h| * ‖maskFourierCoeff H h‖) := by
  let A := frozenPrimeCrossFrequencies n j
  let f (h : ℤ) := frozenPrimeDifferenceWeight n h * (maskFourierCoeff H h).re
  let g (h : ℤ) := |frozenPrimeDifferenceWeight n h| * ‖maskFourierCoeff H h‖
  have hSplit : (∑ h ∈ A, f h) = (∑ h ∈ A \ S, f h) + ∑ h ∈ A ∩ S, f h := by
    have hDiff : A \ (A ∩ S) = A \ S := by
      ext h
      simp +contextual
    simpa only [hDiff] using
      (sum_sdiff (f := f) (inter_subset_left : A ∩ S ⊆ A)).symm
  have hg (h : ℤ) : f h ≤ g h := calc
    _ ≤ |f h| := le_abs_self _
    _ = |frozenPrimeDifferenceWeight n h| * |(maskFourierCoeff H h).re| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have hPaid : (∑ h ∈ A ∩ S, f h) ≤ ∑ h ∈ S, g h :=
    (sum_le_sum fun h _ => hg h).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun h _ _ => by dsimp [g]; positivity))
  rw [integral_frozenPrimeCrossResidue_eq_fourier hH]
  change 2 * (∑ h ∈ A, f h) ≤ 2 * ((∑ h ∈ A \ S, f h) + ∑ h ∈ S, g h)
  rw [hSplit]
  gcongr

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.abs_frozenPrimeDifferenceWeight_le
#print axioms Goldbach.PrivateResearch.integral_frozenPrimeCrossResidue_eq_fourier
#print axioms Goldbach.PrivateResearch.integral_frozenPrimeCrossResidue_le_sdiff
