import LagResiduePolynomial
import StaticPrimitivePrimePairBudget

open Finset

namespace Goldbach.PrivateResearch.FrozenFarey

private theorem retainedPrime_mem_primesLE {n p : ℕ} (hp : p ∈ cubeRetainedPrimes n) :
    p ∈ Nat.primesLE n := by
  obtain ⟨hr,hp',_⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hr),hp'⟩

private theorem retainedPrime_congruent_card_le (n q p : ℕ) :
    ((cubeRetainedPrimes n).filter (fun l : ℕ =>
      Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) 0)).card ≤ n / q + 1 := by
  let J := (cubeRetainedPrimes n).filter (fun l : ℕ =>
    Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) 0)
  have hMod (l : ℕ) (hl : l ∈ J) : p % q = l % q := by
    have he := (mem_filter.mp hl).2
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      Int.cast_zero, sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at he
    exact he
  rw [← card_range (n / q + 1)]
  apply card_le_card_of_injOn (fun a : ℕ => a / q)
  · intro a ha
    have hna := (Nat.mem_primesLE.mp (retainedPrime_mem_primesLE (mem_filter.mp ha).1)).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hna))
  · intro a ha b hb he
    change a / q = b / q at he
    have haEq := Nat.mod_add_div a q
    have hbEq := Nat.mod_add_div b q
    rw [← hMod a ha, he] at haEq
    rw [← hMod b hb] at hbEq
    exact haEq.symm.trans hbEq

private theorem frozen_fullGrid_average_eq_pairs {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∑ a ∈ range q, ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2) / (q : ℝ) =
      ∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ (cubeRetainedPrimes n).filter
        (fun l : ℕ => Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) 0),
        Real.log p * Real.log l := by
  have h := residualPolynomial_lag_character_eq_pair_sum hq (0 : ℤ) (cubeRetainedPrimes n)
    (fun p => (Real.log p : ℂ)) (0 : ℝ)
  have hAtZero (a : ℕ) : integerFourierPhase (0 : ℤ) ((a : ℝ) / q) = 1 := by
    simp [integerFourierPhase]
  have hZeroArg (u : ℤ) : integerFourierPhase u 0 = 1 := by
    simp [integerFourierPhase]
  simp only [neg_zero, hAtZero, zero_add, one_mul, hZeroArg, mul_one, Complex.conj_ofReal,
    ← frozenCubePrimeLogSeries_eq_retained] at h
  exact_mod_cast h

/-- The entire additive grid has mean square at most one residue-class
capacity times the total log-weighted mass. -/
theorem frozenCubePrimeLogSeries_fullGrid_average_le {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∑ a ∈ range q, ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2) / (q : ℝ) ≤
      ((n / q : ℕ) + 1 : ℝ) * (Real.log 4 * n) * Real.log n := by
  let I := cubeRetainedPrimes n
  let K := ((n / q : ℕ) + 1 : ℝ) * Real.log n
  have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hClass (p : ℕ) :
      (∑ l ∈ I.filter (fun l : ℕ => Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) 0),
        Real.log l) ≤ K := by
    let J := I.filter (fun l : ℕ => Int.ModEq (q : ℤ) ((p : ℤ) - (l : ℤ)) 0)
    have hCard : J.card ≤ n / q + 1 := retainedPrime_congruent_card_le n q p
    calc
      _ ≤ ∑ l ∈ J, Real.log n := by
        apply sum_le_sum
        intro l hl
        obtain ⟨hln,hprime⟩ := Nat.mem_primesLE.mp (retainedPrime_mem_primesLE (mem_filter.mp hl).1)
        exact Real.log_le_log (Nat.cast_pos.mpr hprime.pos) (Nat.cast_le.mpr hln)
      _ = (J.card : ℝ) * Real.log n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hLog
  have hMass : (∑ p ∈ I, Real.log p) ≤ Real.log 4 * n := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp => retainedPrime_mem_primesLE hp)
      (fun p _ _ => Real.log_natCast_nonneg p)
  rw [frozen_fullGrid_average_eq_pairs hq]
  calc
    _ ≤ ∑ p ∈ I, Real.log p * K := by
      apply sum_le_sum
      intro p _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hClass p) (Real.log_natCast_nonneg p)
    _ = (∑ p ∈ I, Real.log p) * K := (sum_mul ..).symm
    _ ≤ (Real.log 4 * n) * K := mul_le_mul_of_nonneg_right hMass hK
    _ = _ := by dsimp only [K]; ring

/-- A single reduced row has a Chebyshev budget independent of the number
of other denominators selected. -/
theorem staticSingleDenominatorEnergy_le {q : ℕ} (hq : 0 < q) (n : ℕ) :
    staticDirichletWidth n q *
      (∑ a ∈ reducedNumerators q, ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2) ≤
      2 * ((n / q : ℕ) + 1 : ℝ) * Real.log 4 * Real.log n := by
  let V (a : ℕ) := ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2
  let K := 2 * ((n / q : ℕ) + 1 : ℝ) * Real.log 4 * Real.log n
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hAll : (∑ a ∈ reducedNumerators q, V a) ≤ ∑ a ∈ range q, V a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ staticDirichletWidth n q * (∑ a ∈ range q, V a) :=
      mul_le_mul_of_nonneg_left hAll (by unfold staticDirichletWidth; positivity)
    _ = (2 / ((n : ℝ) + 1)) * ((∑ a ∈ range q, V a) / (q : ℝ)) := by
      unfold staticDirichletWidth
      field_simp [hqR.ne', hN.ne']
    _ ≤ (2 / ((n : ℝ) + 1)) *
        (((n / q : ℕ) + 1 : ℝ) * (Real.log 4 * n) * Real.log n) :=
      mul_le_mul_of_nonneg_left (frozenCubePrimeLogSeries_fullGrid_average_le hq n) (by positivity)
    _ = ((n : ℝ) / ((n : ℝ) + 1)) * K := by
      dsimp only [K]
      ring
    _ ≤ _ := mul_le_of_le_one_left hK ((div_le_one hN).mpr (by linarith))

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenCubePrimeLogSeries_fullGrid_average_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.staticSingleDenominatorEnergy_le
