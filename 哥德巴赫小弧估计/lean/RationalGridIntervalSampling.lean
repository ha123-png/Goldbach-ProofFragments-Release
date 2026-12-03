import LagResiduePolynomial

/-!
The residue count extends the prime-only count in
`StaticSingleDenominatorEnergy.lean`. Frequency translation uses the common
unit phase from the translation argument in `DualPacketBandEnergy.lean`.
-/

open Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

private theorem integerPhase_zero_frequency (t : ℝ) : integerFourierPhase 0 t = 1 := by
  simp [integerFourierPhase]

private theorem integerPhase_norm (k : ℤ) (t : ℝ) : ‖integerFourierPhase k t‖ = 1 := by
  rw [integerFourierPhase, Complex.norm_exp_ofReal_mul_I]

private theorem integerPhase_add_frequency (k l : ℤ) (t : ℝ) :
    integerFourierPhase (k+l) t = integerFourierPhase k t * integerFourierPhase l t := by
  unfold integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem zeroLag_iff_natModEq (q p l : ℕ) :
    Int.ModEq (q : ℤ) ((p : ℤ)-l) 0 ↔ Nat.ModEq q l p := by
  rw [Int.modEq_zero_iff_dvd, Nat.modEq_iff_dvd]

/-- The zero residue character retains precisely the conjugate pairs from
the same class in the full shifted grid mean. -/
theorem residualPolynomial_grid_mean_eq_congruent_pairs {q : ℕ} (hq : 0 < q)
    (I : Finset ℕ) (c : ℕ → ℂ) (β : ℝ) :
    (∑ a ∈ range q, ‖residualPolynomial I c (β + (a : ℝ)/q)‖^2) / (q : ℝ) =
      ∑ p ∈ I, ∑ l ∈ I.filter (fun l => Nat.ModEq q l p),
        (c p * conj (c l) * integerFourierPhase ((p : ℤ)-l) β).re := by
  have hPair := residualPolynomial_lag_character_eq_pair_sum hq 0 I c β
  simp only [neg_zero, integerPhase_zero_frequency, one_mul] at hPair
  have hCast : (↑((∑ a ∈ range q, ‖residualPolynomial I c (β + (a : ℝ)/q)‖^2) /
        (q : ℝ)) : ℂ) =
      (∑ a ∈ range q, (↑(‖residualPolynomial I c (β + (a : ℝ)/q)‖^2) : ℂ)) / (q : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  rw [← hCast] at hPair
  simpa only [Complex.ofReal_re, Complex.re_sum, zeroLag_iff_natModEq] using
    congrArg Complex.re hPair

private theorem residueCard_le_of_subset_range {I : Finset ℕ} {H q : ℕ}
    (hI : I ⊆ range H) (p : ℕ) :
    (I.filter (fun l => Nat.ModEq q l p)).card ≤ H/q+1 := by
  rw [← card_range (H/q+1)]
  apply card_le_card_of_injOn (fun l : ℕ => l/q)
  · intro l hl
    have hlH := mem_range.mp (hI (mem_filter.mp hl).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlH.le))
  · intro l hl k hk hDiv
    change l/q = k/q at hDiv
    have hlMod : Nat.ModEq q l p := (mem_filter.mp hl).2
    have hkMod : Nat.ModEq q k p := (mem_filter.mp hk).2
    have hMod : l%q = k%q := hlMod.trans hkMod.symm
    calc
      l = l%q+q*(l/q) := (Nat.mod_add_div l q).symm
      _ = k%q+q*(k/q) := by rw [hMod, hDiv]
      _ = k := Nat.mod_add_div k q

private theorem sum_congruent_pairs_right_eq_left (q : ℕ) (I : Finset ℕ) (E : ℕ → ℝ) :
    (∑ p ∈ I, ∑ l ∈ I.filter (fun l => Nat.ModEq q l p), E l) =
      ∑ p ∈ I, ∑ l ∈ I.filter (fun l => Nat.ModEq q l p), E p := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  simp only [show Nat.ModEq q p l ↔ Nat.ModEq q l p from Nat.ModEq.comm]

/-- A full translated grid has squared sampling norm bounded by the maximum
number of coefficients in one residue class times the unaliased norm. -/
theorem residualPolynomial_shifted_grid_energy_le_of_residueCard {q C : ℕ} (hq : 0 < q)
    (I : Finset ℕ) (hI : ∀ p ∈ I, (I.filter (fun l => Nat.ModEq q l p)).card ≤ C)
    (c : ℕ → ℂ) (β : ℝ) :
    (∑ a ∈ range q, ‖residualPolynomial I c (β + (a : ℝ)/q)‖^2) ≤
      (q : ℝ)*(C : ℝ)*(∑ m ∈ I, ‖c m‖^2) := by
  let E (m : ℕ) := ‖c m‖^2
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hPt (p l : ℕ) :
      (c p * conj (c l) * integerFourierPhase ((p:ℤ)-l) β).re ≤ (E p+E l)/2 := by
    calc
      _ ≤ ‖c p * conj (c l) * integerFourierPhase ((p:ℤ)-l) β‖ := Complex.re_le_norm _
      _ = ‖c p‖*‖c l‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj, integerPhase_norm, mul_one]
      _ ≤ _ := by
        dsimp only [E]
        nlinarith only [sq_nonneg (‖c p‖-‖c l‖)]
  have hMean : (∑ a ∈ range q, ‖residualPolynomial I c (β + (a : ℝ)/q)‖^2) / (q : ℝ) ≤
      (C : ℝ)*(∑ m ∈ I, E m) := by
    rw [residualPolynomial_grid_mean_eq_congruent_pairs hq]
    calc
      _ ≤ ∑ p ∈ I, ∑ l ∈ I.filter (fun l => Nat.ModEq q l p), (E p+E l)/2 :=
        sum_le_sum (fun p _ => sum_le_sum (fun l _ => hPt p l))
      _ = ((∑ p ∈ I, ∑ l ∈ I.filter (fun l => Nat.ModEq q l p), E p) +
          (∑ p ∈ I, ∑ l ∈ I.filter (fun l => Nat.ModEq q l p), E l)) / 2 := by
        simp_rw [← sum_div, sum_add_distrib]
      _ = ∑ p ∈ I, ∑ l ∈ I.filter (fun l => Nat.ModEq q l p), E p := by
        rw [sum_congruent_pairs_right_eq_left]
        ring
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro p hp
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hI p hp)) (sq_nonneg _)
  exact ((div_le_iff₀ hqR).mp hMean).trans_eq (by dsimp only [E]; ring)

/-- Sampling an interval of `H` frequencies on the complete shifted grid
costs at most `1 + H / q` relative to unaliased sampling. -/
theorem residualPolynomial_shifted_grid_interval_energy_le {H q : ℕ} (hq : 0 < q)
    (I : Finset ℕ) (hI : I ⊆ range H) (c : ℕ → ℂ) (β : ℝ) :
    (∑ a ∈ range q, ‖residualPolynomial I c (β + (a : ℝ)/q)‖^2) ≤
      (q : ℝ)*((H/q+1 : ℕ) : ℝ)*(∑ m ∈ I, ‖c m‖^2) :=
  residualPolynomial_shifted_grid_energy_le_of_residueCard hq I
    (fun p _ => residueCard_le_of_subset_range hI p) c β

/-- If the interval has at most `q` frequencies then distinct frequencies
do not alias and the complete shifted grid energy is exact. -/
theorem residualPolynomial_shifted_grid_interval_energy_eq {H q : ℕ} (hq : 0 < q) (hH : H ≤ q)
    (I : Finset ℕ) (hI : I ⊆ range H) (c : ℕ → ℂ) (β : ℝ) :
    (∑ a ∈ range q, ‖residualPolynomial I c (β + (a : ℝ)/q)‖^2) =
      (q : ℝ)*(∑ m ∈ I, ‖c m‖^2) := by
  have hFiber (p : ℕ) (hp : p ∈ I) :
      I.filter (fun l => Nat.ModEq q l p) = {p} := by
    ext l
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hl, hMod⟩
      have hL := (mem_range.mp (hI hl)).trans_le hH
      have hP := (mem_range.mp (hI hp)).trans_le hH
      change l%q = p%q at hMod
      simpa only [Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hP] using hMod
    · rintro rfl
      exact ⟨hp, Nat.ModEq.refl _⟩
  have hSum :
      (∑ p ∈ I, ∑ l ∈ I.filter (fun l => Nat.ModEq q l p),
        (c p * conj (c l) * integerFourierPhase ((p : ℤ)-l) β).re) =
      ∑ m ∈ I, ‖c m‖^2 := by
    apply sum_congr rfl
    intro p hp
    rw [hFiber p hp, sum_singleton, sub_self, integerPhase_zero_frequency, mul_one,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h := (div_eq_iff hqR).mp ((residualPolynomial_grid_mean_eq_congruent_pairs hq I c β).trans hSum)
  exact h.trans (mul_comm _ _)

private theorem integerInterval_translate_to_nat {B : ℤ} {H : ℕ}
    (I : Finset ℤ) (hI : I ⊆ Ico B (B + (H : ℤ))) (c : ℤ → ℂ) :
    ∃ (J : Finset ℕ) (d : ℕ → ℂ), J ⊆ range H ∧
      (∀ t : ℝ, ‖∑ m ∈ I, c m * integerFourierPhase m t‖ = ‖residualPolynomial J d t‖) ∧
      (∑ k ∈ J, ‖d k‖^2) = ∑ m ∈ I, ‖c m‖^2 := by
  let shift (m : ℤ) := (m-B).toNat
  let J := I.image shift
  let d (k : ℕ) := c (B+k)
  have hShift (m : ℤ) (hm : m ∈ I) : B+(shift m : ℤ) = m := by
    dsimp only [shift]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (mem_Ico.mp (hI hm)).1)]
    omega
  have hInj : Set.InjOn shift (↑I : Set ℤ) := by
    intro k hk l hl he
    rw [← hShift k hk, ← hShift l hl, he]
  have hJ : J ⊆ range H := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    apply mem_range.mpr
    exact_mod_cast (show (shift m : ℤ) < (H : ℤ) by
      have hUpper := (mem_Ico.mp (hI hm)).2
      have hOffset := hShift m hm
      omega)
  have hPoly (t : ℝ) :
      (∑ m ∈ I, c m * integerFourierPhase m t) = integerFourierPhase B t * residualPolynomial J d t := by
    rw [residualPolynomial_eq_sum, mul_sum]
    dsimp only [J]
    rw [sum_image hInj]
    apply sum_congr rfl
    intro m hm
    change c m * integerFourierPhase m t =
      integerFourierPhase B t * (c (B + (shift m : ℤ)) * integerFourierPhase (shift m : ℤ) t)
    have hPhase := integerPhase_add_frequency B (shift m : ℤ) t
    rw [hShift m hm] at hPhase
    rw [hPhase, hShift m hm]
    ring
  refine ⟨J, d, hJ, ?_, ?_⟩
  · intro t
    rw [hPoly, norm_mul, integerPhase_norm, one_mul]
  · dsimp only [J]
    rw [sum_image hInj]
    exact sum_congr rfl (fun m hm => by simp only [d, hShift m hm])

/-- The shifted grid estimate also applies to every integer translate of a
finite support in an interval of length `H`. -/
theorem integerInterval_shifted_grid_energy_le {B : ℤ} {H q : ℕ} (hq : 0 < q)
    (I : Finset ℤ) (hI : I ⊆ Ico B (B + (H : ℤ))) (c : ℤ → ℂ) (β : ℝ) :
    (∑ a ∈ range q, ‖∑ m ∈ I, c m * integerFourierPhase m (β + (a : ℝ)/q)‖^2) ≤
      (q : ℝ)*((H/q+1 : ℕ) : ℝ)*(∑ m ∈ I, ‖c m‖^2) := by
  obtain ⟨J, d, hJ, hNorm, hCoeff⟩ := integerInterval_translate_to_nat I hI c
  simp_rw [hNorm, ← hCoeff]
  exact residualPolynomial_shifted_grid_interval_energy_le hq J hJ d β

/-- An integer translate of a short interval has no aliases on the
complete shifted grid. -/
theorem integerInterval_shifted_grid_energy_eq {B : ℤ} {H q : ℕ} (hq : 0 < q) (hH : H ≤ q)
    (I : Finset ℤ) (hI : I ⊆ Ico B (B + (H : ℤ))) (c : ℤ → ℂ) (β : ℝ) :
    (∑ a ∈ range q, ‖∑ m ∈ I, c m * integerFourierPhase m (β + (a : ℝ)/q)‖^2) =
      (q : ℝ)*(∑ m ∈ I, ‖c m‖^2) := by
  obtain ⟨J, d, hJ, hNorm, hCoeff⟩ := integerInterval_translate_to_nat I hI c
  simp_rw [hNorm, ← hCoeff]
  exact residualPolynomial_shifted_grid_interval_energy_eq hq hH J hJ d β

/-- Complete short-support rows have exact sampling energy even with a
different translation and multiplier in each row. -/
theorem integerInterval_shifted_grid_rows_energy_eq {B : ℤ} {H : ℕ}
    (G : Finset ℕ) (hG : ∀ q ∈ G, 0 < q ∧ H ≤ q)
    (I : Finset ℤ) (hI : I ⊆ Ico B (B + (H : ℤ))) (c : ℤ → ℂ)
    (β W : ℕ → ℝ) :
    (∑ q ∈ G, W q * ∑ a ∈ range q,
      ‖∑ m ∈ I, c m * integerFourierPhase m (β q + (a : ℝ)/q)‖^2) =
      (∑ q ∈ G, W q*(q : ℝ))*(∑ m ∈ I, ‖c m‖^2) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro q hq
  rw [integerInterval_shifted_grid_energy_eq (hG q hq).1 (hG q hq).2 I hI c, mul_assoc]

/-- Passing to any selected subgrid preserves the unaliased upper bound
when the weights of the rows are nonnegative. -/
theorem integerInterval_shifted_subgrid_rows_energy_le {B : ℤ} {H : ℕ}
    (G : Finset ℕ) (hG : ∀ q ∈ G, 0 < q ∧ H ≤ q)
    (I : Finset ℤ) (hI : I ⊆ Ico B (B + (H : ℤ))) (c : ℤ → ℂ)
    (A : ℕ → Finset ℕ) (hA : ∀ q ∈ G, A q ⊆ range q)
    (β W : ℕ → ℝ) (hW : ∀ q ∈ G, 0 ≤ W q) :
    (∑ q ∈ G, W q * ∑ a ∈ A q,
      ‖∑ m ∈ I, c m * integerFourierPhase m (β q + (a : ℝ)/q)‖^2) ≤
      (∑ q ∈ G, W q*(q : ℝ))*(∑ m ∈ I, ‖c m‖^2) := by
  apply le_trans _ (integerInterval_shifted_grid_rows_energy_eq G hG I hI c β W).le
  exact sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (hA q hq) (fun _ _ _ => sq_nonneg _)) (hW q hq)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integerInterval_shifted_grid_energy_le
#print axioms Goldbach.PrivateResearch.integerInterval_shifted_grid_energy_eq
#print axioms Goldbach.PrivateResearch.integerInterval_shifted_grid_rows_energy_eq
#print axioms Goldbach.PrivateResearch.integerInterval_shifted_subgrid_rows_energy_le
