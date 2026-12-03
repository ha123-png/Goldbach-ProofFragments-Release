import FrozenLongGaussReconstruction
import FrozenLongGaussTransport

open Filter Finset
open DyadicMixedB4DualCharacter (dual_parseval)

namespace Goldbach.PrivateResearch

/-- The actual additive synthesis with the exceptional primitive input
characters omitted. The ordinary character amplitudes are the true prime sums. -/
noncomputable def staticRetainedGaussOrdinarySpectrum (n q : ℕ) (a : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    staticRetainedPrimitiveGaussSpectrum n (a : ZMod q) -
      staticRetainedGaussTail n q (staticRetainedGaussThreshold n) (a : ZMod q)

private theorem sum_reducedSquares_le_sum_residues {q : ℕ} [NeZero q] (v : ZMod q → ℂ) :
    (∑ a ∈ reducedNumerators q, ‖v (a : ZMod q)‖ ^ 2) ≤ ∑ a : ZMod q, ‖v a‖ ^ 2 := by
  classical
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod q)) (reducedNumerators q) := by
    intro a ha b hb hab
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] at hv
  calc
    _ = ∑ a ∈ (reducedNumerators q).image (fun a : ℕ => (a : ZMod q)), ‖v a‖ ^ 2 :=
      (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem staticRetainedGaussOrdinary_rowError_le {n q : ℕ} (hq : 0 < q) (hqn : q ≤ n) :
    (∑ a ∈ reducedNumerators q,
      ‖frozenCubePrimeLogSeries n ((a : ℝ) / q) - staticRetainedGaussOrdinarySpectrum n q a‖ ^ 2) ≤
    6 * (q.totient : ℝ) * Real.log n ^ 2 + 3 * ∑ a ∈ reducedNumerators q,
      ‖staticRetainedGaussTail n q (staticRetainedGaussThreshold n) (a : ZMod q)‖ ^ 2 := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let T := staticRetainedGaussThreshold n
  let P (a : ZMod q) := staticRetainedPrimitiveGaussSpectrum n a
  let U (a : ZMod q) := staticRetainedUnitPrimeSpectrum n q a
  let H (a : ZMod q) := staticRetainedGaussTail n q T a
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr hqn)
  have h1 : (∑ a ∈ reducedNumerators q, ‖frozenCubePrimeLogSeries n ((a : ℝ) / q) -
      U (a : ZMod q)‖ ^ 2) ≤ (q.totient : ℝ) * Real.log n ^ 2 := by
    calc
      _ ≤ ∑ a ∈ reducedNumerators q, Real.log n ^ 2 := by
        apply sum_le_sum
        intro a _
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((frozenCubePrimeLogSeries_sub_unitSpectrum_norm_le n a).trans hlog) 2
      _ = _ := by simp [reducedNumerators_card]
  have h2 : (∑ a ∈ reducedNumerators q, ‖U (a : ZMod q) - P (a : ZMod q)‖ ^ 2) ≤
      (q.totient : ℝ) * Real.log n ^ 2 := by
    let V (a : ZMod q) :=
      P a - ∑ χ : DirichletCharacter ℂ q, (gaussSum χ⁻¹ ZMod.stdAddChar *
        retainedPrimeCharacterSum n χ / (q.totient : ℂ)) * χ a
    calc
      _ = ∑ a ∈ reducedNumerators q, ‖V (a : ZMod q)‖ ^ 2 := by
        apply sum_congr rfl
        intro a ha
        let v := ZMod.unitOfCoprime a ((mem_filter.mp ha).2)
        have he := staticRetainedUnitPrimeSpectrum_eq_gauss n v
        have hv : (v : ZMod q) = (a : ZMod q) := rfl
        rw [hv] at he
        dsimp only [U, V]
        rw [he, norm_sub_rev]
      _ ≤ ∑ a : ZMod q, ‖V a‖ ^ 2 := sum_reducedSquares_le_sum_residues V
      _ ≤ (q.totient : ℝ) * Real.log q ^ 2 :=
        staticRetainedPrimitiveGaussSpectrum_sub_induced_row_energy_le n
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2) (by positivity)
  have hPoint (a : ℕ) :
      ‖frozenCubePrimeLogSeries n ((a : ℝ) / q) -
        staticRetainedGaussOrdinarySpectrum n q a‖ ^ 2 ≤
      3 * (‖frozenCubePrimeLogSeries n ((a : ℝ) / q) - U (a : ZMod q)‖ ^ 2 +
        ‖U (a : ZMod q) - P (a : ZMod q)‖ ^ 2 + ‖H (a : ZMod q)‖ ^ 2) := by
    let z := frozenCubePrimeLogSeries n ((a : ℝ) / q)
    let x := z - U (a : ZMod q)
    let y := U (a : ZMod q) - P (a : ZMod q)
    let b := H (a : ZMod q)
    rw [staticRetainedGaussOrdinarySpectrum, dite_eq_right hq.ne']
    change ‖z - (P (a : ZMod q) - b)‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖b‖ ^ 2)
    have he : z - (P (a : ZMod q) - b) = x + y + b := by dsimp [x, y]; ring
    rw [he]
    have ht := (norm_add_le (x + y) b).trans (add_le_add_left (norm_add_le x y) _)
    calc
      _ ≤ (‖x‖ + ‖y‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
      _ ≤ _ := by
        nlinarith only [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖b‖),
          sq_nonneg (‖y‖ - ‖b‖)]
  refine (sum_le_sum (fun a _ => hPoint a)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  dsimp only [H, T]
  linarith only [h1, h2]

private theorem staticWidths_totient_mass_le_two (n : ℕ) (G : Finset ℕ)
    (hG : ∀ q ∈ G, 0 < q ∧ q ≤ n) :
    (∑ q ∈ G, staticDirichletWidth n q * (q.totient : ℝ)) ≤ 2 := by
  have hsub : G ⊆ Icc 1 n := fun q hq => mem_Icc.mpr ⟨(hG q hq).1, (hG q hq).2⟩
  have hcard : (G.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show G.card ≤ n from (card_le_card hsub).trans
      (by simp [Nat.card_Icc]))
  calc
    _ ≤ ∑ q ∈ G, 2 / ((n : ℝ) + 1) := by
      apply sum_le_sum
      intro q hq
      calc
        _ ≤ staticDirichletWidth n q * (q : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le q)
            (by unfold staticDirichletWidth; positivity)
        _ = _ := by
          have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (hG q hq).1
          unfold staticDirichletWidth
          field_simp
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
      linarith only [hcard]

/-- A full finite center error bound for deleting the genuine large primitive
input character spectrum and passing from the actual prime polynomial. -/
theorem staticRetainedGaussOrdinary_longCenterError_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ q ∈ FrozenFarey.longDenominators n, staticDirichletWidth n q *
      ∑ a ∈ reducedNumerators q,
        ‖frozenCubePrimeLogSeries n ((a : ℝ) / q) - staticRetainedGaussOrdinarySpectrum n q a‖ ^ 2) ≤
    12 * Real.log n ^ 2 + 12288 * (n : ℝ) / (1 + (Nat.log 2 (n + 2) : ℝ)) ^ 7 := by
  let G := FrozenFarey.longDenominators n
  let T := staticRetainedGaussThreshold n
  have hG (q : ℕ) (hq : q ∈ G) : 0 < q ∧ q ≤ n := by
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hq
    exact ⟨(Nat.zero_le _).trans_lt h₁, h₂⟩
  calc
    _ ≤ ∑ q ∈ G, staticDirichletWidth n q *
        (6 * (q.totient : ℝ) * Real.log n ^ 2 + 3 * ∑ a ∈ reducedNumerators q,
          ‖staticRetainedGaussTail n q T (a : ZMod q)‖ ^ 2) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (staticRetainedGaussOrdinary_rowError_le (hG q hq).1 (hG q hq).2)
          (by unfold staticDirichletWidth; positivity)
    _ = (6 * Real.log n ^ 2) * (∑ q ∈ G, staticDirichletWidth n q * (q.totient : ℝ)) +
        3 * staticRetainedGaussTailCenterEnergy n G T := by
      unfold staticRetainedGaussTailCenterEnergy
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      have hsmall := staticWidths_totient_mass_le_two n G hG
      have htail := staticRetainedGaussTail_longCenterEnergy_le n hn
      change staticRetainedGaussTailCenterEnergy n G T ≤ _ at htail
      have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 6 * Real.log n ^ 2 by positivity)
      calc
        _ ≤ (6 * Real.log n ^ 2) * 2 +
              3 * (4096 * (n : ℝ) / (1 + (Nat.log 2 (n + 2) : ℝ)) ^ 7) :=
          add_le_add h (mul_le_mul_of_nonneg_left htail (by norm_num))
        _ = _ := by ring

/-- The small-value contribution at an arbitrary nonnegative coefficient
threshold, synthesized with the same Gauss weights as the high tail. -/
noncomputable def staticRetainedGaussSmall (n q : ℕ) (U : ℝ) (a : ZMod q) : ℂ := by
  classical
  exact if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q =>
      ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖ ≤ U),
      (gaussSum χ⁻¹ ZMod.stdAddChar *
        retainedPrimeCharacterSum n χ.primitiveCharacter / (q.totient : ℂ)) * χ a

theorem staticRetainedGaussSmall_row_energy_le (n q : ℕ) [NeZero q] (U : ℝ) :
    (∑ a : ZMod q, ‖staticRetainedGaussSmall n q U a‖ ^ 2) ≤ (q.totient : ℝ) * U ^ 2 := by
  classical
  let S := univ.filter (fun χ : DirichletCharacter ℂ q =>
    ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖ ≤ U)
  let C (χ : DirichletCharacter ℂ q) : ℂ :=
    gaussSum χ⁻¹ ZMod.stdAddChar * retainedPrimeCharacterSum n χ.primitiveCharacter / (q.totient : ℂ)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  unfold staticRetainedGaussSmall
  simp only [dite_eq_right (NeZero.ne q)]
  change (∑ a : ZMod q, ‖∑ χ ∈ S, C χ * χ a‖ ^ 2) ≤ _
  rw [dual_parseval S C, mul_sum]
  calc
    _ ≤ ∑ χ ∈ S, (‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 / (q.totient : ℝ)) * U ^ 2 := by
      apply sum_le_sum
      intro χ hχ
      have h χ : (q.totient : ℝ) * ‖C χ‖ ^ 2 =
          (‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 / (q.totient : ℝ)) *
            ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖ ^ 2 := by
        dsimp [C]
        rw [norm_div, norm_mul, Complex.norm_natCast]
        field_simp
      rw [h]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_filter.mp hχ).2 2) (by positivity)
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
        (‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 / (q.totient : ℝ)) * U ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← sum_mul, ← sum_div, staticRetainedGauss_norm_square_sum]
      field_simp

/-- Weighted squared mass of the small primitive values on the actual frozen
long centers. The bound has no loss in the denominator cutoff. -/
theorem staticRetainedGaussSmall_longCenterEnergy_le (n : ℕ) (U : ℝ) :
    (∑ q ∈ FrozenFarey.longDenominators n, staticDirichletWidth n q *
      ∑ a ∈ reducedNumerators q, ‖staticRetainedGaussSmall n q U (a : ZMod q)‖ ^ 2) ≤ 2 * U ^ 2 := by
  let G := FrozenFarey.longDenominators n
  have hG (q : ℕ) (hq : q ∈ G) : 0 < q ∧ q ≤ n := by
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hq
    exact ⟨(Nat.zero_le _).trans_lt h₁, h₂⟩
  calc
    _ ≤ ∑ q ∈ G, (staticDirichletWidth n q * (q.totient : ℝ)) * U ^ 2 := by
      apply sum_le_sum
      intro q hq
      let _ : NeZero q := ⟨(hG q hq).1.ne'⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((sum_reducedSquares_le_sum_residues (staticRetainedGaussSmall n q U)).trans
          (staticRetainedGaussSmall_row_energy_le n q U))
        (by unfold staticDirichletWidth; positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (staticWidths_totient_mass_le_two n G hG) (sq_nonneg _)

/-- The retained inputs have primitive amplitude above the small cutoff and
at most the high cutoff whenever the cutoffs are ordered. -/
noncomputable def staticRetainedGaussBandSpectrum (n q : ℕ) (U : ℝ) (a : ℕ) : ℂ :=
  staticRetainedGaussOrdinarySpectrum n q a - staticRetainedGaussSmall n q U (a : ZMod q)

theorem staticRetainedGaussBandSpectrum_eq (n q : ℕ) [NeZero q] {U : ℝ}
    (hU : U ≤ staticRetainedGaussThreshold n) (a : ℕ) :
    staticRetainedGaussBandSpectrum n q U a =
      ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q =>
        U < ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖ ∧
        ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖ ≤ staticRetainedGaussThreshold n),
        (gaussSum χ⁻¹ ZMod.stdAddChar *
          retainedPrimeCharacterSum n χ.primitiveCharacter / (q.totient : ℂ)) * χ (a : ZMod q) := by
  classical
  unfold staticRetainedGaussBandSpectrum staticRetainedGaussOrdinarySpectrum staticRetainedGaussSmall
    staticRetainedGaussTail staticRetainedPrimitiveGaussSpectrum
  simp only [dite_eq_right (NeZero.ne q), sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro χ _
  let x := ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖
  change _ - (if staticRetainedGaussThreshold n < x then _ else _) -
    (if x ≤ U then _ else _) =
    if U < x ∧ x ≤ staticRetainedGaussThreshold n then _ else _
  by_cases hlow : x ≤ U
  · simp [hlow, not_lt_of_ge (hlow.trans hU), not_lt_of_ge hlow]
  · by_cases hhigh : x ≤ staticRetainedGaussThreshold n
    · simp [hlow, hhigh, not_lt_of_ge hhigh, lt_of_not_ge hlow]
    · simp [hlow, hhigh, lt_of_not_ge hhigh]

theorem staticRetainedGaussBand_longCenterError_le (n : ℕ) (hn : 1 ≤ n)
    (U : ℝ) :
    (∑ q ∈ FrozenFarey.longDenominators n, staticDirichletWidth n q *
      ∑ a ∈ reducedNumerators q,
        ‖frozenCubePrimeLogSeries n ((a : ℝ) / q) - staticRetainedGaussBandSpectrum n q U a‖ ^ 2) ≤
    2 * (12 * Real.log n ^ 2 + 12288 * (n : ℝ) / (1 + (Nat.log 2 (n + 2) : ℝ)) ^ 7) +
      4 * U ^ 2 := by
  let G := FrozenFarey.longDenominators n
  let z (q a : ℕ) := frozenCubePrimeLogSeries n ((a : ℝ) / q)
  let p := staticRetainedGaussOrdinarySpectrum n
  let s (q a : ℕ) := staticRetainedGaussSmall n q U (a : ZMod q)
  have h (q a : ℕ) :
      ‖z q a - staticRetainedGaussBandSpectrum n q U a‖ ^ 2 ≤
        2 * (‖z q a - p q a‖ ^ 2 + ‖s q a‖ ^ 2) := by
    have he : z q a - staticRetainedGaussBandSpectrum n q U a = (z q a - p q a) + s q a := by
      unfold staticRetainedGaussBandSpectrum
      dsimp [p, s]
      ring
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖z q a - p q a‖ - ‖s q a‖)]
  calc
    _ ≤ ∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q,
        2 * (‖z q a - p q a‖ ^ 2 + ‖s q a‖ ^ 2) :=
      sum_le_sum (fun q _ =>
        mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => h q a))
          (by unfold staticDirichletWidth; positivity))
    _ = 2 * ((∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q,
        ‖z q a - p q a‖ ^ 2) + ∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q,
          ‖s q a‖ ^ 2) := by
      simp_rw [← mul_sum, sum_add_distrib]
      conv_rhs => rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ _ := by
      have h := add_le_add (staticRetainedGaussOrdinary_longCenterError_le n hn)
        (staticRetainedGaussSmall_longCenterEnergy_le n U)
      calc
        _ ≤ 2 * ((12 * Real.log n ^ 2 +
            12288 * (n : ℝ) / (1 + (Nat.log 2 (n + 2) : ℝ)) ^ 7) + 2 * U ^ 2) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
        _ = _ := by ring

noncomputable def staticRetainedGaussLowerThreshold (n : ℕ) : ℝ :=
  Real.sqrt n / (1 + (Nat.log 2 (n + 2) : ℝ)) ^ 4

theorem staticRetainedGaussLowerThreshold_le (n : ℕ) :
    staticRetainedGaussLowerThreshold n ≤ staticRetainedGaussThreshold n := by
  let L : ℝ := 1 + (Nat.log 2 (n + 2) : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Nat.cast_nonneg _)
  change Real.sqrt n / L ^ 4 ≤ Real.sqrt n * L ^ 7
  calc
    _ ≤ Real.sqrt n := (div_le_iff₀ (by positivity)).mpr
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hL))
    _ ≤ _ := le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hL)

private theorem abs_norm_sq_sub_le (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ η * ‖z‖ ^ 2 + (1 + 1 / η) * ‖z - w‖ ^ 2 := by
  have hw : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z (z - w)
  have hSum : ‖z‖ + ‖w‖ ≤ 2 * ‖z‖ + ‖z - w‖ := by linarith only [hw]
  have hYoung : 2 * ‖z‖ * ‖z - w‖ ≤ η * ‖z‖ ^ 2 + ‖z - w‖ ^ 2 / η := by
    apply le_of_mul_le_mul_right _ hη
    calc
      _ ≤ (η * ‖z‖) ^ 2 + ‖z - w‖ ^ 2 := by
        nlinarith only [sq_nonneg (η * ‖z‖ - ‖z - w‖)]
      _ = _ := by field_simp
  calc
    _ = |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) := by
      rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖w‖)]
    _ ≤ ‖z - w‖ * (2 * ‖z‖ + ‖z - w‖) :=
      mul_le_mul (abs_norm_sub_norm_le z w) hSum (by positivity) (norm_nonneg _)
    _ = 2 * ‖z‖ * ‖z - w‖ + ‖z - w‖ ^ 2 := by ring
    _ ≤ (η * ‖z‖ ^ 2 + ‖z - w‖ ^ 2 / η) + ‖z - w‖ ^ 2 :=
      add_le_add hYoung le_rfl
    _ = _ := by ring

private theorem signedGridEnergy_error_le (G : Finset ℕ) (U : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (W : ℕ → ℕ → ℝ)
    (hW : ∀ q ∈ G, ∀ a ∈ U q, |W q a| ≤ 2) (f g : ℕ → ℕ → ℂ)
    {η : ℝ} (hη : 0 < η) :
    |∑ q ∈ G, w q * ∑ a ∈ U q, W q a * (‖f q a‖^2 - ‖g q a‖^2)| ≤
      (2*η) * (∑ q ∈ G, w q * ∑ a ∈ U q, ‖f q a‖^2) +
      (2*(1+1/η)) * (∑ q ∈ G, w q * ∑ a ∈ U q, ‖f q a-g q a‖^2) := by
  let c := 2*η
  let b := 2*(1+1/η)
  have hp (q : ℕ) (hq : q ∈ G) (a : ℕ) (ha : a ∈ U q) :
      |W q a * (‖f q a‖^2 - ‖g q a‖^2)| ≤ c*‖f q a‖^2+b*‖f q a-g q a‖^2 := by
    rw [abs_mul]
    exact (mul_le_mul (hW q hq a ha) (abs_norm_sq_sub_le (f q a) (g q a) hη)
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp [b,c]; ring)
  calc
    _ ≤ ∑ q ∈ G, w q * ∑ a ∈ U q, (c*‖f q a‖^2+b*‖f q a-g q a‖^2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro q hq
      rw [abs_mul,abs_of_nonneg (hw q)]
      exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (hp q hq))) (hw q)
    _ = _ := by
      change _ = c * _ + b * _
      simp only [sum_add_distrib,mul_add,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro q _ <;> apply sum_congr rfl <;> intro a _ <;> ring

/-- Replacement by the two-sided character band on an arbitrary signed
selection with absolute weight at most two. The free parameter balances the
verified full-center energy and the squared band approximation error. -/
theorem staticRetainedGaussBand_signedEnergyError_le (n : ℕ) (hn : 1 ≤ n)
    (U : ℝ) (W : ℕ → ℕ → ℝ)
    (hW : ∀ q ∈ FrozenFarey.longDenominators n, ∀ a ∈ reducedNumerators q, |W q a| ≤ 2)
    {η : ℝ} (hη : 0 < η) :
    |∑ q ∈ FrozenFarey.longDenominators n, staticDirichletWidth n q *
      ∑ a ∈ reducedNumerators q, W q a *
        (‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 -
          ‖staticRetainedGaussBandSpectrum n q U a‖ ^ 2)| ≤
    (2 * η) * staticPrimitiveSelectedEnergy n (FrozenFarey.longDenominators n) reducedNumerators +
      (2 * (1 + 1 / η)) * (2 * (12 * Real.log n ^ 2 +
        12288 * (n : ℝ) / (1 + (Nat.log 2 (n + 2) : ℝ)) ^ 7) + 4 * U ^ 2) := by
  have hwidth (q : ℕ) : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
  have h := signedGridEnergy_error_le (FrozenFarey.longDenominators n) reducedNumerators
    (staticDirichletWidth n) hwidth W hW (fun q a => frozenCubePrimeLogSeries n ((a:ℝ)/q))
    (fun q a => staticRetainedGaussBandSpectrum n q U a) hη
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (staticRetainedGaussBand_longCenterError_le n hn U) (by positivity)))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.staticRetainedGaussOrdinary_longCenterError_le
#print axioms Goldbach.PrivateResearch.staticRetainedGaussSmall_longCenterEnergy_le
#print axioms Goldbach.PrivateResearch.staticRetainedGaussBandSpectrum_eq
#print axioms Goldbach.PrivateResearch.staticRetainedGaussBand_longCenterError_le
#print axioms Goldbach.PrivateResearch.staticRetainedGaussBand_signedEnergyError_le

