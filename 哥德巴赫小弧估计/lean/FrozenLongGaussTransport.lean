import FrozenLongGaussAggregation

open Filter Finset
open BombieriVinogradov.LargeSieve (primitiveCharacters)
open DyadicMixedB4CharacterFactorBound (norm_dirichlet_gauss_standard)
open DyadicMixedB4DualCharacter (dual_parseval)
open DyadicMixedB4ConductorPartition (sum_conductor_partition)

namespace Goldbach.PrivateResearch

private theorem retainedPrimeCharacterSum_primitive_changeLevel {s q : ℕ} [NeZero q]
    (n : ℕ) (h : s ∣ q) (χ : DirichletCharacter ℂ s) (hp : χ.IsPrimitive) :
    retainedPrimeCharacterSum n (χ.changeLevel h).primitiveCharacter =
      retainedPrimeCharacterSum n χ := by
  have hc : (χ.changeLevel h).conductor = s :=
    (DirichletCharacter.conductor_changeLevel χ h).trans hp
  generalize hψ : χ.changeLevel h = ψ at hc ⊢
  subst s
  have hχ : ψ.primitiveCharacter = χ := by
    apply DirichletCharacter.changeLevel_injective h
    rw [hψ]
    exact ψ.changeLevel_primitiveCharacter
  rw [hχ]

/-- The contribution of large primitive prime character values to the
additive spectrum along a modulus row. At nonunits the character sum is zero. -/
noncomputable def staticRetainedGaussTail (n q : ℕ) (T : ℝ) (a : ZMod q) : ℂ := by
  classical
  exact if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q =>
      T < ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖),
      (gaussSum χ⁻¹ ZMod.stdAddChar *
        retainedPrimeCharacterSum n χ.primitiveCharacter / (q.totient : ℂ)) * χ a

/-- Finite Parseval over a whole denominator row, with its coefficients grouped
by original conductor. The coefficient uses the actual unshifted Gauss sum. -/
theorem staticRetainedGaussTail_row_energy_le (n q : ℕ) [NeZero q] (T : ℝ) :
    (∑ a : ZMod q, ‖staticRetainedGaussTail n q T a‖ ^ 2) ≤
      ∑ s ∈ q.divisors, ((s : ℝ) / q.totient) *
        ∑ χ ∈ (primitiveCharacters s).filter (fun χ => T < ‖retainedPrimeCharacterSum n χ‖),
          ‖retainedPrimeCharacterSum n χ‖ ^ 2 := by
  classical
  have hqφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let S := univ.filter (fun χ : DirichletCharacter ℂ q =>
    T < ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖)
  let C (χ : DirichletCharacter ℂ q) : ℂ :=
    gaussSum χ⁻¹ ZMod.stdAddChar * retainedPrimeCharacterSum n χ.primitiveCharacter / (q.totient : ℂ)
  unfold staticRetainedGaussTail
  simp only [dite_eq_right (NeZero.ne q)]
  change (∑ a : ZMod q, ‖∑ χ ∈ S, C χ * χ a‖ ^ 2) ≤ _
  rw [dual_parseval S C, mul_sum]
  calc
    _ ≤ ∑ χ ∈ S, ((χ.conductor : ℝ) / q.totient) *
        ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖ ^ 2 := by
      apply sum_le_sum
      intro χ _
      have hb := norm_dirichlet_gauss_standard χ⁻¹
      rw [DirichletCharacter.conductor_inv] at hb
      have hgauss := pow_le_pow_left₀ (norm_nonneg _) hb 2
      rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hgauss
      have hC : (q.totient : ℝ) * ‖C χ‖ ^ 2 =
          (‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 / q.totient) *
            ‖retainedPrimeCharacterSum n χ.primitiveCharacter‖ ^ 2 := by
        dsimp [C]
        rw [norm_div, norm_mul, Complex.norm_natCast]
        field_simp
      rw [hC]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hgauss hqφ.le) (sq_nonneg _)
    _ = _ := by
      dsimp [S]
      rw [sum_filter, sum_conductor_partition]
      conv_rhs => rw [← sum_attach]
      apply sum_congr rfl
      intro s _
      rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro χ hχ
      have hχp : χ.IsPrimitive := (mem_filter.mp hχ).2
      let hs : s.val ∣ q := Nat.dvd_of_mem_divisors s.property
      rw [retainedPrimeCharacterSum_primitive_changeLevel n hs χ hχp,
        DirichletCharacter.conductor_changeLevel, hχp]

/-- The large-character tail after the actual Gauss transform has a finite
long-denominator budget in the normalization of the static center sum. -/
theorem staticRetainedGaussTail_energy_le (Q n : ℕ) (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) :
    (∑ q ∈ (Ioc Q n).attach, staticDirichletWidth n q.val *
      (letI : NeZero q.val := ⟨((Nat.zero_le _).trans_lt (mem_Ioc.mp q.property).1).ne'⟩
       ∑ a : ZMod q.val, ‖staticRetainedGaussTail n q.val T a‖ ^ 2)) ≤
    (4 * (1 + (Nat.log 2 n : ℝ)) / (((n : ℝ) + 1) * ((Q : ℝ) + 1))) *
      ((256 * (n : ℝ) ^ 2 * (Real.log 4 * n * Real.log n) ^ 2) / T ^ 2) := by
  classical
  refine le_trans ?_ (static_longGauss_primitive_large_values_le Q n hn hT)
  conv_rhs => rw [← sum_attach]
  apply sum_le_sum
  intro q _
  let _ : NeZero q.val := ⟨((Nat.zero_le _).trans_lt (mem_Ioc.mp q.property).1).ne'⟩
  exact mul_le_mul_of_nonneg_left (staticRetainedGaussTail_row_energy_le n q.val T)
    (by unfold staticDirichletWidth; positivity)

/-- Tail energy evaluated at the same reduced centers as the frozen sum. -/
noncomputable def staticRetainedGaussTailCenterEnergy (n : ℕ) (G : Finset ℕ) (T : ℝ) : ℝ :=
  ∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q,
    ‖staticRetainedGaussTail n q T (a : ZMod q)‖ ^ 2

theorem staticRetainedGaussTailCenterEnergy_le (Q n : ℕ) (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) :
    staticRetainedGaussTailCenterEnergy n (Ioc Q n) T ≤
      (4 * (1 + (Nat.log 2 n : ℝ)) / (((n : ℝ) + 1) * ((Q : ℝ) + 1))) *
      ((256 * (n : ℝ) ^ 2 * (Real.log 4 * n * Real.log n) ^ 2) / T ^ 2) := by
  classical
  refine le_trans ?_ (staticRetainedGaussTail_energy_le Q n hn hT)
  unfold staticRetainedGaussTailCenterEnergy
  conv_lhs => rw [← sum_attach]
  apply sum_le_sum
  intro q _
  let _ : NeZero q.val := ⟨((Nat.zero_le _).trans_lt (mem_Ioc.mp q.property).1).ne'⟩
  apply mul_le_mul_of_nonneg_left _ (by unfold staticDirichletWidth; positivity)
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod q.val)) (reducedNumerators q.val) := by
    intro a ha b hb hab
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] at hv
  calc
    _ = ∑ a ∈ (reducedNumerators q.val).image (fun a : ℕ => (a : ZMod q.val)),
          ‖staticRetainedGaussTail n q.val T a‖ ^ 2 := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The primitive character threshold used for the frozen long denominators. -/
noncomputable def staticRetainedGaussThreshold (n : ℕ) : ℝ :=
  Real.sqrt n * (1 + (Nat.log 2 (n + 2) : ℝ)) ^ 7

/-- On the actual frozen denominator band, the squared mass of the large-value
Gauss contribution saves seven powers of the dyadic logarithmic scale. -/
theorem staticRetainedGaussTail_longCenterEnergy_le (n : ℕ) (hn : 1 ≤ n) :
    staticRetainedGaussTailCenterEnergy n (FrozenFarey.longDenominators n)
      (staticRetainedGaussThreshold n) ≤
      4096 * (n : ℝ) / (1 + (Nat.log 2 (n + 2) : ℝ)) ^ 7 := by
  let P := FrozenFarey.enlargedCutoff n
  let Q := n / P
  let L : ℝ := 1 + (Nat.log 2 (n + 2) : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : 0 < P := by
    apply pow_pos
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n + 2)
  have hL : 0 < L := by positivity
  have hPbound : (P : ℝ) ≤ L ^ 4 := by
    change ((Nat.log 2 (n + 2) ^ 4 : ℕ) : ℝ) ≤ _
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by dsimp [L]; linarith) _
  have hA : 1 + (Nat.log 2 n : ℝ) ≤ L := by
    dsimp [L]
    exact add_le_add_right (by exact_mod_cast Nat.log_mono_right (Nat.le_add_right n 2)) 1
  have hB : (n : ℝ) ≤ (P : ℝ) * ((Q : ℝ) + 1) := by
    exact_mod_cast (show n ≤ P * (Q + 1) from (Nat.lt_mul_div_succ n hP).le)
  have hlog : Real.log n ≤ L := by
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by
      exact_mod_cast (Nat.le_add_right n 2).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)).le
    have h := Real.log_le_log hnR hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    refine h.trans ?_
    change _ ≤ 1 + (Nat.log 2 (n + 2) : ℝ)
    have hh : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    nlinarith only [mul_le_of_le_one_right (show (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) + 1 by positivity) hh]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hM : Real.log 4 * (n : ℝ) * Real.log n ≤ 2 * n * L := by gcongr
  have hcoef :
      4 * (1 + (Nat.log 2 n : ℝ)) / (((n : ℝ) + 1) * ((Q : ℝ) + 1)) ≤
        4 * L ^ 5 / (((n : ℝ) + 1) * n) := by
    have hcut : (1 : ℝ) / ((Q : ℝ) + 1) ≤ P / (n : ℝ) := by
      apply ((div_le_div_iff₀ (by positivity) hnR)).mpr
      rwa [one_mul]
    calc
      _ = (4 * (1 + (Nat.log 2 n : ℝ)) / ((n : ℝ) + 1)) * (1 / ((Q : ℝ) + 1)) := by
        field_simp
      _ ≤ (4 * L / ((n : ℝ) + 1)) * ((P : ℝ) / n) := by gcongr
      _ ≤ (4 * L / ((n : ℝ) + 1)) * (L ^ 4 / n) := by gcongr
      _ = _ := by field_simp
  have hTsq : staticRetainedGaussThreshold n ^ 2 = (n : ℝ) * L ^ 14 := by
    change (Real.sqrt n * L ^ 7) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hnR.le, ← pow_mul]
  change staticRetainedGaussTailCenterEnergy n (Ioc Q n) (staticRetainedGaussThreshold n) ≤ _
  refine (staticRetainedGaussTailCenterEnergy_le Q n hn (by unfold staticRetainedGaussThreshold; positivity)).trans ?_
  rw [hTsq]
  calc
    _ ≤ (4 * L ^ 5 / (((n : ℝ) + 1) * n)) *
        ((256 * (n : ℝ) ^ 2 * (2 * (n : ℝ) * L) ^ 2) / ((n : ℝ) * L ^ 14)) := by
      apply mul_le_mul hcoef
      · gcongr
      · positivity
      · positivity
    _ = 4096 * (n : ℝ) / L ^ 7 * ((n : ℝ) / ((n : ℝ) + 1)) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.staticRetainedGaussTail_row_energy_le
#print axioms Goldbach.PrivateResearch.staticRetainedGaussTail_energy_le
#print axioms Goldbach.PrivateResearch.staticRetainedGaussTail_longCenterEnergy_le

