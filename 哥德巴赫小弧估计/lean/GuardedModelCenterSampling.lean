import FrozenDirichletCenterVariation
import GuardedModelCircleTail
import ModelCompleteRowBudget

open Filter Finset MeasureTheory OAI.Problem337
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch.FrozenFarey

private theorem shiftedFlat_eq_polynomial (B : ℕ) (u t : ℝ) :
    flatIntervalEnergy B (t-u) =
      ‖residualPolynomial (range B) (fun k => integerFourierPhase (k:ℤ) (-u)) t‖^2 := by
  unfold flatIntervalEnergy
  rw [residualPolynomial_eq_sum]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  unfold RealPhase.phase integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The same derivative budget holds for every translated flat interval. -/
theorem shiftedFlat_center_energy_le {M R B : ℕ} (hR : 0 < R) (hB : B ≤ R+1)
    (Z : Finset (ℕ × ℕ))
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    (E : Set ℝ) (hE : E ⊆ Set.Icc 0 1) (hCell : ∀ z ∈ Z, dirichletCell M z ⊆ E)
    {W : ℝ} (hW₀ : 0 ≤ W) (hW : ∀ z ∈ Z, 2/(((M:ℝ)+1)*z.1) ≤ W) (u : ℝ) :
    (∑ z ∈ Z, (2/(((M:ℝ)+1)*z.1))*flatIntervalEnergy B ((z.2:ℝ)/z.1-u)) ≤
      2*(∫ t in E, flatIntervalEnergy B (t-u)) + (2*W)*(4*Real.pi*R*B) := by
  have hI (k : ℕ) (hk : k ∈ range B) : k ≤ R := by
    have := mem_range.mp hk
    omega
  have hi := dirichlet_polynomial_center_energy_le hR Z hZ E hE hCell hW₀ hW
    (range B) (fun k => integerFourierPhase (k:ℤ) (-u)) hI
  simpa only [shiftedFlat_eq_polynomial, integerFourierPhase, Complex.norm_exp_ofReal_mul_I,
    one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using hi

/-- Sampling a whole nonnegative band charges its total rational model
weight only once in the derivative term. The set E need only contain the cells. -/
theorem pairModelBand_center_energy_le {M R B : ℕ} (hR : 0 < R) (hB : B ≤ R+1)
    (Z : Finset (ℕ × ℕ))
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    (E : Set ℝ) (hE : E ⊆ Set.Icc 0 1) (hCell : ∀ z ∈ Z, dirichletCell M z ⊆ E)
    {W : ℝ} (hW₀ : 0 ≤ W) (hW : ∀ z ∈ Z, 2/(((M:ℝ)+1)*z.1) ≤ W) (S Q : ℕ) :
    (∑ z ∈ Z, (2/(((M:ℝ)+1)*z.1))*pairModelBandEnergy B S Q ((z.2:ℝ)/z.1)) ≤
      2*(∫ t in E, pairModelBandEnergy B S Q t) +
        (2*W)*(4*Real.pi*R*B)*ramanujanModelWeightMass Q := by
  classical
  let c (s : ℕ) := ((μ s : ℝ)/(s.totient : ℝ))^2
  let X (z : ℕ×ℕ) := (z.2:ℝ)/z.1
  let w (z : ℕ×ℕ) := 2/(((M:ℝ)+1)*z.1)
  let F (s b : ℕ) (t : ℝ) := flatIntervalEnergy B (t-(b:ℝ)/s)
  let V := (2*W)*(4*Real.pi*R*B)
  have hF (s b : ℕ) : IntegrableOn (F s b) E volume :=
    ((flatIntervalEnergy_continuous B).comp (continuous_id.sub continuous_const)).integrableOn_Icc.mono_set hE
  have hInt : (∫ t in E, pairModelBandEnergy B S Q t) =
      ∑ s ∈ Ioc S Q, c s * ∑ b ∈ reducedNumerators s, ∫ t in E, F s b t := by
    change (∫ t in E, ∑ s ∈ Ioc S Q, c s * ∑ b ∈ reducedNumerators s, F s b t) = _
    rw [integral_finsetSum _ (fun s _ =>
      (integrable_finsetSum _ fun b _ => hF s b).const_mul (c s))]
    apply sum_congr rfl
    intro s _
    rw [integral_const_mul, integral_finsetSum _ (fun b _ => hF s b)]
  have hMass : (∑ s ∈ Ioc S Q, c s * (s.totient : ℝ)) ≤ ramanujanModelWeightMass Q := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro s hs
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hs
      exact mem_Icc.mpr ⟨by omega,hb⟩
    · intro s _ _
      exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  change (∑ z ∈ Z, w z * pairModelBandEnergy B S Q (X z)) ≤ _
  calc
    _ = ∑ s ∈ Ioc S Q, c s * ∑ b ∈ reducedNumerators s, ∑ z ∈ Z, w z * F s b (X z) := by
      change (∑ z ∈ Z, w z * ∑ s ∈ Ioc S Q, c s * ∑ b ∈ reducedNumerators s, F s b (X z)) = _
      have hExpand (z : ℕ×ℕ) (s : ℕ) :
          w z * (c s * ∑ b ∈ reducedNumerators s, F s b (X z)) =
            c s * ∑ b ∈ reducedNumerators s, w z * F s b (X z) := by
        rw [← mul_sum]
        ring
      have hRow (z : ℕ×ℕ) :
          w z * (∑ s ∈ Ioc S Q, c s * ∑ b ∈ reducedNumerators s, F s b (X z)) =
            ∑ s ∈ Ioc S Q, c s * ∑ b ∈ reducedNumerators s, w z * F s b (X z) := by
        rw [mul_sum]
        exact sum_congr rfl fun s _ => hExpand z s
      simp_rw [hRow]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← mul_sum, sum_comm]
    _ ≤ ∑ s ∈ Ioc S Q, c s * ∑ b ∈ reducedNumerators s, (2*(∫ t in E, F s b t)+V) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun b _ => shiftedFlat_center_energy_le hR hB Z hZ E hE hCell hW₀ hW _) (sq_nonneg _)
    _ = 2*(∫ t in E, pairModelBandEnergy B S Q t) +
        V*(∑ s ∈ Ioc S Q, c s * (s.totient:ℝ)) := by
      rw [hInt, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, reducedNumerators_card, ← mul_sum]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hMass (by dsimp [V]; positivity))

open ImprovedPacketTail (length packet)

private def modelHalfRegion (n : ℕ) : Set ℝ := {t | (length n:ℝ)/2-1 < packet (length n) t}

private theorem measurable_modelHalfRegion (n : ℕ) : MeasurableSet (modelHalfRegion n) := by
  apply (isOpen_lt continuous_const _).measurableSet
  unfold packet
  fun_prop

private theorem eventually_guarded_model_cells :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ sharpGuardedCenters n,
      (0 < z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1) ∧
      dirichletCell n z ⊆ Set.Icc 0 1 ∩ modelHalfRegion n := by
  classical
  filter_upwards [eventually_long_denominators_large,eventually_packet_cell_oscillation_le_one,
    eventually_ge_atTop (1:ℕ)] with n hLong hOsc hn
  rintro ⟨q,a⟩ hz
  obtain ⟨hq,ha⟩ := mem_sharpGuardedCenters.mp hz
  obtain ⟨hq₂,hqn,_⟩ := hLong q hq
  have hRed := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1)
  have haq := mem_range.mp hRed.1
  have hcop := hRed.2
  have ha₁ : 1 ≤ a := by
    by_contra! he
    have haz : a = 0 := by omega
    simp [haz] at hcop
    omega
  refine ⟨⟨by omega,hqn,ha₁,haq,hcop⟩,?_⟩
  intro t ht
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hnR : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hd : |t-(a:ℝ)/q| ≤ 1/(((n:ℝ)+1)*q) := ht
  have hqInv : 1/(((n:ℝ)+1)*q) ≤ 1/(q:ℝ) := by
    apply one_div_le_one_div_of_le hqR
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1 ≤ (n:ℝ)+1 by linarith only [hnR]) hqR.le
  have hLeft : 1/(q:ℝ) ≤ (a:ℝ)/q := div_le_div_of_nonneg_right (Nat.one_le_cast.mpr ha₁) hqR.le
  have hRight : (a:ℝ)/q+1/q ≤ 1 := by
    rw [← add_div,div_le_one hqR]
    exact_mod_cast Nat.succ_le_of_lt haq
  have hI := abs_le.mp (hd.trans hqInv)
  refine ⟨⟨by linarith only [hI.1,hLeft],by linarith only [hI.2,hRight]⟩,?_⟩
  have hCut : ⌊(n:ℝ)^(21/40:ℝ)⌋₊ < n+1 := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    calc _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
         _ = _ := Real.rpow_one _
  have hSmall : |t-(a:ℝ)/q| ≤ 1/((n+1:ℕ):ℝ) := by
    push_cast
    apply hd.trans (one_div_le_one_div_of_le (by positivity) _)
    exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (by omega))
  have hDiff := (abs_le.mp (hOsc (n+1) hCut t ((a:ℝ)/q) hSmall)).1
  have hHalf := (mem_filter.mp ha).2.1
  change (length n:ℝ)/2-1 < packet (length n) t
  linarith only [hDiff,hHalf]

/-- This is the positive band at the actual centers. Both the selected
family and the two denominator cutoffs can vary with n. -/
theorem eventually_guarded_model_center_band_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (Z : Finset (ℕ×ℕ)) (B S Q : ℕ),
      Z ⊆ sharpGuardedCenters n → B ≤ n+1 → 2^49 ≤ S → Q ≤ n →
      (∑ z ∈ Z, staticDirichletWidth n z.1 *
        pairModelBandEnergy B S Q ((z.2:ℝ)/z.1)) ≤
        2*(C*((n:ℝ)+1)*(S:ℝ)^(-(1/24000):ℝ)) +
          (4*(n:ℝ)^(-(7/4):ℝ))*(4*Real.pi*n*B)*ramanujanModelWeightMass Q := by
  classical
  obtain ⟨C,hC,hTail⟩ := pairModelCircleTail_le
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_guarded_model_cells,eventually_longCell_radius_le,
    eventually_ge_atTop (1:ℕ)] with n hCell hRadius hn
  intro Z B S Q hZ hB hS hQ
  let D := modelHalfRegion n
  let E := Set.Icc (0:ℝ) 1 ∩ D
  let w := D.indicator (fun _ : ℝ => (1:ℝ))
  have hW0 (t : ℝ) : 0 ≤ w t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hW1 (t : ℝ) : w t ≤ 1 := by
    by_cases ht : t ∈ D <;> simp [w,ht]
  have hPer : Function.Periodic w 1 := by
    intro t
    have he := packet_add_int (length n) t 1
    simp only [Int.cast_one] at he
    simp only [w,D,modelHalfRegion,Set.indicator,Set.mem_ofPred_eq,he]
  have hLow (t : ℝ) (ht : packet (length n) t ≤ (length n:ℝ)/2-2) : w t ≤ 0 := by
    have htD : t ∉ D := by
      change ¬ ((length n:ℝ)/2-1 < packet (length n) t)
      linarith
    simp [w,htD]
  have hi := hTail hS hQ hB w (measurable_const.indicator (measurable_modelHalfRegion n))
    hW0 hW1 hPer hLow
  have hIntegral : (∫ t in E, pairModelBandEnergy B S Q t) =
      ∫ t in (0:ℝ)..1, w t * pairModelBandEnergy B S Q t := by
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    change (∫ t in Set.Icc (0:ℝ) 1 ∩ D, _) = _
    rw [← setIntegral_indicator (measurable_modelHalfRegion n)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change D.indicator (pairModelBandEnergy B S Q) t = w t * pairModelBandEnergy B S Q t
    by_cases ht : t ∈ D <;> simp [w, ht]
  have hWidth (z : ℕ×ℕ) (hz : z ∈ Z) : 2/(((n:ℝ)+1)*z.1) ≤ 2*(n:ℝ)^(-(7/4):ℝ) := by
    have hr := hRadius z.1 (mem_sharpGuardedCenters.mp (hZ hz)).1
    simpa only [mul_one_div] using (mul_le_mul_of_nonneg_left hr (by norm_num : 0 ≤ (2:ℝ)))
  have hsamp := pairModelBand_center_energy_le (M:=n) (R:=n) (B:=B) hn hB Z
    (fun z hz => (hCell z (hZ hz)).1) E Set.inter_subset_left
    (fun z hz => (hCell z (hZ hz)).2) (by positivity) hWidth S Q
  rw [hIntegral] at hsamp
  change (∑ z ∈ Z, 2/(((n:ℝ)+1)*z.1)*_) ≤ _
  refine hsamp.trans ?_
  have h := mul_le_mul_of_nonneg_left hi (by norm_num : 0 ≤ (2:ℝ))
  linarith only [h]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.shiftedFlat_center_energy_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.pairModelBand_center_energy_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_guarded_model_center_band_le
