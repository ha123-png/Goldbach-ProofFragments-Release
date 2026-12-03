import FrozenDirichletCenterVariation
import LongDenominatorFareyReduction

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

noncomputable def staticDirichletWidth (n q : ℕ) : ℝ :=
  2 / (((n : ℝ) + 1) * q)

noncomputable def staticPrimitiveRatio (q : ℕ) (S : Finset ℕ) : ℝ :=
  (S.card : ℝ) / q.totient

noncomputable def staticPrimitiveWeight (q : ℕ) (S : Finset ℕ) (a : ℕ) : ℝ :=
  (if a ∈ S then 1 else 0) - staticPrimitiveRatio q S

noncomputable def staticPrimitiveSelectedEnergy (n : ℕ) (G : Finset ℕ)
    (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ A q,
    ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2

noncomputable def staticPrimitiveMeanEnergy (n : ℕ) (G : Finset ℕ)
    (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ G, staticDirichletWidth n q * (staticPrimitiveRatio q (A q) *
    ∑ a ∈ reducedNumerators q, ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2)

/-- The ordered retained prime-pair row at the rational center, with the
primitive mean and all doubled-zero lag classes removed. -/
noncomputable def staticPrimitiveSignedPrimePairRow (n q : ℕ) (S : Finset ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ (cubeRetainedPrimes n).filter
      (fun l : ℕ => 2 * ((p : ZMod q) - (l : ZMod q)) ≠ 0),
      ((Real.log p : ℂ) * (Real.log l : ℂ)) *
        signedPrimitiveLag (q := q) (reducedNumerators q)
          (staticPrimitiveWeight q S) ((p : ℤ) - l)).re

noncomputable def staticPrimitiveSignedPrimePairs (n : ℕ) (G : Finset ℕ)
    (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ G, staticDirichletWidth n q * staticPrimitiveSignedPrimePairRow n q (A q)

theorem staticPrimitivePair_lag_filter_iff (q p l : ℕ) :
    2 * ((p : ZMod q) - (l : ZMod q)) ≠ 0 ↔ ¬ (q : ℤ) ∣ 2 * ((p : ℤ) - l) := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (2 * ((p : ℤ) - l)) q
  push_cast at h
  exact not_congr h

private theorem filter_reducedNumerators_eq {q : ℕ} {S : Finset ℕ}
    (hS : S ⊆ reducedNumerators q) :
    (reducedNumerators q).filter (fun a => a ∈ S) = S := by
  ext a
  simp only [mem_filter]
  exact ⟨And.right, fun ha => ⟨hS ha, ha⟩⟩

theorem staticPrimitiveWeight_sum {q : ℕ} (hq : 0 < q) {S : Finset ℕ}
    (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, staticPrimitiveWeight q S a) = 0 := by
  have hφ : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  unfold staticPrimitiveWeight
  rw [sum_sub_distrib, ← sum_filter, filter_reducedNumerators_eq hS,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, reducedNumerators_card]
  rw [staticPrimitiveRatio, mul_comm (q.totient : ℝ), div_mul_cancel₀ _ hφ, sub_self]

theorem staticPrimitiveSignedPrimePairRow_eq {n q : ℕ} (hq : 0 < q)
    {S : Finset ℕ} (hS : S ⊆ reducedNumerators q) :
    staticPrimitiveSignedPrimePairRow n q S =
      ∑ a ∈ reducedNumerators q, staticPrimitiveWeight q S a *
        ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have h := frozen_primitive_covariance_eq_retained_prime_pairs (q := q)
    (reducedNumerators q) (fun a ha => (mem_filter.mp ha).2) _
    (staticPrimitiveWeight_sum hq hS) n 0
  unfold staticPrimitiveSignedPrimePairRow
  rw [dite_eq_right hq.ne']
  have hPhase (k : ℤ) : integerFourierPhase k 0 = 1 := by simp [integerFourierPhase]
  simpa only [add_zero, hPhase, mul_one] using h.symm

theorem staticPrimitiveSignedPrimePairs_eq_covariance {n : ℕ} (G : Finset ℕ)
    (A : ℕ → Finset ℕ) (hG : ∀ q ∈ G, 0 < q)
    (hA : ∀ q ∈ G, A q ⊆ reducedNumerators q) :
    staticPrimitiveSignedPrimePairs n G A =
      ∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q,
        staticPrimitiveWeight q (A q) a *
          ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 := by
  apply sum_congr rfl
  intro q hq
  rw [staticPrimitiveSignedPrimePairRow_eq (hG q hq) (hA q hq)]

theorem staticPrimitiveSelectedEnergy_eq_signedPairs_add_mean {n : ℕ} (G : Finset ℕ)
    (A : ℕ → Finset ℕ) (hG : ∀ q ∈ G, 0 < q)
    (hA : ∀ q ∈ G, A q ⊆ reducedNumerators q) :
    staticPrimitiveSelectedEnergy n G A =
      staticPrimitiveSignedPrimePairs n G A + staticPrimitiveMeanEnergy n G A := by
  rw [staticPrimitiveSignedPrimePairs_eq_covariance G A hG hA]
  unfold staticPrimitiveSelectedEnergy staticPrimitiveMeanEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← mul_add]
  congr 1
  simp_rw [staticPrimitiveWeight, sub_mul, ite_mul, one_mul, zero_mul]
  rw [sum_sub_distrib, ← sum_filter, filter_reducedNumerators_eq (hA q hq),
    ← mul_sum, sub_add_cancel]

private theorem staticEnergy_cont (n : ℕ) :
    Continuous (fun t => ‖frozenCubePrimeLogSeries n t‖ ^ 2) := by
  simp_rw [frozenCubePrimeLogSeries_eq_sum]
  unfold primeSeriesPhase
  fun_prop

private theorem staticCell_interval (n q a : ℕ) :
    dirichletCell n (q,a) = Set.Icc ((a : ℝ)/q - 1/(((n : ℝ)+1)*q))
      ((a : ℝ)/q + 1/(((n : ℝ)+1)*q)) := by
  ext t
  simp only [dirichletCell, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

private theorem staticCell_volume {n q a : ℕ} :
    volume.real (dirichletCell n (q,a)) = staticDirichletWidth n q := by
  rw [staticCell_interval, Real.volume_real_Icc_of_le (by
    have hr : 0 ≤ 1 / (((n : ℝ)+1)*q) := by positivity
    linarith only [hr])]
  unfold staticDirichletWidth
  ring

/-- Integrating the center error controls the difference between the
true cell integral and the length times the center value. -/
theorem dirichletCell_centerEnergy_error_le (n q a : ℕ) :
    |(∫ t in dirichletCell n (q,a), ‖frozenCubePrimeLogSeries n t‖ ^ 2) -
      staticDirichletWidth n q * ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2| ≤
    ∫ t in dirichletCell n (q,a),
      |‖frozenCubePrimeLogSeries n t‖ ^ 2 -
        ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2| := by
  let V (t : ℝ) := ‖frozenCubePrimeLogSeries n t‖ ^ 2
  let v : ℝ := V ((a : ℝ) / q)
  let E := dirichletCell n (q,a)
  have hV : IntegrableOn V E volume := by
    dsimp only [E]
    rw [staticCell_interval]
    exact (staticEnergy_cont n).continuousOn.integrableOn_Icc
  have hc : IntegrableOn (fun _ : ℝ => v) E volume := by
    dsimp only [E]
    rw [staticCell_interval]
    exact integrableOn_const measure_Icc_lt_top.ne
  have hC : (∫ _t in E, v) = staticDirichletWidth n q * v := by
    rw [setIntegral_const, smul_eq_mul, staticCell_volume]
  change |(∫ t in E, V t) - staticDirichletWidth n q * v| ≤ ∫ t in E, |V t - v|
  rw [← hC, ← integral_sub hV hc]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := volume.restrict E) (fun t => V t - v))

theorem dirichletCell_centerEnergy_le_integrals (n q a : ℕ) :
    staticDirichletWidth n q * ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 ≤
      (∫ t in dirichletCell n (q,a), ‖frozenCubePrimeLogSeries n t‖ ^ 2) +
      ∫ t in dirichletCell n (q,a),
        |‖frozenCubePrimeLogSeries n t‖ ^ 2 -
          ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2| := by
  linarith only [(abs_le.mp (dirichletCell_centerEnergy_error_le n q a)).1]

theorem dirichletCell_integralEnergy_le_center_add_variation (n q a : ℕ) :
    (∫ t in dirichletCell n (q,a), ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
      staticDirichletWidth n q * ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 +
      ∫ t in dirichletCell n (q,a),
        |‖frozenCubePrimeLogSeries n t‖ ^ 2 -
          ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2| := by
  linarith only [(abs_le.mp (dirichletCell_centerEnergy_error_le n q a)).2]

private theorem staticCell_inside_unit {n q a : ℕ} (hq : 2 ≤ q) (ha : a < q)
    (hc : a.Coprime q) : dirichletCell n (q,a) ⊆ Set.Icc 0 1 := by
  have ha₁ : 1 ≤ a := by
    by_contra! h
    have hz : a = 0 := by omega
    subst a
    simp at hc
    omega
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ : 1 / (((n : ℝ) + 1) * q) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le hqR (by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ (n : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg n)) hqR.le))
  have hL : 1 / (q : ℝ) ≤ (a : ℝ) / q :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ha₁) hqR.le
  have hR : (a : ℝ) / q + 1 / (q : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hqR]
    exact_mod_cast Nat.succ_le_of_lt ha
  rw [staticCell_interval]
  intro t ht
  exact ⟨by linarith only [ht.1, hρ, hL], by linarith only [ht.2, hρ, hR]⟩

private theorem staticCompleteRows_sum (G : Finset ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ z ∈ completeReducedRows G, F z = ∑ q ∈ G, ∑ a ∈ reducedNumerators q, F (q,a) := by
  unfold completeReducedRows
  rw [sum_biUnion (fun q _ r _ hqr => by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨a,_,hqa⟩ := mem_image.mp hz
    obtain ⟨b,_,hrb⟩ := mem_image.mp hz'
    exact hqr (congrArg Prod.fst (hqa.trans hrb.symm)))]
  apply sum_congr rfl
  intro q _
  exact sum_image (fun a _ b _ h => congrArg Prod.snd h)

private theorem staticCompleteRows_integral_le {n : ℕ} (G : Finset ℕ)
    (hG : ∀ q ∈ G, 2 ≤ q ∧ q ≤ n) :
    (∑ z ∈ completeReducedRows G, ∫ t in dirichletCell n z,
      ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
        2 * (Real.log 4 * n * Real.log n) := by
  let E := Set.Icc (0 : ℝ) 1
  let V (t : ℝ) := ‖frozenCubePrimeLogSeries n t‖ ^ 2
  have hIn (z : ℕ × ℕ) (hz : z ∈ completeReducedRows G) : dirichletCell n z ⊆ E := by
    rcases z with ⟨q,a⟩
    obtain ⟨hq,ha,hc⟩ := mem_completeReducedRows.mp hz
    exact staticCell_inside_unit (hG q hq).1 ha hc
  have hZ (z : ℕ × ℕ) (hz : z ∈ completeReducedRows G) :
      0 < z.1 ∧ z.1 ≤ n ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
    rcases z with ⟨q,a⟩
    obtain ⟨hq,ha,hc⟩ := mem_completeReducedRows.mp hz
    obtain ⟨h₂,hn⟩ := hG q hq
    exact ⟨by omega, hn, ha.le, hc⟩
  have h := dirichletCell_energy_sum_le_two (completeReducedRows G) hZ E
    (fun t => sq_nonneg _) (staticEnergy_cont n).continuousOn.integrableOn_Icc
  calc
    _ = ∑ z ∈ completeReducedRows G, ∫ t in E ∩ dirichletCell n z, V t :=
      sum_congr rfl (fun z hz => by rw [Set.inter_eq_right.mpr (hIn z hz)])
    _ ≤ 2 * ∫ t in E, V t := h
    _ ≤ _ := by
      dsimp only [E,V]
      rw [integral_Icc_eq_integral_Ioc]
      exact mul_le_mul_of_nonneg_left (frozenCubePrimeLogSeries_energy_chebyshev n) (by norm_num)

theorem eventually_staticCompleteCenterEnergy_le :
    ∀ᶠ n : ℕ in atTop,
      let P := (Nat.log 2 (n + 2)) ^ 4
      ∀ G : Finset ℕ, (∀ q ∈ G, 2 ≤ q ∧ n / P < q ∧ q ≤ n) →
        staticPrimitiveSelectedEnergy n G reducedNumerators ≤
          (2 * Real.log 4 + 1) * n * (1 + Real.log n) := by
  filter_upwards [eventually_frozen_large_dirichlet_centers_variation_le zero_lt_one]
    with n hVar
  intro P G hG
  let L := 1 + Real.log (n : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have hOne : (n : ℝ) / L ^ 2 ≤ n * L := by
    calc
      _ ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg n) one_pos (one_le_pow₀ hL)
      _ = (n : ℝ) := div_one _
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg n) hL
  have hVar' := hVar (completeReducedRows G) (by
    rintro ⟨q,a⟩ hz
    obtain ⟨hq,ha,hc⟩ := mem_completeReducedRows.mp hz
    exact ⟨(hG q hq).2.1, (hG q hq).2.2, ha.le, hc⟩)
  have hInt := staticCompleteRows_integral_le G (fun q hq => ⟨(hG q hq).1,(hG q hq).2.2⟩)
  unfold staticPrimitiveSelectedEnergy
  simp_rw [mul_sum]
  rw [← staticCompleteRows_sum G (fun z => staticDirichletWidth n z.1 *
    ‖frozenCubePrimeLogSeries n ((z.2 : ℝ) / z.1)‖ ^ 2)]
  calc
    _ ≤ ∑ z ∈ completeReducedRows G,
        ((∫ t in dirichletCell n z, ‖frozenCubePrimeLogSeries n t‖ ^ 2) +
        ∫ t in dirichletCell n z,
          |‖frozenCubePrimeLogSeries n t‖ ^ 2 -
            ‖frozenCubePrimeLogSeries n ((z.2 : ℝ) / z.1)‖ ^ 2|) :=
      sum_le_sum (fun z _ => dirichletCell_centerEnergy_le_integrals n z.1 z.2)
    _ ≤ 2 * (Real.log 4 * n * Real.log n) + (n : ℝ) / L ^ 2 := by
      rw [sum_add_distrib]
      exact add_le_add hInt (by simpa only [one_mul] using hVar')
    _ ≤ _ := by
      have hLog : Real.log n ≤ L := le_add_of_nonneg_left zero_le_one
      have hMass := mul_le_mul_of_nonneg_left hLog
        (show 0 ≤ 2 * Real.log 4 * (n : ℝ) by positivity)
      change _ ≤ (2 * Real.log 4 + 1) * n * L
      linarith only [hMass, hOne]

/-- The complete primitive-row average costs arbitrarily little on the
log-squared scale when the chosen numerator family has power-saving density. -/
theorem eventually_staticPrimitiveMeanEnergy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let P := (Nat.log 2 (n + 2)) ^ 4
      ∀ (G : Finset ℕ) (A : ℕ → Finset ℕ),
        (∀ q ∈ G, 2 ≤ q ∧ n / P < q ∧ q ≤ n) →
        (∀ q ∈ G, staticPrimitiveRatio q (A q) ≤ (n : ℝ) ^ (-(7 / 100) : ℝ)) →
        staticPrimitiveMeanEnergy n G A ≤ ε * (n : ℝ) / (1 + Real.log n) ^ 2 := by
  let C : ℝ := 2 * Real.log 4 + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_staticCompleteCenterEnergy_le,
    eventually_logScale_le_rpow (ε := 1 / 100) (a := 1) (by norm_num) zero_lt_one,
    eventually_const_rpow_le_log_budget (K := C) (β := 94 / 100) hC (by norm_num) hε]
    with n hn hCenter hLog hPay
  intro P G A hG hA
  let L := 1 + Real.log (n : ℝ)
  let δ := (n : ℝ) ^ (-(7 / 100) : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hL : L ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by simpa only [one_mul] using hLog
  have hBase : staticPrimitiveMeanEnergy n G A ≤
      δ * staticPrimitiveSelectedEnergy n G reducedNumerators := by
    unfold staticPrimitiveMeanEnergy staticPrimitiveSelectedEnergy
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA q hq)
      (sum_nonneg (fun a _ => sq_nonneg _))) (by unfold staticDirichletWidth; positivity)
  calc
    _ ≤ δ * staticPrimitiveSelectedEnergy n G reducedNumerators := hBase
    _ ≤ δ * (C * n * L) := mul_le_mul_of_nonneg_left (hCenter G hG) hδ
    _ ≤ δ * (C * n * (n : ℝ) ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity)) hδ
    _ = C * (n : ℝ) ^ (94 / 100 : ℝ) := by
      calc
        _ = C * ((n : ℝ) ^ (-(7 / 100) : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
            (n : ℝ) ^ (1 : ℝ)) := by dsimp only [δ]; rw [Real.rpow_one]; ring
        _ = C * (n : ℝ) ^ (-(7 / 100) + 1 / 100 + 1 : ℝ) := by
          rw [Real.rpow_add hnR, Real.rpow_add hnR]
        _ = _ := by norm_num
    _ ≤ _ := hPay

/-- The selected static center energy is controlled by a finite signed
retained-prime pair sum and the complete-row mean budget. -/
theorem eventually_staticPrimitiveSelectedEnergy_le_signedPairs_add {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let P := (Nat.log 2 (n + 2)) ^ 4
      ∀ (G : Finset ℕ) (A : ℕ → Finset ℕ),
        (∀ q ∈ G, 2 ≤ q ∧ n / P < q ∧ q ≤ n) →
        (∀ q ∈ G, A q ⊆ reducedNumerators q) →
        (∀ q ∈ G, staticPrimitiveRatio q (A q) ≤ (n : ℝ) ^ (-(7 / 100) : ℝ)) →
        staticPrimitiveSelectedEnergy n G A ≤ staticPrimitiveSignedPrimePairs n G A +
          ε * (n : ℝ) / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_staticPrimitiveMeanEnergy_le hε] with n hMean
  intro P G A hG hA hρ
  rw [staticPrimitiveSelectedEnergy_eq_signedPairs_add_mean G A
    (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2) (hG q hq).1) hA]
  exact add_le_add_right (hMean G A hG hρ) _

namespace FrozenFarey

theorem eventually_long_staticPrimitiveMeanEnergy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ longDenominators n, staticPrimitiveRatio q (A q) ≤ (n : ℝ) ^ (-(7 / 100) : ℝ)) →
      staticPrimitiveMeanEnergy n (longDenominators n) A ≤
        ε * (n : ℝ) / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_long_denominators_large, eventually_staticPrimitiveMeanEnergy_le hε]
    with n hLong hMean
  intro A hA
  exact hMean (longDenominators n) A
    (fun q hq => ⟨(hLong q hq).1, (mem_Ioc.mp hq).1, (hLong q hq).2.1⟩) hA

theorem eventually_long_staticPrimitiveSelectedEnergy_le_signedPairs_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ longDenominators n, A q ⊆ reducedNumerators q) →
      (∀ q ∈ longDenominators n, staticPrimitiveRatio q (A q) ≤ (n : ℝ) ^ (-(7 / 100) : ℝ)) →
      staticPrimitiveSelectedEnergy n (longDenominators n) A ≤
        staticPrimitiveSignedPrimePairs n (longDenominators n) A +
          ε * (n : ℝ) / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_long_denominators_large,
    eventually_staticPrimitiveSelectedEnergy_le_signedPairs_add hε] with n hLong hBudget
  intro A hA hρ
  exact hBudget (longDenominators n) A
    (fun q hq => ⟨(hLong q hq).1, (mem_Ioc.mp hq).1, (hLong q hq).2.1⟩) hA hρ

end FrozenFarey

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.staticPrimitiveSignedPrimePairs_eq_covariance
#print axioms Goldbach.PrivateResearch.eventually_staticPrimitiveMeanEnergy_le
#print axioms Goldbach.PrivateResearch.eventually_staticPrimitiveSelectedEnergy_le_signedPairs_add
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_long_staticPrimitiveSelectedEnergy_le_signedPairs_add

