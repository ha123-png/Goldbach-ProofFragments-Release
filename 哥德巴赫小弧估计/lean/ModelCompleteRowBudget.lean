import GuardedRamanujanModel
import RationalGridIntervalSampling
import TightGuardedCofactor

open Filter Finset OAI.Problem337
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch.FrozenFarey

/-- Total mass of the model weights after all reduced numerators are counted. -/
noncomputable def ramanujanModelWeightMass (J : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 J, ((μ s : ℝ) / (s.totient : ℝ))^2 * (s.totient : ℝ)

theorem ramanujanModelWeightMass_nonneg (J : ℕ) :
    0 ≤ ramanujanModelWeightMass J :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem ramanujanModelWeightMass_le (J : ℕ) :
    ramanujanModelWeightMass J ≤ (1 + (Nat.log 2 J : ℝ)) * (1 + Real.log J) := by
  have hHarm : (∑ s ∈ Icc 1 J, (s : ℝ)⁻¹) ≤ 1 + Real.log J := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log J
  unfold ramanujanModelWeightMass
  calc
    _ ≤ ∑ s ∈ Icc 1 J, (1 + (Nat.log 2 J : ℝ)) * (s : ℝ)⁻¹ := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hs₁, hsJ⟩ := mem_Icc.mp hs
      have hs0 : 0 < s := zero_lt_one.trans_le hs₁
      have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs0.ne'
      have hφ : (s.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hs0).ne'
      have hμ : |(μ s : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
      have hSquare : (μ s : ℝ)^2 ≤ 1 := by
        rw [← sq_abs]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hμ 2
      have hLog : (Nat.log 2 s : ℝ) ≤ (Nat.log 2 J : ℝ) :=
        Nat.cast_le.mpr (Nat.log_mono_right hsJ)
      calc
        _ = ((μ s : ℝ)^2) * (s.totient : ℝ)⁻¹ := by
          field_simp [hφ]
        _ ≤ 1 * (s.totient : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hSquare (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ((s : ℝ) / (s.totient : ℝ)) * (s : ℝ)⁻¹ := by
          field_simp [hsR, hφ]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((totient_ratio_le_one_add_natLog hs0).trans (add_le_add le_rfl hLog))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (1 + (Nat.log 2 J : ℝ)) * ∑ s ∈ Icc 1 J, (s : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hHarm (by positivity)

theorem longDenominators_sum_inv_le {n : ℕ} (hn : 0 < n) :
    (∑ q ∈ longDenominators n, (q : ℝ)⁻¹) ≤ 1 + Real.log (enlargedCutoff n) := by
  classical
  let P := enlargedCutoff n
  let k := n / P
  have hP : 0 < P := by
    unfold P enlargedCutoff
    exact pow_pos (Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) (by simp)) _
  have hk : k ≤ n := Nat.div_le_self n P
  have hSmall : (Icc 1 n).filter (fun q => q ≤ k) = Icc 1 k := by
    ext q
    simp only [mem_filter, mem_Icc]
    omega
  have hLarge : (Icc 1 n).filter (fun q => ¬ q ≤ k) = longDenominators n := by
    ext q
    change q ∈ (Icc 1 n).filter (fun q => ¬ q ≤ k) ↔ q ∈ Ioc k n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨_, hqn⟩, hq⟩
      exact ⟨lt_of_not_ge hq, hqn⟩
    · rintro ⟨hkq, hqn⟩
      exact ⟨⟨Nat.succ_le_of_lt ((Nat.zero_le k).trans_lt hkq), hqn⟩, not_le_of_gt hkq⟩
  have hSplit := sum_filter_add_sum_filter_not (Icc 1 n) (fun q => q ≤ k)
    (fun q => (q : ℝ)⁻¹)
  rw [hSmall, hLarge] at hSplit
  have hSum : (harmonic k : ℝ) + (∑ q ∈ longDenominators n, (q : ℝ)⁻¹) =
      (harmonic n : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hSplit
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hProd : n < (k+1)*P := (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self k)
  have hCmp := Real.log_le_log hnR (Nat.cast_le.mpr hProd.le)
  rw [Nat.cast_mul, Real.log_mul (by positivity : ((k+1 : ℕ) : ℝ) ≠ 0)
      (Nat.cast_ne_zero.mpr hP.ne')] at hCmp
  change (∑ q ∈ longDenominators n, (q : ℝ)⁻¹) ≤ 1 + Real.log P
  linarith only [hSum, log_add_one_le_harmonic k, harmonic_le_one_add_log n, hCmp]

private theorem flatIntervalEnergy_reduced_row_le {q : ℕ} (hq : 0 < q) (B : ℕ) (β : ℝ) :
    (∑ a ∈ reducedNumerators q, flatIntervalEnergy B ((a : ℝ)/q + β)) ≤
      (q : ℝ) * (1 + (B : ℝ)/q) * (B : ℝ) := by
  have hPhase (t : ℝ) :
      residualPolynomial (range B) (fun _ => (1 : ℂ)) t =
        ∑ m ∈ range B, RealPhase.phase ((m : ℝ)*t) := by
    rw [residualPolynomial_eq_sum]
    simp only [one_mul, RealPhase.phase, mul_comm]
  have hSample := residualPolynomial_shifted_grid_interval_energy_le (H := B) hq
    (range B) (fun _ ha => ha) (fun _ => (1 : ℂ)) β
  simp only [hPhase, norm_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hSample
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hDiv : ((B/q : ℕ) : ℝ) ≤ (B : ℝ)/q :=
    (le_div_iff₀ hqR).mpr (by exact_mod_cast Nat.div_mul_le_self B q)
  calc
    _ ≤ ∑ a ∈ range q, flatIntervalEnergy B ((a : ℝ)/q+β) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (q : ℝ)*((B/q+1 : ℕ) : ℝ)*(B : ℝ) := by
      simpa only [flatIntervalEnergy, add_comm ((β : ℝ))] using hSample
    _ ≤ _ := by
      push_cast
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hDiv]) hqR.le) (Nat.cast_nonneg _)

theorem truncatedPairModelEnergy_reduced_row_le {q : ℕ} (hq : 0 < q)
    (B J : ℕ) (β : ℝ) :
    (∑ a ∈ reducedNumerators q, truncatedPairModelEnergy B J ((a : ℝ)/q+β)) ≤
      (q : ℝ) * (1+(B : ℝ)/q) * (B : ℝ) * ramanujanModelWeightMass J := by
  let R := (q : ℝ)*(1+(B : ℝ)/q)*(B : ℝ)
  let c (s : ℕ) := ((μ s : ℝ)/(s.totient : ℝ))^2
  calc
    _ = ∑ s ∈ Icc 1 J, c s * ∑ b ∈ reducedNumerators s, ∑ a ∈ reducedNumerators q,
        flatIntervalEnergy B ((a : ℝ)/q+(β-(b : ℝ)/s)) := by
      unfold truncatedPairModelEnergy
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← mul_sum, sum_comm]
      apply congrArg (fun z : ℝ => c s*z)
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      congr 1
      ring
    _ ≤ ∑ s ∈ Icc 1 J, c s * ∑ _b ∈ reducedNumerators s, R :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun _ _ => flatIntervalEnergy_reduced_row_le hq B _) (sq_nonneg _)
    _ = _ := by
      change _ = R * ramanujanModelWeightMass J
      unfold ramanujanModelWeightMass
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [sum_const, nsmul_eq_mul, reducedNumerators_card]
      unfold c
      ring

noncomputable def completeTruncatedPairModelEnergy (n B J : ℕ) (G : Finset ℕ) (β : ℝ) : ℝ :=
  ∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q,
    truncatedPairModelEnergy B J ((a : ℝ)/q+β)

theorem completeTruncatedPairModelEnergy_le {n B : ℕ} (hn : 0 < n) (hB : B ≤ n)
    (J : ℕ) {G : Finset ℕ} (hG : G ⊆ longDenominators n) (β : ℝ) :
    completeTruncatedPairModelEnergy n B J G β ≤
      2 * n * (2 + Real.log (enlargedCutoff n)) *
        ((1 + (Nat.log 2 J : ℝ)) * (1 + Real.log J)) := by
  let C := ramanujanModelWeightMass J
  have hC : 0 ≤ C := ramanujanModelWeightMass_nonneg J
  have hCard : (G.card : ℝ) ≤ n := by
    apply Nat.cast_le.mpr
    refine (card_le_card hG).trans ?_
    rw [longDenominators, Nat.card_Ioc]
    exact Nat.sub_le _ _
  have hInv : (∑ q ∈ G, (q : ℝ)⁻¹) ≤ 1 + Real.log (enlargedCutoff n) :=
    (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans
      (longDenominators_sum_inv_le hn)
  unfold completeTruncatedPairModelEnergy
  calc
    _ ≤ ∑ q ∈ G, (2 * (1 + (n : ℝ)*(q : ℝ)⁻¹)) * C := by
      apply sum_le_sum
      intro q hq
      have hq0 : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hG hq)).1
      have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq0
      have hn1 : 0 < (n : ℝ)+1 := by positivity
      have hw : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
      have hBR : (B : ℝ) ≤ n := Nat.cast_le.mpr hB
      refine (mul_le_mul_of_nonneg_left (truncatedPairModelEnergy_reduced_row_le hq0 B J β) hw).trans ?_
      have hScale : 2*(B : ℝ)/((n : ℝ)+1) ≤ 2 := (div_le_iff₀ hn1).mpr (by linarith only [hBR])
      calc
        _ = (2*(B : ℝ)/((n : ℝ)+1))*(1+(B : ℝ)*(q : ℝ)⁻¹)*C := by
          unfold staticDirichletWidth
          field_simp [hqR.ne', hn1.ne']
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hScale (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hBR (inv_nonneg.mpr hqR.le))) (by positivity) (by norm_num)) hC
    _ = 2 * ((G.card : ℝ) + (n : ℝ)*∑ q ∈ G, (q : ℝ)⁻¹) * C := by
      rw [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
    _ ≤ 2 * ((n : ℝ) + (n : ℝ)*(1+Real.log (enlargedCutoff n))) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hCard (mul_le_mul_of_nonneg_left hInv (Nat.cast_nonneg _))) (by norm_num)) hC
    _ = 2 * n * (2+Real.log (enlargedCutoff n))*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ramanujanModelWeightMass_le J)
      (by have := Real.log_natCast_nonneg (enlargedCutoff n); positivity)

private theorem completeTruncatedPairModelEnergy_pow_cut_le {n B J : ℕ} (hn : 0 < n)
    (hB : B ≤ n) (hJ : J ≤ n^16) {G : Finset ℕ} (hG : G ⊆ longDenominators n) (β : ℝ) :
    completeTruncatedPairModelEnergy n B J G β ≤
      6144 * n * (conductorLogScale n : ℝ)^3 := by
  let T := (conductorLogScale n : ℝ)
  let k := Nat.log 2 (n+2)
  have hT : 1 ≤ T := Nat.one_le_cast.mpr (by unfold conductorLogScale; omega)
  have hTk : (k : ℝ) ≤ T := by
    exact Nat.cast_le.mpr (show k ≤ conductorLogScale n from by unfold k conductorLogScale; omega)
  have hP : Real.log (enlargedCutoff n) ≤ 4*T := by
    change Real.log (((k^4 : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    exact (Real.log_le_self (Nat.cast_nonneg (α := ℝ) k)).trans hTk
  have hLog : Real.log (J : ℝ) ≤ 16*Real.log (n : ℝ) := by
    by_cases h0 : J = 0
    · simp only [h0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)
    · have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (Nat.cast_le.mpr hJ)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have hLogT : 1+Real.log (J : ℝ) ≤ 16*T := by
    have ht := conductorLogScale_log_le n
    change 1+Real.log (n : ℝ) ≤ T at ht
    linarith only [hLog, ht]
  have hNat : 1+(Nat.log 2 J : ℝ) ≤ 32*T := by
    have h := Real.natLog_le_logb J 2
    simp only [Real.logb, Nat.cast_ofNat] at h
    have hLower : (1/2 : ℝ) ≤ Real.log 2 := by
      linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)<2 by norm_num)]
    have hLogTwo : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hLower
    have hNum := (le_div_iff₀ hLogTwo).mp h
    have hNum' := mul_le_mul_of_nonneg_left hLower (Nat.cast_nonneg (α := ℝ) (Nat.log 2 J))
    linarith only [hLogT, hNum, hNum']
  calc
    _ ≤ 2 * n * (2 + Real.log (enlargedCutoff n)) *
        ((1 + (Nat.log 2 J : ℝ)) * (1 + Real.log J)) :=
      completeTruncatedPairModelEnergy_le hn hB J hG β
    _ ≤ 2 * n * (6*T) * ((32*T)*(16*T)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hP,hT]) (by positivity)) ?_
        (by positivity) (by positivity)
      apply mul_le_mul hNat hLogT <;> positivity
    _ = _ := by change 2*(n : ℝ)*(6*T)*((32*T)*(16*T)) = 6144*n*T^3; ring

private theorem eventually_conductorLogScale_pow4_le :
    ∀ᶠ n : ℕ in atTop, (conductorLogScale n : ℝ)^4 ≤ (n : ℝ)^(7/100 : ℝ) := by
  filter_upwards [GoldbachBeaumontParameters.eventually_mul_logScale_power_le_rpow
    ((3 : ℝ)^4) (by positivity) 4 (7/100) (by norm_num)] with n hScale
  have hLog : Nat.log 2 (n+2) ≤ GoldbachBeaumontParameters.logScale n := by
    change Nat.log 2 (n+2) ≤ Nat.log 2 (3*n+2)
    exact Nat.log_mono_right (by omega)
  have hLogPos := GoldbachBeaumontParameters.logScale_pos n
  have hT : (conductorLogScale n : ℝ) ≤ 3 * (GoldbachBeaumontParameters.logScale n : ℝ) := by
    exact_mod_cast (show conductorLogScale n ≤ 3 * GoldbachBeaumontParameters.logScale n by
      unfold conductorLogScale
      omega)
  calc
    _ ≤ (3 * (GoldbachBeaumontParameters.logScale n : ℝ))^4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hT _
    _ = (3 : ℝ)^4 * (GoldbachBeaumontParameters.logScale n : ℝ)^4 := mul_pow _ _ _
    _ ≤ _ := hScale

/-- Both the principal row mean and the short nonprincipal projection can
be paid on the full positive model, even with a polynomial cutoff. -/
theorem eventually_tight_model_corrections_abs_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : ℕ → Finset ℕ) (B J : ℕ),
      (∀ q ∈ regularLongDenominators n, A q ⊆ selectedNumerators n q) →
      B ≤ n → J ≤ n^16 →
      (∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        ∑ a ∈ reducedNumerators q, (staticPrimitiveRatio q (A q) +
          |staticLongShortConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
            q (A q) a|) * truncatedPairModelEnergy B J ((a : ℝ)/q)) ≤ ε*n := by
  classical
  let D : ℝ := 1 + tightGridConstant
  have hD : 0 < D := by unfold D tightGridConstant; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_selectedNumerators_density,
    eventually_tight_short_conductor_weight_le, eventually_conductorLogScale_pow4_le,
    conductorLogScale_tendsto.eventually_ge_atTop (6144*D/ε)] with n hn hDensity hShort hScale hGrow
  intro A B J hA hB hJ
  let T := (conductorLogScale n : ℝ)
  let G := regularLongDenominators n
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT : 0 < T := Nat.cast_pos.mpr (by unfold conductorLogScale; omega)
  have hδ : 0 ≤ D/T^4 := div_nonneg hD.le (by positivity)
  have hG : G ⊆ longDenominators n := filter_subset _ _
  have hSmall : (n : ℝ)^(-(7/100) : ℝ) ≤ 1/T^4 := by
    rw [Real.rpow_neg hn0.le, one_div]
    exact inv_anti₀ (pow_pos hT _) hScale
  have hWeight (q : ℕ) (hq : q ∈ G) (a : ℕ) :
      staticPrimitiveRatio q (A q) +
        |staticLongShortConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
          q (A q) a| ≤ D/T^4 := by
    have hLong := hG hq
    have hq0 : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hLong).1
    let _ : NeZero q := ⟨hq0.ne'⟩
    have hRho : staticPrimitiveRatio q (A q) ≤ (n : ℝ)^(-(7/100) : ℝ) := by
      unfold staticPrimitiveRatio
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hA q hq)))
        (Nat.cast_nonneg _)).trans (hDensity q hLong)
    have hCut := hShort q (mem_Ioc.mp hLong).2 (mem_filter.mp hq).2 (A q)
      (fun b hb => by
        have := (mem_filter.mp (hA q hq hb)).2.1
        linarith) a
    calc
      _ ≤ (1 : ℝ)/T^4 + tightGridConstant/T^4 := add_le_add (hRho.trans hSmall) hCut
      _ = D/T^4 := by unfold D; rw [add_div]
  have hEnergy := completeTruncatedPairModelEnergy_pow_cut_le
    (zero_lt_one.trans_le hn) hB hJ hG 0
  have hDistribute : (D/T^4)*completeTruncatedPairModelEnergy n B J G 0 =
      ∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q,
        (D/T^4)*truncatedPairModelEnergy B J ((a : ℝ)/q) := by
    unfold completeTruncatedPairModelEnergy
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    rw [mul_left_comm, mul_sum]
    simp only [add_zero]
  calc
    _ ≤ (D/T^4) * completeTruncatedPairModelEnergy n B J G 0 := by
      rw [hDistribute]
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (by unfold staticDirichletWidth; positivity)
      apply sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_right (hWeight q hq a) (by
        unfold truncatedPairModelEnergy
        exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ (D/T^4) * (6144 * n * T^3) := mul_le_mul_of_nonneg_left hEnergy hδ
    _ = (6144*D/T) * n := by field_simp [hT.ne']
    _ ≤ ε*n := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (div_le_iff₀ hT).mpr
      have hg := (div_le_iff₀ hε).mp hGrow
      exact hg.trans_eq (mul_comm _ _)

/-- Once the positive selected model mass is paid, the same budget also
controls the absolute high-conductor weights. -/
theorem eventually_tight_weighted_model_abs_le_of_selected
    (A : ℕ → ℕ → Finset ℕ) (B J : ℕ → ℕ)
    (hA : ∀ n q, q ∈ regularLongDenominators n → A n q ⊆ selectedNumerators n q)
    (hCutoffs : ∀ᶠ n : ℕ in atTop, B n ≤ n ∧ J n ≤ n^16)
    (hSelected : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        ∑ a ∈ A n q, truncatedPairModelEnergy (B n) (J n) ((a : ℝ)/q)) ≤ ε*n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        ∑ a ∈ reducedNumerators q,
          |staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
                q (A n q) a| * truncatedPairModelEnergy (B n) (J n) ((a : ℝ)/q)) ≤ ε*n := by
  classical
  filter_upwards [hSelected (ε/2) (half_pos hε), hCutoffs,
    eventually_tight_model_corrections_abs_le (half_pos hε)] with n hSelected hCutoffs hCorrection
  let S := A n
  let M (q a : ℕ) := truncatedPairModelEnergy (B n) (J n) ((a : ℝ)/q)
  let G := regularLongDenominators n
  let w := staticDirichletWidth n
  let short (q a : ℕ) := staticLongShortConductorWeight
    ((tightConductorRowCutoff (conductorLogScale n) q)^2) q (S q) a
  let R (q : ℕ) := staticPrimitiveRatio q (S q)
  have hCorrection := hCorrection S (B n) (J n) (hA n) hCutoffs.1 hCutoffs.2
  have hR (q : ℕ) : 0 ≤ R q := by unfold R staticPrimitiveRatio; positivity
  have hM (q a : ℕ) : 0 ≤ M q a := by
    unfold M truncatedPairModelEnergy
    exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hRows (q : ℕ) (hq : q ∈ G) :
      (∑ a ∈ reducedNumerators q,
        ((if a ∈ S q then (1 : ℝ) else 0) + (R q + |short q a|))*M q a) =
        (∑ a ∈ S q, M q a) + ∑ a ∈ reducedNumerators q, (R q + |short q a|)*M q a := by
    have hSub : S q ⊆ reducedNumerators q := (hA n q hq).trans (filter_subset _ _)
    have hFilter : (reducedNumerators q).filter (fun a => a ∈ S q) = S q := by
      ext a
      simp only [mem_filter]
      exact ⟨And.right, fun ha => ⟨hSub ha, ha⟩⟩
    calc
      _ = ∑ a ∈ reducedNumerators q,
          ((if a ∈ S q then (1 : ℝ) else 0)*M q a + (R q + |short q a|)*M q a) :=
        sum_congr rfl (fun _ _ => add_mul _ _ _)
      _ = _ := by
        simp only [sum_add_distrib, ite_mul, one_mul, zero_mul, ← sum_filter, hFilter]
  calc
    _ ≤ ∑ q ∈ G, w q * ∑ a ∈ reducedNumerators q,
        ((if a ∈ S q then (1 : ℝ) else 0) + (R q + |short q a|)) * M q a := by
      apply sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (by unfold staticDirichletWidth; positivity)
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_right _ (hM q a)
      unfold staticLongHighConductorWeight staticPrimitiveWeight
      change |(if a ∈ S q then (1 : ℝ) else 0) - R q - short q a| ≤ _
      have hIndicator : 0 ≤ (if a ∈ S q then (1 : ℝ) else 0) := by split <;> positivity
      exact (abs_sub _ _).trans ((add_le_add
        ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg hIndicator, abs_of_nonneg (hR q)]))
        le_rfl).trans_eq (by ring))
    _ = ∑ q ∈ G, w q * ((∑ a ∈ S q, M q a) +
        ∑ a ∈ reducedNumerators q, (R q + |short q a|)*M q a) :=
      sum_congr rfl (fun q hq => congrArg (fun x : ℝ => w q*x) (hRows q hq))
    _ = (∑ q ∈ G, w q * ∑ a ∈ S q, M q a) +
        (∑ q ∈ G, w q * ∑ a ∈ reducedNumerators q, (R q + |short q a|)*M q a) := by
      simp only [mul_add, sum_add_distrib]
    _ ≤ ε*n := by
      change (∑ q ∈ G, w q * ∑ a ∈ S q, M q a) ≤ (ε/2)*n at hSelected
      change (∑ q ∈ G, w q * ∑ a ∈ reducedNumerators q, (R q + |short q a|)*M q a) ≤
        (ε/2)*n at hCorrection
      linarith only [hSelected,hCorrection]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.ramanujanModelWeightMass_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.completeTruncatedPairModelEnergy_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_tight_model_corrections_abs_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_tight_weighted_model_abs_le_of_selected
