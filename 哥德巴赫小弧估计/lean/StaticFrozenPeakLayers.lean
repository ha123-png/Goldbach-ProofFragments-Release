import FrozenStaticPrimePairTarget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

private theorem eventually_relaxedHalfPacket_slack_two_measure_le :
    ∀ᶠ n : ℕ in atTop,
      volume.real (relaxedHalfPacketWindow (length n) 2) ≤ (n : ℝ) ^ (-(3 / 25) : ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hT := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 200 by norm_num)).comp hNat
  have hGrowth := hT.eventually_ge_atTop (4 * Real.exp ((13 / 20 : ℝ) * 2))
  filter_upwards [eventually_ge_atTop (4 : ℕ), hGrowth] with n hn hGrow
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ (2 * Real.exp ((13 / 20 : ℝ) * 2)) * (3340081 / 4000000 : ℝ) ^ length n :=
      relaxedHalfPacket_measure_le (length n) 2
    _ ≤ (2 * Real.exp ((13 / 20 : ℝ) * 2)) * (2 * (n : ℝ) ^ (-(1 / 8) : ℝ)) :=
      mul_le_mul_of_nonneg_left (packet_rho_length_power_le hn) (by positivity)
    _ = (4 * Real.exp ((13 / 20 : ℝ) * 2)) * (n : ℝ) ^ (-(1 / 8) : ℝ) := by ring
    _ ≤ (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (-(1 / 8) : ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

private theorem staticCell_interval_for_width (n q a : ℕ) :
    dirichletCell n (q,a) = Set.Icc ((a : ℝ) / q - 1 / (((n : ℝ) + 1) * q))
      ((a : ℝ) / q + 1 / (((n : ℝ) + 1) * q)) := by
  ext t
  simp only [dirichletCell, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

private theorem staticCell_integral_one (n q a : ℕ) :
    (∫ _t in dirichletCell n (q,a), (1 : ℝ)) = staticDirichletWidth n q := by
  rw [setIntegral_const, smul_eq_mul, mul_one, staticCell_interval_for_width,
    Real.volume_real_Icc_of_le (by
      have hr : 0 ≤ 1 / (((n : ℝ) + 1) * q) := by positivity
      linarith only [hr])]
  unfold staticDirichletWidth
  ring

private theorem staticCell_inside_Ioc {n q a : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (ha : a < q) (hc : a.Coprime q) : dirichletCell n (q,a) ⊆ Set.Ioc 0 1 := by
  have ha₁ : 1 ≤ a := by
    by_contra! h
    have hz : a = 0 := by omega
    subst a
    simp at hc
    omega
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ : 1 / (((n : ℝ) + 1) * q) < 1 / (q : ℝ) :=
    one_div_lt_one_div_of_lt hqR (by nlinarith only [mul_pos hnR hqR])
  have hL : 1 / (q : ℝ) ≤ (a : ℝ) / q :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ha₁) hqR.le
  have hR : (a : ℝ) / q + 1 / (q : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hqR]
    exact_mod_cast Nat.succ_le_of_lt ha
  rw [staticCell_interval_for_width]
  intro t ht
  exact ⟨by linarith only [ht.1, hρ, hL], by linarith only [ht.2, hρ, hR]⟩

/-- The length of the selected exact cells, counted with their multiplicities,
is bounded by twice the relaxed packet volume. -/
theorem eventually_selectedCenters_total_width_le :
    ∀ᶠ n : ℕ in atTop,
      (∑ z ∈ selectedCenters n, staticDirichletWidth n z.1) ≤
        2 * (n : ℝ) ^ (-(3 / 25) : ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_long_denominators_large,
    eventually_packet_cell_oscillation_le_one, eventually_relaxedHalfPacket_slack_two_measure_le]
    with n hn hG hOsc hVol
  let E := relaxedHalfPacketWindow (length n) 2
  let Z := selectedCenters n
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hCut : ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ < n + 1 := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    calc
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
      _ = _ := Real.rpow_one _
  have hIn (z : ℕ × ℕ) (hz : z ∈ Z) : dirichletCell n z ⊆ E := by
    rcases z with ⟨q,a⟩
    obtain ⟨hq,ha⟩ := mem_selectedCenters.mp hz
    obtain ⟨har,htest⟩ := mem_filter.mp ha
    obtain ⟨har,hcop⟩ := mem_filter.mp har
    have hq2 := (hG q hq).1
    have hunit := staticCell_inside_Ioc hn hq2 (mem_range.mp har) hcop (n := n)
    intro t ht
    have hdist : |t - (a : ℝ) / q| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      exact ht.trans (one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (by omega))))
    have hOsc' := hOsc (n + 1) hCut t ((a : ℝ) / q) hdist
    have hLeft := (neg_le_abs _).trans hOsc'
    refine ⟨hunit ht, ?_⟩
    change (length n : ℝ) / 2 - 2 < packet (length n) t
    exact (show (length n : ℝ) / 2 - 2 < packet (length n) ((a : ℝ) / q) - 1 by
      have hh := htest.1
      linarith only [hh]).trans_le (by linarith only [hLeft])
  have hZ (z : ℕ × ℕ) (hz : z ∈ Z) :
      0 < z.1 ∧ z.1 ≤ n ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
    rcases z with ⟨q,a⟩
    obtain ⟨hq,ha⟩ := mem_selectedCenters.mp hz
    obtain ⟨har,hc⟩ := mem_filter.mp (mem_filter.mp ha).1
    obtain ⟨h₂,hnq,_⟩ := hG q hq
    exact ⟨by omega, hnq, (mem_range.mp har).le, hc⟩
  have hE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
    integrableOn_const ((measure_mono (show E ⊆ Set.Ioc 0 1 from Set.inter_subset_left)).trans_lt
      measure_Ioc_lt_top).ne
  have h := dirichletCell_energy_sum_le_two Z hZ E (fun _ => zero_le_one) hE
  calc
    _ = ∑ z ∈ Z, ∫ _t in E ∩ dirichletCell n z, (1 : ℝ) := by
      apply sum_congr rfl
      rintro ⟨q,a⟩ hz
      rw [Set.inter_eq_right.mpr (hIn (q,a) hz), staticCell_integral_one]
    _ ≤ 2 * ∫ _t in E, (1 : ℝ) := h
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left hVol (by norm_num)

/-- The deterministic selected centers at which the actual frozen spectrum
has energy above the supplied height. -/
noncomputable def staticHighPeakNumerators (n : ℕ) (B : ℝ) (q : ℕ) : Finset ℕ := by
  classical
  exact (selectedNumerators n q).filter (fun a => B < ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2)

private theorem staticHighPeakNumerators_subset (n : ℕ) (B : ℝ) (q : ℕ) :
    staticHighPeakNumerators n B q ⊆ selectedNumerators n q := by
  classical
  exact filter_subset ..

/-- Removing the centers with height at most B costs at most B times the
total length of the selected cells. -/
theorem eventually_staticSelectedEnergy_le_highPeak_add :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 0 ≤ B →
      staticPrimitiveSelectedEnergy n (longDenominators n) (selectedNumerators n) ≤
        staticPrimitiveSelectedEnergy n (longDenominators n) (staticHighPeakNumerators n B) +
          (2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * B := by
  classical
  filter_upwards [eventually_selectedCenters_total_width_le] with n hVol
  intro B hB
  let G := longDenominators n
  let A := selectedNumerators n
  let H := staticHighPeakNumerators n B
  let w := staticDirichletWidth n
  let V (q a : ℕ) := ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2
  have hWidth (q : ℕ) : 0 ≤ w q := by dsimp [w,staticDirichletWidth]; positivity
  have hRow (q : ℕ) : (∑ a ∈ A q, V q a) ≤ (∑ a ∈ H q, V q a) + ∑ _a ∈ A q, B := by
    calc
      _ ≤ ∑ a ∈ A q, ((if B < V q a then V q a else 0) + B) := by
        apply sum_le_sum
        intro a _
        by_cases ha : B < V q a
        · simpa only [ite_eq_left ha] using (le_add_of_nonneg_right hB : V q a ≤ V q a + B)
        · simpa only [ite_eq_right ha, zero_add] using le_of_not_gt ha
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; rfl
  have hCut := sum_le_sum (s := G) (fun q _ => mul_le_mul_of_nonneg_left (hRow q) (hWidth q))
  simp only [mul_add, sum_add_distrib, mul_sum] at hCut
  have hLen : (∑ q ∈ G, ∑ _a ∈ A q, w q * B) =
      (∑ z ∈ selectedCenters n, w z.1) * B := by
    rw [selectedCenters_sum]
    simp_rw [sum_mul]
    rfl
  rw [hLen] at hCut
  simp only [← mul_sum] at hCut
  exact hCut.trans (add_le_add_right (mul_le_mul_of_nonneg_right hVol hB) _)

/-- The strict high centers alone give a finite signed prime-pair input.
The removed layer has an explicit energy budget. -/
theorem eventually_mask_energy_le_highStatic_prime_pairs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 0 ≤ B →
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticPrimitiveSignedPrimePairs n (longDenominators n) (staticHighPeakNumerators n B) +
          (2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * B + ε * n / (1 + Real.log n) ^ 2 := by
  classical
  filter_upwards [eventually_mask_energy_le_static_selected (half_pos hε),
    eventually_staticSelectedEnergy_le_highPeak_add,
    eventually_long_staticPrimitiveSelectedEnergy_le_signedPairs_add (half_pos hε),
    eventually_selectedNumerators_density] with n hSel hHigh hPair hDensity
  intro B hB
  have hSubset (q : ℕ) := staticHighPeakNumerators_subset n B q
  have hRatio (q : ℕ) (hq : q ∈ longDenominators n) :
      staticPrimitiveRatio q (staticHighPeakNumerators n B q) ≤ (n : ℝ) ^ (-(7 / 100) : ℝ) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hSubset q))) (Nat.cast_nonneg _)).trans
      (hDensity q hq)
  have hPay := hPair (staticHighPeakNumerators n B)
    (fun q _ => (hSubset q).trans (filter_subset ..)) hRatio
  calc
    _ ≤ _ := hSel.trans (add_le_add_left (hHigh B hB) _)
    _ ≤ _ := add_le_add_left (add_le_add_left hPay _) _
    _ = _ := by ring

/-- Paying n/9216 leaves the center energy threshold n^(28/25)/18432. -/
theorem eventually_mask_energy_le_highStatic_prime_pairs_explicit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticPrimitiveSignedPrimePairs n (longDenominators n)
          (staticHighPeakNumerators n ((n : ℝ) ^ (28 / 25 : ℝ) / 18432)) +
          (n : ℝ) / 9216 + ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mask_energy_le_highStatic_prime_pairs hε]
    with n hn h
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) * ((n : ℝ) ^ (28 / 25 : ℝ) / 18432) =
        (n : ℝ) / 9216 := by
    calc
      _ = (2 / 18432) * ((n : ℝ) ^ (-(3 / 25) : ℝ) * (n : ℝ) ^ (28 / 25 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hnR]; norm_num; ring
  simpa only [hh] using h ((n : ℝ) ^ (28 / 25 : ℝ) / 18432) (by positivity)

theorem frozenTargetOfHighStaticPrimePairsExplicit {ε : ℝ} (hε : 0 < ε)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6 * k) →
      staticPrimitiveSignedPrimePairs n (longDenominators n)
        (staticHighPeakNumerators n ((n : ℝ) ^ (28 / 25 : ℝ) / 18432)) ≤
        (n : ℝ) / 3072 - ε * n / (1 + Real.log n) ^ 2) : leasedStatement := by
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_highStatic_prime_pairs_explicit hε, hRows]
    with n hEnergy hSigned
  intro he h6
  linarith only [hEnergy, hSigned he h6]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_selectedCenters_total_width_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_highStatic_prime_pairs_explicit
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfHighStaticPrimePairsExplicit

