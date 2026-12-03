import StaticFrozenPeakLayers

open Filter Finset MeasureTheory
open scoped Topology

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

/-- The decay exponent obtained directly from the certified transfer rate. -/
noncomputable def sharpHalfPacketExponent : ℝ := 2601 / 20000

private noncomputable def packetDecay : ℝ := 3340081 / 4000000

set_option maxRecDepth 2048 in
private theorem packetDecay_mul_four_rpow_lt_one :
    packetDecay * (4 : ℝ) ^ sharpHalfPacketExponent < 1 := by
  let r := packetDecay
  let b := (4 : ℝ) ^ sharpHalfPacketExponent
  have h50 : r ^ 50 * (2 : ℝ) ^ 13 ≤ 249 / 250 := by
    norm_num [r, packetDecay]
  have h10 : (249 / 250 : ℝ) ^ 10 ≤ 961 / 1000 := by norm_num
  have h20 : (961 / 1000 : ℝ) ^ 20 * 2 < 1 := by norm_num
  have h200 : (249 / 250 : ℝ) ^ 200 * 2 < 1 := by
    rw [show (200 : ℕ) = 10 * 20 by decide, pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h10 20)
      (by norm_num)).trans_lt h20
  have hB : b ^ 50 = (2 : ℝ) ^ 13 * (2 : ℝ) ^ (1 / 200 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((2 : ℕ) : ℝ) * (sharpHalfPacketExponent * (50 : ℕ)) =
        (13 : ℕ) + (1 / 200 : ℝ) by norm_num [sharpHalfPacketExponent],
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  have hBlock : (r * b) ^ 50 = (r ^ 50 * (2 : ℝ) ^ 13) * (2 : ℝ) ^ (1 / 200 : ℝ) := by
    rw [mul_pow, hB, mul_assoc]
  have hRoot : ((2 : ℝ) ^ (1 / 200 : ℝ)) ^ 200 = 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show (1 / 200 : ℝ) * (200 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hZ : 0 ≤ r ^ 50 * (2 : ℝ) ^ 13 := by norm_num [r, packetDecay]
  have hMon := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZ h50 200) (by norm_num : 0 ≤ (2 : ℝ))
  have hPow : ((r * b) ^ 50) ^ 200 < 1 := by
    calc
      _ = (r ^ 50 * (2 : ℝ) ^ 13) ^ 200 * 2 := by
        rw [hBlock, mul_pow, hRoot]
      _ ≤ (249 / 250 : ℝ) ^ 200 * 2 := hMon
      _ < _ := h200
  by_contra! h
  have hLower : (1 : ℝ) ≤ (r * b) ^ 50 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 50
  have hFinal : (1 : ℝ) ≤ ((r * b) ^ 50) ^ 200 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hLower 200
  exact (not_lt_of_ge hFinal) hPow

private theorem packet_length_tendsto : Tendsto length atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (2 * k))] with n hn
  have hk : 2 * k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  unfold length
  omega

/-- For each fixed slack, the certified transfer bound absorbs any
constant at the exponent 2601/20000 in the original scale. -/
theorem eventually_relaxedHalfPacket_measure_sharp (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      volume.real (relaxedHalfPacketWindow (length n) s) ≤
        ε * (n : ℝ) ^ (-sharpHalfPacketExponent) := by
  let a := sharpHalfPacketExponent
  let b := (4 : ℝ) ^ a
  let C := 2 * Real.exp ((13 / 20 : ℝ) * s)
  have ha : 0 ≤ a := by norm_num [a, sharpHalfPacketExponent]
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hR : 0 ≤ packetDecay * b := mul_nonneg (by norm_num [packetDecay]) hb
  have hDecay := (tendsto_pow_atTop_nhds_zero_of_lt_one hR
    packetDecay_mul_four_rpow_lt_one).comp packet_length_tendsto
  have hLast := hDecay.const_mul (C * b)
  rw [mul_zero] at hLast
  filter_upwards [eventually_ge_atTop (4 : ℕ), hLast.eventually_lt_const hε] with n hn hSmall
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN : (n : ℝ) ^ a ≤ b * b ^ length n := by
    calc
      _ ≤ (4 * (4 : ℝ) ^ length n) ^ a :=
        Real.rpow_le_rpow hn0.le (packet_length_bounds hn).2 ha
      _ = _ := by
        dsimp only [b]
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm ((length n : ℕ) : ℝ),
          Real.rpow_mul_natCast (by norm_num)]
  have hBound :
      volume.real (relaxedHalfPacketWindow (length n) s) * (n : ℝ) ^ a ≤ ε := by
    have hMeasure : volume.real (relaxedHalfPacketWindow (length n) s) ≤
        C * packetDecay ^ length n := relaxedHalfPacket_measure_le (length n) s
    have hWeight : 0 ≤ C * packetDecay ^ length n :=
      mul_nonneg hC (pow_nonneg (by norm_num [packetDecay]) _)
    calc
      _ ≤ (C * packetDecay ^ length n) * (b * b ^ length n) :=
        mul_le_mul hMeasure hN (Real.rpow_nonneg hn0.le _) hWeight
      _ = (C * b) * (packetDecay * b) ^ length n := by rw [mul_pow]; ring
      _ ≤ ε := hSmall.le
  have hPos := Real.rpow_pos_of_pos hn0 a
  change _ ≤ ε * (n : ℝ) ^ (-a)
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ hPos).mpr hBound

/-- The same height cutoff pays the actual energy on any measurable
subregion of the relaxed half-height packet. -/
theorem eventually_relaxedHalfPacket_energy_below_sharp_height_le (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E →
      E ⊆ relaxedHalfPacketWindow (length n) s →
      (∀ t ∈ E, ‖frozenCubePrimeLogSeries n t‖ ^ 2 ≤
        (n : ℝ) ^ (1 + sharpHalfPacketExponent)) →
      (∫ t in E, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_relaxedHalfPacket_measure_sharp s hε]
    with n hn hMeasure
  intro E hE hSubset hSmall
  let W := relaxedHalfPacketWindow (length n) s
  let V (t : ℝ) := ‖frozenCubePrimeLogSeries n t‖ ^ 2
  let B := (n : ℝ) ^ (1 + sharpHalfPacketExponent)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hWI : W ⊆ Set.Ioc 0 1 := Set.inter_subset_left
  have hWfin : volume W < ⊤ := (measure_mono hWI).trans_lt measure_Ioc_lt_top
  have hC : IntegrableOn (fun _ : ℝ => B) W volume := integrableOn_const hWfin.ne
  have hV : Continuous V := by
    dsimp only [V]
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hInt : IntegrableOn V E volume :=
    (hV.intervalIntegrable 0 1).1.mono_set (hSubset.trans hWI)
  calc
    _ ≤ ∫ _t in E, B := setIntegral_mono_on hInt (hC.mono_set hSubset) hE hSmall
    _ ≤ ∫ _t in W, B := setIntegral_mono_set hC (Eventually.of_forall (fun _ => hB))
      (Eventually.of_forall hSubset)
    _ = volume.real W * B := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (ε * (n : ℝ) ^ (-sharpHalfPacketExponent)) * B :=
      mul_le_mul_of_nonneg_right hMeasure hB
    _ = _ := by
      dsimp only [B]
      rw [mul_assoc, ← Real.rpow_add hn0,
        show -sharpHalfPacketExponent + (1 + sharpHalfPacketExponent) = 1 by ring, Real.rpow_one]

private theorem sharpCell_interval {n : ℕ} (z : ℕ × ℕ) :
    dirichletCell n z = Set.Icc ((z.2 : ℝ) / z.1 - 1 / (((n : ℝ) + 1) * z.1))
      ((z.2 : ℝ) / z.1 + 1 / (((n : ℝ) + 1) * z.1)) := by
  ext t
  simp only [dirichletCell, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

private theorem sharpCell_integral_one {n : ℕ} (z : ℕ × ℕ) :
    (∫ _t in dirichletCell n z, (1 : ℝ)) = staticDirichletWidth n z.1 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, sharpCell_interval,
    Real.volume_real_Icc_of_le (by
      have hr : 0 ≤ 1 / (((n : ℝ) + 1) * z.1) := by positivity
      linarith only [hr])]
  unfold staticDirichletWidth
  ring

private theorem sharpCell_inside_Ioc {n q a : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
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
  rw [sharpCell_interval]
  intro t ht
  exact ⟨by linarith only [ht.1, hρ, hL], by linarith only [ht.2, hρ, hR]⟩

/-- The ordinary static selected cells inherit the sharper measure exponent. -/
theorem eventually_selectedCenters_total_width_sharp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ z ∈ selectedCenters n, staticDirichletWidth n z.1) ≤
        ε * (n : ℝ) ^ (-sharpHalfPacketExponent) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_long_denominators_large,
    eventually_packet_cell_oscillation_le_one,
    eventually_relaxedHalfPacket_measure_sharp 2 (half_pos hε)] with n hn hG hOsc hVol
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
    have hunit := sharpCell_inside_Ioc hn hq2 (mem_range.mp har) hcop (n := n)
    intro t ht
    have hdist : |t - (a : ℝ) / q| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      exact ht.trans (one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (by omega))))
    have hOsc' := hOsc (n + 1) hCut t ((a : ℝ) / q) hdist
    have hLeft := (neg_le_abs _).trans hOsc'
    refine ⟨hunit ht, ?_⟩
    change (length n : ℝ) / 2 - 2 < packet (length n) t
    have hHalf := htest.1
    linarith only [hHalf, hLeft]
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
      intro z hz
      rw [Set.inter_eq_right.mpr (hIn z hz), sharpCell_integral_one]
    _ ≤ 2 * ∫ _t in E, (1 : ℝ) := h
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact (mul_le_mul_of_nonneg_left hVol (by norm_num)).trans_eq (by ring)

/-- On any chosen static center subfamily below the sharper height, the
actual square energy has an arbitrarily small linear bound. -/
theorem eventually_static_center_energy_below_sharp_height_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ longDenominators n, A q ⊆ selectedNumerators n q) →
      (∀ q ∈ longDenominators n, ∀ a ∈ A q,
        ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2 ≤
          (n : ℝ) ^ (1 + sharpHalfPacketExponent)) →
      staticPrimitiveSelectedEnergy n (longDenominators n) A ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_selectedCenters_total_width_sharp hε]
    with n hn hWidth
  intro A hA hSmall
  let B := (n : ℝ) ^ (1 + sharpHalfPacketExponent)
  let w := staticDirichletWidth n
  let G := longDenominators n
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW (q : ℕ) : 0 ≤ w q := by dsimp [w,staticDirichletWidth]; positivity
  calc
    _ ≤ ∑ q ∈ G, w q * ∑ _a ∈ selectedNumerators n q, B := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (hW q)
      exact (sum_le_sum (hSmall q hq)).trans
        (sum_le_sum_of_subset_of_nonneg (hA q hq) (fun _ _ _ => hB))
    _ = (∑ z ∈ selectedCenters n, w z.1) * B := by
      rw [selectedCenters_sum]
      simp_rw [sum_mul, mul_sum]
      rfl
    _ ≤ (ε * (n : ℝ) ^ (-sharpHalfPacketExponent)) * B :=
      mul_le_mul_of_nonneg_right hWidth hB
    _ = _ := by
      dsimp only [B]
      rw [mul_assoc, ← Real.rpow_add hn0,
        show -sharpHalfPacketExponent + (1 + sharpHalfPacketExponent) = 1 by ring, Real.rpow_one]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_relaxedHalfPacket_measure_sharp
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_relaxedHalfPacket_energy_below_sharp_height_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_selectedCenters_total_width_sharp
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_static_center_energy_below_sharp_height_le
