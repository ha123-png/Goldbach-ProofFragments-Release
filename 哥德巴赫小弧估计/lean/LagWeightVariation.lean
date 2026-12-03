import LocalEvenLagError
import DyadicPairCommutatorBudget
import FejerCellLower

open Filter Finset MeasureTheory OAI.Problem337

namespace Goldbach.PrivateResearch

/-- The radius is measured in units of the even lag lattice. -/
noncomputable def localEvenLagRadius (n : ℕ) : ℤ :=
  (localLagPower n : ℤ) * ((localLagWidth n : ℤ) - 1)

theorem localEvenLagRadius_nonneg (n : ℕ) : 0 ≤ localEvenLagRadius n := by
  have h : 0 < localLagWidth n := Nat.ceil_pos.mpr (by unfold halfIntegerHeight; positivity)
  unfold localEvenLagRadius
  exact mul_nonneg (Int.natCast_nonneg _) (by omega)

private theorem localEvenLagRadius_le_log_power (n : ℕ) (hn : 1 ≤ n) :
    (localEvenLagRadius n : ℝ) ≤
      (16 * (1 + (Real.log 2)⁻¹)) * (1 + Real.log n)^11 := by
  let L := 1 + Real.log (n : ℝ)
  have hTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have hNat : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hReal : (2 : ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast hNat
    have h := Real.log_le_log (by positivity) hReal
    rw [Real.log_pow] at h
    exact (le_div_iff₀ hTwo).mpr h
  have hPower : (localLagPower n : ℝ) ≤ (1 + (Real.log 2)⁻¹) * L := by
    simp only [localLagPower, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.log n / Real.log 2 + 1 := add_le_add_left hLog 1
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        have hN := Real.log_natCast_nonneg n
        have hI := inv_nonneg.mpr hTwo.le
        dsimp only [L]
        nlinarith only [hN, hI]
  have hT : 0 < localLagWidth n := Nat.ceil_pos.mpr (by unfold halfIntegerHeight; positivity)
  have hR := localEvenLag_support_bound n
  simp only [Nat.cast_mul, Nat.cast_sub (Nat.succ_le_iff.mpr hT), Nat.cast_one, Nat.cast_ofNat] at hR
  have hpEq : (localLagPower n : ℝ) = (Nat.log 2 n : ℝ) + 1 := by simp [localLagPower]
  rw [← hpEq] at hR
  have hBound : (localEvenLagRadius n : ℝ) ≤ 16*(localLagPower n : ℝ)*L^10 := by
    simp only [localEvenLagRadius, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    change 2 * (localLagPower n : ℝ) * ((localLagWidth n : ℝ)-1) ≤
      32 * (localLagPower n : ℝ) * L^10 at hR
    linarith only [hR]
  exact hBound.trans (calc
    _ = 16 * (localLagPower n : ℝ) * L^10 := rfl
    _ ≤ 16 * ((1 + (Real.log 2)⁻¹) * L) * L^10 := by gcongr
    _ = _ := by ring)

theorem eventually_localEvenLagRadius_le_rpow {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, (localEvenLagRadius n : ℝ) ≤ (n : ℝ)^β := by
  let δ := β / 12
  let C := 16 * (1 + (Real.log 2)⁻¹)
  have hδ : 0 < δ := by positivity
  have hGrow := ((tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow,
    eventually_logScale_le_rpow hδ (by norm_num : (0 : ℝ) < 1)]
    with n hn hC hL
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change C ≤ (n : ℝ)^δ at hC
  rw [one_mul] at hL
  calc
    _ ≤ C * (1 + Real.log n)^11 := localEvenLagRadius_le_log_power n hn
    _ ≤ (n : ℝ)^δ * ((n : ℝ)^δ)^11 :=
      mul_le_mul hC (pow_le_pow_left₀ (by positivity) hL 11) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hnR.le, ← Real.rpow_add hnR]
      congr 1
      dsimp only [δ]
      norm_num
      ring

theorem shiftedFejerPowerSum_card_bound {M : ℕ} (hM : 0 < M)
    (J : Finset ℕ) (hJ : J ⊆ range M) (p : ℕ) :
    (J.card : ℝ) / M ≤ 2 * 4^p * ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J p t := by
  let f (j : ℕ) (t : ℝ) := normalizedFejer M (t - (j : ℝ)/M)^p
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hCont (j : ℕ) : Continuous (f j) := by
    unfold f normalizedFejer RealPhase.phase
    fun_prop
  have hOne (j : ℕ) (hj : j ∈ J) :
      (1 / 4 : ℝ)^p / (2*(M : ℝ)) ≤ ∫ t in (0 : ℝ)..1, f j t := by
    let a := (j : ℝ) / M
    let b := a + 1/(2*(M : ℝ))
    have hA : 0 ≤ a := by positivity
    have hB : a ≤ b := le_add_of_nonneg_right (by positivity)
    have hjR : (j : ℝ) + 1 ≤ M := by
      exact_mod_cast Nat.succ_le_iff.mpr (mem_range.mp (hJ hj))
    have hEnd : b ≤ 1 := by
      have h := (div_le_one hm).mpr (show (j : ℝ) + 1 ≤ M from hjR)
      have hStep : 1/(2*(M : ℝ)) ≤ 1/(M : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hm (by linarith only [hm])
      calc
        b ≤ a + 1/(M : ℝ) := add_le_add_right hStep a
        _ = ((j : ℝ) + 1)/M := by dsimp only [a]; rw [add_div]
        _ ≤ 1 := h
    have hQ (t : ℝ) (ht : t ∈ Set.Icc a b) : (1/4 : ℝ)^p ≤ f j t := by
      apply pow_le_pow_left₀ (by norm_num)
      apply normalizedFejer_ge_quarter hM
      change |t-a| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact sub_le_iff_le_add.mpr (by simpa [b, add_comm] using ht.2)
    calc
      _ = ∫ t in a..b, (1/4 : ℝ)^p := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [b]
        ring
      _ ≤ ∫ t in a..b, f j t := intervalIntegral.integral_mono_on hB
        intervalIntegrable_const ((hCont j).intervalIntegrable a b) hQ
      _ ≤ _ := intervalIntegral.integral_mono_interval hA hB hEnd
        (ae_of_all _ fun t => pow_nonneg (normalizedFejer_nonneg M _) p)
        ((hCont j).intervalIntegrable 0 1)
  have hSum : (J.card : ℝ) * ((1/4 : ℝ)^p / (2*(M : ℝ))) ≤
      ∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J p t := by
    unfold shiftedFejerPowerSum
    change _ ≤ ∫ t in (0 : ℝ)..1, ∑ j ∈ J, f j t
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => (hCont j).intervalIntegrable 0 1), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hOne
  let c : ℝ := (1/4 : ℝ)^p / 2
  have hQuarter : (0 : ℝ) < 1/4 := by norm_num
  have hQuarterPower : (0 : ℝ) < (1/4 : ℝ)^p := pow_pos hQuarter p
  have hTwo : (0 : ℝ) < 2 := by norm_num
  have hc : 0 < c := by
    dsimp only [c]
    exact div_pos hQuarterPower hTwo
  have hC : c * (2 * (4 : ℝ)^p) = 1 := by
    calc
      _ = (1/4 : ℝ)^p * (4 : ℝ)^p := by dsimp only [c]; ring
      _ = _ := by rw [← mul_pow]; norm_num
  have hIneq : c * ((J.card : ℝ) / M) ≤
      c * (2 * 4^p * (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J p t)) := calc
    _ = (J.card : ℝ) * ((1/4 : ℝ)^p / (2*(M : ℝ))) := by dsimp only [c]; ring
    _ ≤ _ := hSum
    _ = _ := by rw [← mul_assoc, hC, one_mul]
  exact le_of_mul_le_mul_left hIneq hc

/-- Two even-lattice shifts of the smoothing radius remain away from the
diagonal and inside the established range for the actual pair errors. -/
theorem eventually_localEvenLag_extended_shift_range :
    ∀ᶠ n : ℕ in atTop, ∀ a u v : ℤ, 2*a ∈ mediumEvenPrimeShifts n →
      |u - a| ≤ localEvenLagRadius n → |v| ≤ localEvenLagRadius n →
      2*(u-v) ≠ 0 ∧ ((2*(u-v) : ℤ).natAbs : ℝ) ≤ (n : ℝ)^(13/25 : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow (e : ℝ) (he : 0 < e) (C : ℝ) :=
    ((tendsto_rpow_atTop he).comp hNat).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_localEvenLagRadius_le_rpow (β := 1/20) (by norm_num),
    eventually_mediumEvenPrimeShifts_range,
    hGrow (1/100) (by norm_num) 128, hGrow (9/50) (by norm_num) 12]
    with n hn hR hRange hMeshGrow hCoreGrow a u v ha hu hv
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  change (128 : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) at hMeshGrow
  change (12 : ℝ) ≤ (n : ℝ)^(9/50 : ℝ) at hCoreGrow
  have hCore : 4 * (localEvenLagRadius n : ℝ) ≤ (n : ℝ)^(23/100 : ℝ)/3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    calc
      _ ≤ 12 * (n : ℝ)^(1/20 : ℝ) := by linarith only [hR]
      _ ≤ (n : ℝ)^(9/50 : ℝ) * (n : ℝ)^(1/20 : ℝ) :=
        mul_le_mul_of_nonneg_right hCoreGrow (by positivity)
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  have hBand : 64 * ((packetFejerMesh n : ℝ) - 1) ≤ (n : ℝ)^(13/25 : ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hFloor : (packetFejerMesh n : ℝ) - 1 ≤ (n : ℝ)^(51/100 : ℝ) := by
      simpa only [packetFejerMesh, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        (Nat.floor_le (Real.rpow_nonneg hn0.le (51/100 : ℝ)))
    calc
      _ ≤ 128 * (n : ℝ)^(51/100 : ℝ) := by linarith only [hFloor]
      _ ≤ (n : ℝ)^(1/100 : ℝ) * (n : ℝ)^(51/100 : ℝ) :=
        mul_le_mul_of_nonneg_right hMeshGrow (by positivity)
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  have hCoreBand : 4 * (localEvenLagRadius n : ℝ) ≤ (n : ℝ)^(13/25 : ℝ)/2 := by
    refine hCore.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le hnR (show (23/100 : ℝ) ≤ 13/25 by norm_num)
    linarith only [h, Real.rpow_nonneg hn0.le (13/25 : ℝ)]
  have hA := (hRange _ ha).2.1
  have hAbs : |2*(a : ℝ)| = ((2*a : ℤ).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_ofNat]
  have huR : |(u : ℝ)-a| ≤ (localEvenLagRadius n : ℝ) := by exact_mod_cast hu
  have hvR : |(v : ℝ)| ≤ (localEvenLagRadius n : ℝ) := by exact_mod_cast hv
  have hDiff : |2*((u : ℝ)-v) - 2*a| ≤ 4*(localEvenLagRadius n : ℝ) := by
    rw [show (2*((u : ℝ)-v) - 2*a) = 2*(((u : ℝ)-a)-v) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := (abs_sub ((u : ℝ)-a) (v : ℝ)).trans (add_le_add huR hvR)
    linarith only [h]
  have haZ : |2*a| ≤ 64*((packetFejerMesh n : ℤ)-1) :=
    abs_le.mpr (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1)
  have haR : |2*(a : ℝ)| ≤ 64*((packetFejerMesh n : ℝ)-1) := by exact_mod_cast haZ
  have hHigh := abs_sub_le (2*((u : ℝ)-v)) (2*(a : ℝ)) 0
  rw [sub_zero, sub_zero] at hHigh
  have hRe : ((2*(u-v) : ℤ).natAbs : ℝ) = |2*((u : ℝ)-v)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_sub]
  refine ⟨?_, ?_⟩
  · intro hz
    have hzR : 2*((u : ℝ)-v) = 0 := by exact_mod_cast hz
    rw [hzR, zero_sub, abs_neg, hAbs] at hDiff
    linarith only [hA, hCore, hDiff]
  · rw [hRe]
    linarith only [hHigh, hDiff, haR, hBand, hCoreBand]

/-- On the same selected grid, moving the even-lattice average from the
tapered errors to the bare errors costs arbitrarily little of n/(1+log n)^2. -/
theorem eventually_dyadicPair_local_weight_commutator_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (I : Finset ℤ) (k : ℕ)
      (phase : ℕ → ℤ → ℂ),
      J ⊆ range (packetFejerMesh n) →
      (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
        2 * (n : ℝ)^(-(3/25) : ℝ) →
      (∀ u ∈ I, ∃ a : ℤ, 2*a ∈ mediumEvenPrimeShifts n ∧ |u-a| ≤ localEvenLagRadius n) →
      (∀ j ∈ J, ∀ u ∈ I, ‖phase j u‖ ≤ 1) →
      let R := localEvenLagRadius n
      let T := localLagWidth n
      let p := localLagPower n
      let C := localWeightCommutator (dyadicPairLagWeight n)
        (fun u => rectangularDyadicPrimePairDeviation n (2*u) k)
        (Icc (-R) R) (centeredFejerPowerCoeff T p)
      |∑ j ∈ J, (∑ u ∈ I, C u * phase j u).re| ≤ ε * n / (1 + Real.log n)^2 := by
  generalize hQ : (4 : ℝ)^(64 : ℕ) = Q
  have hQ0 : 0 < Q := hQ ▸ (by positivity : 0 < (4 : ℝ)^(64 : ℕ))
  let D : ℝ := 192 * Q
  have hD0 : 0 < D := mul_pos (by norm_num : (0 : ℝ) < 192) hQ0
  have hExp : (19/20 : ℝ) < 1 := by norm_num
  have hPayEventually : ∀ᶠ n : ℕ in atTop,
      D*(n : ℝ)^(19/20 : ℝ) ≤ ε*n/(1 + Real.log n)^2 :=
    eventually_const_rpow_le_log_budget (K := D) (β := (19/20 : ℝ)) (ε := ε) hD0 hExp hε
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_packetBand_halfRadius_scale,
    eventually_localEvenLag_extended_shift_range,
    eventually_dyadicPairDeviation_le_on_extended_shifts,
    eventually_localEvenLagRadius_le_rpow (β := 1/20) (by norm_num),
    eventually_logScale_le_rpow (ε := 1/100) (a := 1) (by norm_num) (by norm_num),
    hPayEventually]
    with n hn hBand hRange hE hR hL hPay
  intro J I k phase hJ hMean hI hPhase R T p C
  let M := packetFejerMesh n
  let L := 1 + Real.log (n : ℝ)
  let K := 3 * (n : ℝ) * L^2
  have hT : 0 < T := Nat.ceil_pos.mpr (by unfold halfIntegerHeight; positivity)
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (packetFejerMesh_pos n)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR0 : 0 ≤ (R : ℝ) := by exact_mod_cast localEvenLagRadius_nonneg n
  have hBudget := finite_localWeightCommutator_grid_le (dyadicPairLagWeight n)
    (fun u => rectangularDyadicPrimePairDeviation n (2*u) k) I (Icc (-R) R) J
    (centeredFejerPowerCoeff T p) phase (V := 16/(M : ℝ)) (K := K) (R := (R : ℝ))
    (dyadicPairLagWeight_variation_le n hBand.1) (by positivity)
    (fun v _ => centeredFejerPowerCoeff_nonneg T p v) (centeredFejerPowerCoeff_sum hT p)
    (fun v hv => by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact_mod_cast abs_le.mpr (mem_Icc.mp hv))
    (by positivity) (fun u hu v hv => by
      obtain ⟨a, ha, hau⟩ := hI u hu
      have ⟨hNZ, hAbs⟩ := hRange a u v ha hau (abs_le.mpr (mem_Icc.mp hv))
      exact hE k _ hNZ hAbs) hPhase
  have hCard : (J.card : ℝ)/M ≤ 4 * Q * (n : ℝ)^(-(3/25) : ℝ) := calc
    _ ≤ 2 * Q * (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t) := by
      rw [← hQ]
      exact shiftedFejerPowerSum_card_bound (packetFejerMesh_pos n) J hJ 64
    _ ≤ (2 * Q) * (2 * (n : ℝ)^(-(3/25) : ℝ)) :=
      mul_le_mul_of_nonneg_left hMean (by positivity)
    _ = _ := by ring
  have hL2 : L^2 ≤ (n : ℝ)^(1/50 : ℝ) := by
    rw [one_mul] at hL
    calc
      _ ≤ ((n : ℝ)^(1/100 : ℝ))^2 := pow_le_pow_left₀ (by positivity) hL 2
      _ = _ := by rw [← Real.rpow_mul_natCast hnR.le]; norm_num
  have hProduct : (n : ℝ)^(1/50 : ℝ) * ((n : ℝ)^(1/20 : ℝ) * (n : ℝ)^(-(3/25) : ℝ)) =
      (n : ℝ)^(-(1/20) : ℝ) := by
    rw [← Real.rpow_add hnR, ← Real.rpow_add hnR]
    norm_num
  have hN : 0 ≤ 48 * (n : ℝ) := mul_nonneg (by norm_num) hnR.le
  have hNLog : 0 ≤ 48 * (n : ℝ) * (n : ℝ)^(1/50 : ℝ) :=
    mul_nonneg hN (Real.rpow_nonneg hnR.le _)
  have hNLogR : 0 ≤ 48 * (n : ℝ) * (n : ℝ)^(1/50 : ℝ) * (n : ℝ)^(1/20 : ℝ) :=
    mul_nonneg hNLog (Real.rpow_nonneg hnR.le _)
  have hCard0 : 0 ≤ (J.card : ℝ)/M := div_nonneg (Nat.cast_nonneg _) hm.le
  have hLStep := mul_le_mul_of_nonneg_left hL2 hN
  have hRStep := mul_le_mul hLStep hR hR0 hNLog
  calc
    _ ≤ (J.card : ℝ) * (K * (16/(M : ℝ)) * (R : ℝ)) := hBudget
    _ = 48 * n * L^2 * (R : ℝ) * ((J.card : ℝ)/M) := by dsimp only [K]; ring
    _ ≤ 48 * n * (n : ℝ)^(1/50 : ℝ) * (n : ℝ)^(1/20 : ℝ) *
          (4 * Q * (n : ℝ)^(-(3/25) : ℝ)) := mul_le_mul hRStep hCard hCard0 hNLogR
    _ = D * ((n : ℝ)^(1/50 : ℝ) * ((n : ℝ)^(1/20 : ℝ) * (n : ℝ)^(-(3/25) : ℝ)) * n) := by
      dsimp only [D]
      ring
    _ = D * (n : ℝ)^(19/20 : ℝ) := by
      rw [hProduct, ← Real.rpow_add_one hnR.ne']
      norm_num
    _ ≤ _ := hPay

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_localEvenLag_extended_shift_range
#print axioms Goldbach.PrivateResearch.eventually_dyadicPair_local_weight_commutator_le
