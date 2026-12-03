import GuardedLateDirichletPrefix
import GuardedLatePrimeHighest
import UnconditionalHighestPrimePeaks
import FrozenDyadicShallowSplit
import PacketSamplingScale
import FrozenOrbitArcBudgetCore
import GuardedTraceHighestTransfer

open Filter Finset MeasureTheory
open scoped Interval Topology

namespace Goldbach.PrivateResearch

open GoldbachGRHArcs GoldbachBeaumontParameters BeaumontLowScales
open ImprovedPacketTail (length)
open UnconditionalSmallDenominatorTail

private theorem eventually_late_model_auxiliaryCutoff :
    ∀ᶠ n : ℕ in atTop, 0 < length n - shallowPacketDepth n ∧
      denominatorCutoff n ≤ 2 ^ (2 * (length n - shallowPacketDepth n)) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_shallowPacketDepth_le,
    eventual_dirichletPrefix_parameters,
    eventually_mul_logScale_power_le_rpow 256 (by norm_num) 1080 1 (by norm_num)]
    with n hn hj hParam hPower
  obtain ⟨_, hQ, hQP, _, _, _, _, _, hL, _, _⟩ := hParam
  let k := length n
  let j := shallowPacketDepth n
  let s := k - j
  let N : ℕ := 2 ^ (2 * s)
  let g : ℝ := logScale n
  let L := 1 + Real.log (n : ℝ)
  have hL₀ : 0 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hd : (2 : ℝ) ^ j ≤ 8 * g ^ (40 : ℕ) := calc
    _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    _ ≤ 8 * L ^ (40 : ℕ) := (shallowPacketDepth_bounds n).2.2
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hL _) (by norm_num)
  have hCutoff : (denominatorCutoff n : ℝ) = g ^ (1000 : ℕ) := by
    simp only [denominatorCutoff, Nat.cast_pow, g]
  have hBudget : (4 * ((2 : ℝ) ^ j) ^ 2) * (denominatorCutoff n : ℝ) ≤ n := by
    calc
      _ ≤ (4 * (8 * g ^ (40 : ℕ)) ^ 2) * g ^ (1000 : ℕ) := by
        rw [hCutoff]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by norm_num))
          (by positivity)
      _ = 256 * g ^ (1080 : ℕ) := by
        rw [mul_pow, ← pow_mul, show 40 * 2 = (80 : ℕ) by decide,
          show (1080 : ℕ) = 80 + 1000 by decide, pow_add]
        ring
      _ ≤ _ := by simpa only [g, Real.rpow_one] using hPower
  have hN : (N : ℝ) = ((2 : ℝ) ^ s) ^ 2 := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
    rw [Nat.mul_comm 2 s, pow_mul]
  have hFour : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    calc
      _ = ((2 : ℝ) ^ (2 : ℕ)) ^ k := by norm_num
      _ = _ := by rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
  have hBlock : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ s := by
    rw [← pow_add, show j + s = k from Nat.add_sub_of_le hj]
  have hScale : (n : ℝ) ≤ (4 * ((2 : ℝ) ^ j) ^ 2) * (N : ℝ) := calc
    _ ≤ 4 * (4 : ℝ) ^ k := (packet_length_bounds hn).2
    _ = _ := by rw [hFour, hBlock, mul_pow, hN, mul_assoc]
  have hPN : denominatorCutoff n ≤ N := Nat.cast_le.mp <|
    le_of_mul_le_mul_left (hBudget.trans hScale) (by positivity : 0 < 4 * ((2 : ℝ) ^ j) ^ 2)
  have hs : 0 < s := by
    by_contra! hs
    have hs₀ : s = 0 := Nat.eq_zero_of_le_zero hs
    have hN₁ : N = 1 := by simp [N, hs₀]
    have hBig : 1 < (2 ^ 49 : ℕ) := by norm_num
    omega
  exact ⟨hs, hPN⟩

/- The asymptotic error absorption uses UnconditionalFullPrefix
   estimate (source SHA-256 7ebea40b7c7be57f8012c0655bbe26c787d7e2e47ccf6ec8e33bef0c27250efb).
   The new model input only needs support on the actual late packet. -/

theorem eventually_late_dirichletPrefix_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc 0 1 →
      (∀ t ∈ E, t ∉ cap n (frozenQ n) (frozenQ n ^ 2)) →
      E ⊆ latePacketSet (length n) (shallowPacketDepth n) →
      dirichletPrefixEnergy n (denominatorCutoff n) E (frozenCubePrimeLogSeries n) ≤ ε * (n : ℝ) := by
  obtain ⟨C,hC,hModelTail⟩ := dirichlet_late_model_tail_le
  obtain ⟨D,hD,hBudget⟩ := dirichletPrefix_full_energy_le_of_large_model
  let e := ε / 4
  have he : 0 < e := by unfold e; positivity
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).comp logScale_tendsto
  have hQLog := (tendsto_natCast_atTop_atTop (R := ℝ)).comp frozenQ_tendsto_atTop
  have hRoot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hDecay :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/24000)).comp hQLog
  filter_upwards [eventual_dirichletPrefix_parameters, eventually_late_model_auxiliaryCutoff,
    hLog.eventually_ge_atTop (max 1 (8*12288/e)),
    hQLog.eventually_ge_atTop (max 1 (4*D/e)),
    hRoot.eventually_ge_atTop (2/e),
    hDecay.eventually_lt_const (show 0 < e/(8*C) by positivity)]
    with n hParam hAux hg hQGrow hRootN hDecayN
  intro E hE hEI hCut hLate
  obtain ⟨hn,hQ,hQP,hQW,hPsqrt,hδ,hδhalf,hWidth,hL,hCube,hRes⟩ := hParam
  let Q := frozenQ n
  let g : ℝ := logScale n
  let u := (n : ℝ)^(1/3 : ℝ)
  let s := Real.sqrt (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hg1 : 1 ≤ g := (le_max_left _ _).trans hg
  have hq1 : (1 : ℝ) ≤ Q := (le_max_left _ _).trans hQGrow
  have hQ₁ : 1 ≤ Q := (by norm_num : 1 ≤ (2 ^ 49 : ℕ)).trans hQ
  have hLargeModel := hModelTail (n := n) (j := shallowPacketDepth n) (Q := Q)
    (P := denominatorCutoff n) hAux.1 hQ hAux.2 E hE hLate
    (exactDirichletRadius n.sqrt) (exactDirichletRadius_nonneg n.sqrt)
    (fun q => (exactDirichletRadius_le_common (n := n) (q := q)
      (by omega) hδ hWidth).trans hδhalf)
  have hRaw := hBudget (n := n) (Q := Q) (P := denominatorCutoff n) (W := Q ^ 2)
    (δ := packetRadius n) (B := C * ((n : ℝ) + 1) * (Q : ℝ) ^ (-(1 / 24000) : ℝ))
    (by omega : 0 < n) hQ₁ hQP (Nat.le_self_pow (by decide : 2 ≠ 0) Q)
    hQW hδ hδhalf hWidth E hE hCut hLargeModel
  have hFrozen := dirichletPrefix_frozen_energy_le_full_add_prefix hPsqrt E hEI
  have hModelEq : 4 * D * (n : ℝ) * Q / ((Q ^ 2 : ℕ) : ℝ) = 4 * D * n / Q := by
    push_cast
    field_simp [(zero_lt_one.trans_le hq1).ne']
  have hVarSmall : 8 * totalSpectrumError n (denominatorCutoff n) (packetRadius n) ≤ e * n := by
    apply (mul_le_mul_of_nonneg_left hRes (by norm_num : 0 ≤ (8:ℝ))).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hg1) 4)).mpr
    have hg4 : g ≤ g^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hg1 (by decide : 1 ≤ 4)
    have hScale : 8 * 12288 / e ≤ g := (le_max_right _ _).trans hg
    have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp (hScale.trans hg4)) hn0.le
    nlinarith only [hp]
  have hSmall : 4 * D * (n : ℝ) / Q ≤ e * n := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hq1)).mpr
    have hScale : 4 * D / e ≤ (Q : ℝ) := (le_max_right _ _).trans hQGrow
    have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hScale) hn0.le
    nlinarith only [hp]
  have hLarge : 4 * C * ((n : ℝ) + 1) * (Q : ℝ)^(-(1/24000):ℝ) ≤ e * n := by
    have hp : (Q : ℝ)^(-(1/24000):ℝ) ≤ e/(8*C) := hDecayN.le
    have hN : (n : ℝ) + 1 ≤ 2 * n := by linarith only [hn1]
    calc
      _ ≤ 4*C*(2*(n : ℝ))*(e/(8*C)) := by gcongr
      _ = _ := by field_simp [hC.ne']; ring
  have hPrefix : 4 * (u + 1) * (1 + Real.log (n : ℝ))^2 ≤ e * n := by
    have hU : 1 ≤ u := Real.one_le_rpow hn1 (by norm_num)
    have hLog0 : 0 ≤ 1 + Real.log (n : ℝ) := by
      linarith only [Real.log_natCast_nonneg n]
    have hs1 : 2/e ≤ s := by simpa only [s, Real.sqrt_eq_rpow, Function.comp_def] using hRootN
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    have hs2 : s^2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hsGrow := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hs1) hs0
    calc
      _ ≤ 8*u*g^2 := by
        have hg2 := pow_le_pow_left₀ hLog0 hL 2
        have hu2 : 4*(u+1) ≤ 8*u := by linarith only [hU]
        exact mul_le_mul hu2 hg2 (sq_nonneg _) (by positivity)
      _ = 2*u*(4*g^2) := by ring
      _ ≤ 2*u*(n : ℝ)^(1/6 : ℝ) :=
        mul_le_mul_of_nonneg_left hCube (by linarith only [hU])
      _ = 2*s := by
        rw [mul_assoc]
        unfold u s
        rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow]
        norm_num
      _ ≤ _ := by rw [← hs2]; nlinarith only [hsGrow]
  apply hFrozen.trans
  calc
    _ ≤ 2 * (4 * totalSpectrumError n (denominatorCutoff n) (packetRadius n) +
        2 * D * n * Q / ((Q ^ 2 : ℕ) : ℝ) +
        2 * (C * ((n : ℝ) + 1) * (Q : ℝ)^(-(1/24000):ℝ))) +
        4 * (u + 1) * (1 + Real.log (n : ℝ))^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hRaw (by norm_num)) le_rfl
    _ = 8 * totalSpectrumError n (denominatorCutoff n) (packetRadius n) + 4*D*n/Q +
        4 * C * ((n : ℝ)+1) * (Q : ℝ)^(-(1/24000):ℝ) +
        4 * (u + 1) * (1 + Real.log (n : ℝ))^2 := by
      rw [← hModelEq]
      ring
    _ ≤ _ := by
      unfold e at *
      linarith only [hVarSmall,hSmall,hLarge,hPrefix]

private theorem frozenQ_cap_subset_smallOrbitBase {n : ℕ} (hn : 0 < n) (hQ : 2 ≤ frozenQ n) :
    cap n (frozenQ n) (frozenQ n ^ 2) ⊆ smallOrbitBase n := by
  have hHalf : frozenQ n ≤ frozenOrbitHeight n / 2 := by
    change frozenQ n ≤ frozenQ n ^ 2 / 2
    apply (Nat.le_div_iff_mul_le Nat.two_pos).mpr
    simpa only [pow_two] using Nat.mul_le_mul_left (frozenQ n) hQ
  intro t ht
  obtain ⟨⟨q,a⟩,hi,hArc⟩ := GoldbachGRHArcs.mem_cap.mp ht
  obtain ⟨hq,hqQ,ha,hcop⟩ := GoldbachGRHArcs.mem_centers.mp hi
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqR : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hWidth : GoldbachGRHArcs.radius n (frozenQ n ^ 2) q ≤ (frozenOrbitHeight n : ℝ) / n := by
    change (frozenOrbitHeight n : ℝ) / ((q : ℝ) * n) ≤ (frozenOrbitHeight n : ℝ) / n
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnR
      (le_mul_of_one_le_left hnR.le hqR)
  change |t - (a : ℝ) / q| ≤ GoldbachGRHArcs.radius n (frozenQ n ^ 2) q at hArc
  have hNear := abs_le.mp (hArc.trans hWidth)
  unfold smallOrbitBase
  refine Set.mem_iUnion₂.mpr ⟨q, mem_Icc.mpr ⟨hq, hqQ.trans hHalf⟩, ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha), hcop⟩, ?_⟩
  change t ∈ Set.Icc ((a : ℝ) / q - (frozenOrbitHeight n : ℝ) / n)
    ((a : ℝ) / q + (frozenOrbitHeight n : ℝ) / n)
  change -(↑(frozenOrbitHeight n) / (n : ℝ)) ≤ t - (a : ℝ) / q ∧
    t - (a : ℝ) / q ≤ ↑(frozenOrbitHeight n) / (n : ℝ) at hNear
  exact ⟨by linarith only [hNear.1], by linarith only [hNear.2]⟩

theorem eventually_frozenQ_cap_subset_smallOrbitBase :
    ∀ᶠ n : ℕ in atTop, cap n (frozenQ n) (frozenQ n ^ 2) ⊆ smallOrbitBase n := by
  filter_upwards [eventual_dirichletPrefix_parameters] with n hParam
  obtain ⟨hn,hQ,_,_,_,_,_,_,_,_,_⟩ := hParam
  exact frozenQ_cap_subset_smallOrbitBase (by omega)
    ((by norm_num : 2 ≤ (2 ^ 49 : ℕ)).trans hQ)

/-- Highest true spectral peaks on the guarded late band have sublinear square energy. -/
theorem eventually_guardedLate_highestFrozenPrimePeaks_energy_le_of_base
    {B : ℕ → Set ℝ} (hCap : ∀ᶠ n : ℕ in atTop, cap n (frozenQ n) (frozenQ n ^ 2) ⊆ B n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioc 0 1 →
      E ⊆ dyadicOrbitAvoid (shallowPacketDepth n) (B n) →
      E ⊆ latePacketSet (length n) (shallowPacketDepth n) →
      (∀ t ∈ E, ((n : ℝ) / (Real.log n) ^ (100 : ℕ)) ^ 2 < ‖frozenPrimeSpectrum n t‖ ^ 2) →
      (∫ t in E, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_highestFrozenPrimePeaks_in_prefix,
    eventually_late_dirichletPrefix_energy_le hε, hCap] with n hPrefix hBudget hCapN
  intro E hE hI hGuard hLate hPeak
  have hEuler (t : ℝ) : frozenCubePrimeLogSeries n t = frozenPrimeSpectrum n t := by
    rw [frozenPrimeSpectrum_eq_frozen, residualPolynomial_eq_sum, frozenCubePrimeLogSeries_eq_sum] <;> rfl
  have hEI : E ⊆ Set.Icc 0 1 := hI.trans Set.Ioc_subset_Icc_self
  have hCut (t : ℝ) (ht : t ∈ E) : t ∉ cap n (frozenQ n) (frozenQ n ^ 2) := by
    intro hc
    have hAvoid := hGuard ht
    change ∀ z : ℤ, t + (z : ℝ) / (2 : ℝ) ^ (shallowPacketDepth n + 1) ∉ B n at hAvoid
    have htOut : t ∉ B n := by simpa only [Int.cast_zero, zero_div, add_zero] using hAvoid 0
    exact htOut (hCapN hc)
  have hSub : E ⊆ dirichletPrefixSet n (denominatorCutoff n) := by
    intro t ht
    apply hPrefix t (hEI ht)
    rw [hEuler]
    apply lt_of_not_ge
    intro hNo
    have hNorm : 0 ≤ ‖frozenPrimeSpectrum n t‖ := norm_nonneg (frozenPrimeSpectrum n t)
    have hSq : ‖frozenPrimeSpectrum n t‖ ^ 2 ≤ ((n : ℝ) / (Real.log n) ^ (100 : ℕ)) ^ 2 :=
      pow_le_pow_left₀ hNorm hNo 2
    exact (not_le_of_gt (hPeak t ht)) hSq
  have hEnergy := dirichletPrefix_inter_energy_le_sum n (denominatorCutoff n) E hEI
  rw [Set.inter_eq_left.mpr hSub] at hEnergy
  simpa only [hEuler] using hEnergy.trans (hBudget E hE hEI hCut hLate)

/-- The corresponding highest portion of the shallow trace has sublinear energy. -/
theorem eventually_guardedLate_highestFrozenPrimeTrace_energy_le_of_base
    {B : ℕ → Set ℝ} (hB : ∀ n, MeasurableSet (B n))
    (hCap : ∀ᶠ n : ℕ in atTop, cap n (frozenQ n) (frozenQ n ^ 2) ⊆ B n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let X : ℝ := (n : ℝ) / (Real.log n) ^ (100 : ℕ)
      let A := dyadicOrbitAvoid j (B n) ∩ latePacketSet (length n) j
      (∫ t in (0 : ℝ)..1, (A ∩ {u | 2 * X ^ 2 < frozenPrimeTrace n j u}).indicator
        (frozenPrimeTrace n j) t) ≤ ε * (n : ℝ) := by
  have he : 0 < ε / 2 := by positivity
  filter_upwards [eventually_guardedLate_highestFrozenPrimePeaks_energy_le_of_base hCap he]
    with n hPeaks
  let j := shallowPacketDepth n
  let X : ℝ := (n : ℝ) / (Real.log n) ^ (100 : ℕ)
  let A := dyadicOrbitAvoid j (B n) ∩ latePacketSet (length n) j
  let V (t : ℝ) : ℝ := ‖frozenPrimeSpectrum n t‖ ^ 2
  let P : Set ℝ := {t | X ^ 2 < V t}
  let E := Set.Ioc (0 : ℝ) 1 ∩ (A ∩ P)
  have hA : MeasurableSet A :=
    (dyadicOrbitAvoid_measurable j (hB n)).inter (latePacketSet_measurable (length n) j)
  have hV : Continuous V := by
    dsimp only [V]
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  have hP : MeasurableSet P := measurableSet_lt measurable_const hV.measurable
  have hE : MeasurableSet E := measurableSet_Ioc.inter (hA.inter hP)
  have hEI : E ⊆ Set.Ioc 0 1 := Set.inter_subset_left
  have hEA : E ⊆ A := Set.inter_subset_right.trans Set.inter_subset_left
  have hGuard : E ⊆ dyadicOrbitAvoid j (B n) := hEA.trans Set.inter_subset_left
  have hLate : E ⊆ latePacketSet (length n) j := hEA.trans Set.inter_subset_right
  have hPeak (t : ℝ) (ht : t ∈ E) : X ^ 2 < V t :=
    (Set.inter_subset_right.trans Set.inter_subset_right : E ⊆ P) ht
  have hBudget : (∫ t in E, V t) ≤ (ε / 2) * (n : ℝ) :=
    hPeaks E hE hEI hGuard hLate hPeak
  have hInt : (∫ t in (0 : ℝ)..1, (A ∩ P).indicator V t) = ∫ t in E, V t := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (hA.inter hP)]
  have hTransfer := integral_guardedLate_frozenPrimeTrace_high_le (hB n) n j X
  change _ ≤ 2 * (∫ t in (0 : ℝ)..1, (A ∩ P).indicator V t) at hTransfer
  rw [hInt] at hTransfer
  calc
    _ ≤ 2 * (∫ t in E, V t) := hTransfer
    _ ≤ 2 * ((ε / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_left hBudget (by norm_num)
    _ = _ := by ring

theorem eventually_guardedLate_highestFrozenPrimePeaks_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioc 0 1 →
      E ⊆ dyadicOrbitAvoid (shallowPacketDepth n) (smallOrbitBase n) →
      E ⊆ latePacketSet (length n) (shallowPacketDepth n) →
      (∀ t ∈ E, ((n : ℝ) / (Real.log n) ^ (100 : ℕ)) ^ 2 < ‖frozenPrimeSpectrum n t‖ ^ 2) →
      (∫ t in E, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤ ε * (n : ℝ) :=
  eventually_guardedLate_highestFrozenPrimePeaks_energy_le_of_base
    eventually_frozenQ_cap_subset_smallOrbitBase hε

theorem eventually_guardedLate_highestFrozenPrimeTrace_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let X : ℝ := (n : ℝ) / (Real.log n) ^ (100 : ℕ)
      let A := dyadicOrbitAvoid j (smallOrbitBase n) ∩ latePacketSet (length n) j
      (∫ t in (0 : ℝ)..1, (A ∩ {u | 2 * X ^ 2 < frozenPrimeTrace n j u}).indicator
        (frozenPrimeTrace n j) t) ≤ ε * (n : ℝ) :=
  eventually_guardedLate_highestFrozenPrimeTrace_energy_le_of_base smallOrbitBase_measurable
    eventually_frozenQ_cap_subset_smallOrbitBase hε

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_guardedLate_highestFrozenPrimePeaks_energy_le
#print axioms Goldbach.PrivateResearch.eventually_guardedLate_highestFrozenPrimeTrace_energy_le
