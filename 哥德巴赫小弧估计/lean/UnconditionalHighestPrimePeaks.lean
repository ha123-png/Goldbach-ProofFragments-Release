import UnconditionalFullPrefix
import Conjectures.Goldbach.EstermannAlmostAllPolylog

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

open GoldbachGRHArcs GoldbachBeaumontParameters BeaumontLowScales
open ImprovedPacketTail (length packet)

private theorem cube_prefix_pointwise_le (n : ℕ) (t : ℝ) :
    ‖cubePrefixPrimeLogSeries n t‖ ≤ ((n.sqrt : ℝ) + 1) * Real.log n := by
  classical
  unfold cubePrefixPrimeLogSeries
  calc
    _ ≤ ∑ k ∈ range (n + 1),
        ‖((if k ^ 3 ≤ n then fullPrimeLog k else 0 : ℝ) : ℂ) *
          primeSeriesPhase ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (n + 1), if k ∈ range (n.sqrt + 1) then Real.log n else 0 := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul]
      simp only [primeSeriesPhase, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      by_cases hc : k ^ 3 ≤ n
      · have hkSq : k ^ 2 ≤ n := by
          by_cases hk0 : k = 0
          · simp [hk0]
          · exact (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 3)).trans hc
        rw [ite_eq_left hc, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hkSq)))]
        by_cases hp : k.Prime
        · simp only [fullPrimeLog, ite_eq_left hp, abs_of_nonneg (Real.log_natCast_nonneg k)]
          exact Real.log_le_log (Nat.cast_pos.mpr hp.pos)
            (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))
        · simpa [fullPrimeLog, hp] using Real.log_natCast_nonneg n
      · rw [ite_eq_right hc, abs_zero]
        split <;> positivity
    _ = _ := by
      have hsub : range (n.sqrt + 1) ⊆ range (n + 1) :=
        range_subset_range.mpr (Nat.succ_le_succ (Nat.sqrt_le_self n))
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub,
        sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]

set_option maxRecDepth 2048 in
/-- Above \(n/(\log n)^{100}\), the frozen prime spectrum is covered by
the already-controlled exact Dirichlet prefix. -/
theorem eventually_highestFrozenPrimePeaks_in_prefix :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (n : ℝ) / (Real.log n)^100 < ‖frozenCubePrimeLogSeries n t‖ →
      t ∈ dirichletPrefixSet n (denominatorCutoff n) := by
  obtain ⟨N,hN⟩ := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachEstermann.uniformMinorSum
    (102 : ℝ) (by norm_num)
  have hLogs : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (100 : ℕ),
    eventually_mul_logScale_power_le_rpow 2 (by norm_num) 220 (1/2) (by norm_num),
    logScale_tendsto.eventually_ge_atTop 32, hLogs]
    with n hnN hn hPower hg32 hL
  intro t ht hPeak
  by_contra hOut
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by positivity
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have hsFloor : (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) hn0.le).mpr
    exact_mod_cast Nat.sqrt_le' n
  have hsDouble : (n.sqrt : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  have hbase : Nat.log 2 (n + 2) ≤ logScale n := Nat.log_mono_right (by omega)
  have hg1 : (1 : ℝ) ≤ logScale n := by exact_mod_cast (logScale_pos n)
  have hP : Nat.log 2 (n + 2)^220 ≤ denominatorCutoff n := by
    unfold denominatorCutoff
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (logScale_pos n) (by decide : 220 ≤ 1000))
  have hL0 : 0 < Real.log (n : ℝ) := by linarith
  have hLscale : Real.log (n : ℝ) ≤ logScale n := by
    have hmargin := natural_log_margin (by omega : 0 < n) hg32
    have hlarge : (n : ℝ) ≤ 64 * (scale n : ℝ) := by
      simp only [scale, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hn0]
    linarith only [hmargin, Real.log_le_log hn0 hlarge]
  rw [← Real.sqrt_eq_rpow] at hPower
  have hthin (q : ℕ) (hq : 1 ≤ q) :
      ((Nat.log 2 (n+2)^220 : ℕ) : ℝ) / ((q : ℝ)*n) ≤ exactDirichletRadius n.sqrt q := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hPowCast : ((Nat.log 2 (n+2)^220 : ℕ) : ℝ) ≤ (logScale n : ℝ)^220 := by
      exact_mod_cast Nat.pow_le_pow_left hbase 220
    unfold exactDirichletRadius
    apply (div_le_div_iff₀ (mul_pos hq0 hn0) (by positivity)).mpr
    rw [one_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hq0.le |>.trans_eq
      (by ring : (n : ℝ) * q = q * n)
    calc
      _ ≤ (logScale n : ℝ)^220 * (2 * Real.sqrt n) :=
        mul_le_mul hPowCast hsDouble (by positivity) (by positivity)
      _ = (2 * (logScale n : ℝ)^220) * Real.sqrt n := by ring
      _ ≤ Real.sqrt n * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hPower (Real.sqrt_nonneg _)
      _ = n := Real.mul_self_sqrt hn0.le
  have hExp : 2 * ⌈(102 : ℝ)⌉₊ + 16 = 220 := by norm_num
  have hminor : t ∉ {u : ℝ | ∃ q a : ℕ, 1 ≤ q ∧
      q ≤ Nat.log 2 (n + 2) ^ (2 * ⌈(102 : ℝ)⌉₊ + 16) ∧
      a ≤ q ∧ Nat.Coprime a q ∧
      |u - (a : ℝ) / q| ≤ ((Nat.log 2 (n + 2) ^
        (2 * ⌈(102 : ℝ)⌉₊ + 16) : ℕ) : ℝ) / ((q : ℝ) * n)} := by
    rw [hExp]
    rintro ⟨q,a,hq,hqP,ha,hcop,hnear⟩
    exact hOut (Set.mem_iUnion₂.mpr
      ⟨(q,a), mem_centers.mpr ⟨hq,hqP.trans hP,ha,hcop⟩, hnear.trans (hthin q hq)⟩)
  have hFull : ‖fullPrimeLogSeries n t‖ ≤ (n : ℝ) / (Real.log n)^102 := by
    have h := (hN n hnN t ht hminor).2
    rw [show (-102 : ℝ) = -(102 : ℕ) by norm_num, Real.rpow_neg hL0.le,
      Real.rpow_natCast, ← div_eq_mul_inv] at h
    exact h
  have hCube : ‖cubePrefixPrimeLogSeries n t‖ ≤ (n : ℝ) / (Real.log n)^102 := by
    apply (cube_prefix_pointwise_le n t).trans
    apply (le_div_iff₀ (pow_pos hL0 _)).mpr
    have hsmall : 2 * (Real.log (n : ℝ))^103 ≤ Real.sqrt n := by
      calc
        _ ≤ 2 * (logScale n : ℝ)^103 := by gcongr
        _ ≤ 2 * (logScale n : ℝ)^220 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg1 (by decide : 103 ≤ 220))
            (by norm_num)
        _ ≤ _ := hPower
    calc
      _ ≤ (2 * Real.sqrt n) * Real.log n * (Real.log n)^102 := by gcongr
      _ = Real.sqrt n * (2 * (Real.log n)^103) := by ring
      _ ≤ Real.sqrt n * Real.sqrt n :=
        mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
      _ = n := Real.mul_self_sqrt hn0.le
  have hCompare : 2 * ((n : ℝ) / (Real.log n)^102) ≤ n / (Real.log n)^100 := by
    have hsq : (2 : ℝ) ≤ (Real.log n)^2 := by nlinarith
    rw [← mul_div_assoc, show (102 : ℕ) = 100 + 2 by decide, pow_add]
    apply (div_le_div_iff₀ (mul_pos (pow_pos hL0 _) (sq_pos_of_pos hL0))
      (pow_pos hL0 _)).mpr
    calc
      _ ≤ ((Real.log n)^2 * n) * (Real.log n)^100 := by gcongr
      _ = _ := by ring
  exact (not_lt_of_ge (show ‖frozenCubePrimeLogSeries n t‖ ≤ n / (Real.log n)^100 from
    (norm_sub_le _ _).trans ((add_le_add hFull hCube).trans (by simpa [two_mul] using hCompare)))) hPeak

set_option maxRecDepth 2048 in
/-- Every measurable frozen half-high set of these prime peaks has
arbitrarily small square energy, without any restriction on the number of arcs. -/
theorem eventually_highestFrozenPrimePeaks_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc 0 1 →
      (∀ t ∈ E, t ∉ cap n (frozenQ n ^ 2) (frozenQ n ^ 2)) →
      (∀ t ∈ E, (length n : ℝ)/2 < packet (length n) t) →
      (∀ t ∈ E, (n : ℝ) / (Real.log n)^100 < ‖frozenCubePrimeLogSeries n t‖) →
      (∫ t in E, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_highestFrozenPrimePeaks_in_prefix,
    eventually_full_dirichletPrefix_energy_le hε] with n hn hBudget
  intro E hE hEI hCut hHigh hPeaks
  have hsub : E ⊆ dirichletPrefixSet n (denominatorCutoff n) := by
    intro t ht
    exact hn t (hEI ht) (hPeaks t ht)
  have hInter := dirichletPrefix_inter_energy_le_sum n (denominatorCutoff n) E hEI
  rw [Set.inter_eq_left.mpr hsub] at hInter
  exact hInter.trans (hBudget E hE hEI hCut hHigh)

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_highestFrozenPrimePeaks_in_prefix
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_highestFrozenPrimePeaks_energy_le
