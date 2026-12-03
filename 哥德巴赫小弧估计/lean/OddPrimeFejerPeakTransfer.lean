import FejerSpectrumCover
import NearRootFejerSeparation
import NearRootRationalModel
import PolynomialEnergyVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The sharp additive spectrum on odd primes up to and including `n`. -/
noncomputable def oddPrimeLogSeries (n : ℕ) : ℝ → ℂ :=
  residualPolynomial ((range (n + 1)).filter (fun k => k.Prime ∧ k ≠ 2))
    (fun k => (Real.log (k : ℝ) : ℂ))

theorem norm_fullPrimeLogSeries_sub_oddPrimeLogSeries {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    ‖fullPrimeLogSeries n t - oddPrimeLogSeries n t‖ = Real.log 2 := by
  have hTwo : 2 ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hn)
  have hErase : (range (n + 1)).filter (fun k => k.Prime ∧ k ≠ 2) =
      ((range (n + 1)).erase 2).filter Nat.Prime := by
    ext k
    simp only [mem_filter, mem_erase]
    tauto
  rw [fullPrimeLogSeries_eq_sum, oddPrimeLogSeries, residualPolynomial_eq_sum, hErase,
    sum_filter, ← sum_erase_add _ _ hTwo]
  have hSum :
      (∑ k ∈ (range (n + 1)).erase 2,
        Complex.ofReal (if k.Prime then Real.log (k : ℝ) else 0) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)) =
      ∑ k ∈ (range (n + 1)).erase 2,
        if k.Prime then (Real.log (k : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) else 0 := by
    apply sum_congr rfl
    intro k _
    by_cases hk : k.Prime <;> simp [hk]
  rw [hSum, add_sub_cancel_left]
  simp only [Nat.prime_two, ite_true, Nat.cast_ofNat, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real]
  exact Real.norm_of_nonneg (Real.log_nonneg (by norm_num))

/-- The model, proper prime powers, and the prime two all fit within the same
middle-band slack, uniformly in the near-root displacement. -/
theorem eventually_nearRoot_oddPrime_peak :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ), (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y →
      ∀ q : ℕ, Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) →
        (q : ℝ) ≤ Real.sqrt n → ∀ t β : ℝ,
        y / 64 < ‖residualPolynomial (range (n + 1))
          (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t - nearRootRationalModel n q β‖ ^ 2 →
        y / 256 < ‖oddPrimeLogSeries n t‖ ^ 2 := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPower := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1401 / 20000)).comp hNat
  have hGrow := hPower.eventually_ge_atTop (1024 : ℝ)
  have hLog := eventually_logScale_le_rpow (ε := 3 / 100) (a := 1 / 3) (by norm_num) (by norm_num)
  filter_upwards [eventually_nearRootRationalModel_le, eventually_ge_atTop (2 : ℕ), hGrow, hLog]
    with n hModel hn hGrowN hLogN
  intro y hy q hLo hHi t β hPeak
  let A := fullMangoldtSeries n t
  let P := oddPrimeLogSeries n t
  let Z := nearRootRationalModel n q β
  let B := 2 * (n : ℝ) ^ (53 / 100 : ℝ)
  rw [residualPolynomial_eq_sum, ← fullMangoldtSeries_eq_sum] at hPeak
  change y / 64 < ‖A - Z‖ ^ 2 at hPeak
  change y / 256 < ‖P‖ ^ 2
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ n := (by norm_num : (1 : ℝ) ≤ 2).trans hn_real
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn_one
  have hSqrt : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn_one
  have hLogScale : 3 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (3 / 100 : ℝ) := by linarith only [hLogN]
  have hGap : ‖A - P‖ ≤ (n : ℝ) ^ (53 / 100 : ℝ) := calc
    _ ≤ ‖A - fullPrimeLogSeries n t‖ + ‖fullPrimeLogSeries n t - P‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (A - fullPrimeLogSeries n t) (fullPrimeLogSeries n t - P)
    _ ≤ 2 * Real.sqrt (n : ℝ) * Real.log n + Real.log 2 :=
      add_le_add (norm_fullMangoldtSeries_sub_primeLogSeries_le n t)
        (norm_fullPrimeLogSeries_sub_oddPrimeLogSeries hn t).le
    _ ≤ 2 * Real.sqrt (n : ℝ) * Real.log n + Real.log n :=
      add_le_add_right (Real.log_le_log (by norm_num) hn_real) _
    _ = (2 * Real.sqrt (n : ℝ) + 1) * Real.log n := by ring
    _ ≤ (3 * Real.sqrt (n : ℝ)) * Real.log n :=
      mul_le_mul_of_nonneg_right (by linarith only [hSqrt]) (Real.log_nonneg hn_one)
    _ = Real.sqrt (n : ℝ) * (3 * Real.log n) := by ring
    _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_left hLogScale (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have hSlack : 256 * B ^ 2 ≤ y := calc
    _ = 1024 * (n : ℝ) ^ (53 / 50 : ℝ) := by
      dsimp only [B]
      rw [mul_pow, ← Real.rpow_mul_natCast hn_pos.le]
      norm_num
      ring
    _ ≤ (n : ℝ) ^ (1401 / 20000 : ℝ) * (n : ℝ) ^ (53 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_right hGrowN (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    _ ≤ y := hy
  have hTriangle : ‖A - Z‖ ≤ ‖P‖ + B := calc
    _ = ‖(A - P) + (P - Z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖A - P‖ + ‖P - Z‖ := norm_add_le _ _
    _ ≤ ‖A - P‖ + (‖P‖ + ‖Z‖) := add_le_add_right (norm_sub_le _ _) _
    _ ≤ _ := by dsimp only [B]; linarith only [hGap, hModel q hLo hHi β]
  have hSquare := pow_le_pow_left₀ (norm_nonneg _) hTriangle 2
  nlinarith only [hSlack, hSquare, hPeak, sq_nonneg (‖P‖ - B)]

/-- The same finite Fejér grid covers the residual band, with its energy
computed using only odd primes. -/
theorem eventually_exists_fejer_oddPrime_peak_cover :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ t ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n) ∧
        y / 64 < ‖residualPolynomial (range (n + 1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
          nearRootRationalModel n q (t - (a : ℝ) / q)‖ ^ 2) →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) ∧
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2 * (n : ℝ) ^ (-(3 / 25) : ℝ) ∧
        (1 / 4 : ℝ) ^ 64 * (y * volume.real D) ≤
          256 * (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t *
            ‖oddPrimeLogSeries n t‖ ^ 2) := by
  filter_upwards [eventually_nearRoot_oddPrime_peak, eventually_packetFejerMesh_scale,
    eventually_relaxedHalfPacket_measure_le] with n hPeak hScale hVolume
  intro y D hy hD hWindow hWitness
  have hSub : D ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht => Set.Ioc_subset_Icc_self (hWindow ht).1
  have hPacket := fun t (ht : t ∈ D) => (hWindow ht).2
  let M := packetFejerMesh n
  obtain ⟨J, hJ, hBack, hMean, hCover⟩ :=
    exists_fejer_weight_cover _ M (packetFejerMesh_pos n) hScale.1 D hD hSub hPacket
  refine ⟨J, hJ, hBack, hMean.trans (mul_le_mul_of_nonneg_left hVolume (by norm_num)), ?_⟩
  let f (t : ℝ) := ‖oddPrimeLogSeries n t‖ ^ 2
  have hf : Continuous f := (continuous_finitePolynomial _ _).norm.pow 2
  have hPointwise : ∀ t ∈ D, y / 256 ≤ f t := by
    intro t ht
    obtain ⟨a, q, _, hLo, hHi, _, _, hResidual⟩ := hWitness t ht
    exact (hPeak y hy q hLo hHi t (t - (a : ℝ) / q) hResidual).le
  have hFinite : volume D ≠ ⊤ :=
    ((measure_mono hSub).trans_lt measure_Icc_lt_top).ne
  have hMass : y / 256 * volume.real D ≤ ∫ t in D, f t :=
    setIntegral_ge_of_const_le_real hD hFinite hPointwise (hf.continuousOn.integrableOn_Icc.mono_set hSub)
  have hWeighted := hCover f hf (fun _ => sq_nonneg _)
  calc
    _ = 256 * ((1 / 4 : ℝ) ^ 64 * (y / 256 * volume.real D)) := by ring
    _ ≤ 256 * ((1 / 4 : ℝ) ^ 64 * (∫ t in D, f t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMass (by positivity)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hWeighted (by norm_num)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_fullPrimeLogSeries_sub_oddPrimeLogSeries
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_oddPrime_peak
#print axioms Goldbach.PrivateResearch.eventually_exists_fejer_oddPrime_peak_cover
