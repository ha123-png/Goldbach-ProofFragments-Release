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

/-- At the middle-band threshold, the near-root model fits within one quarter of
the squared residual height. The bound is uniform over the phase displacement. -/
theorem eventually_nearRoot_mangoldt_peak :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ), (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y →
      ∀ q : ℕ, Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) →
        (q : ℝ) ≤ Real.sqrt n → ∀ t β : ℝ,
        y / 64 < ‖residualPolynomial (range (n + 1))
          (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t - nearRootRationalModel n q β‖ ^ 2 →
        y / 256 < ‖residualPolynomial (range (n + 1))
          (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t‖ ^ 2 := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPower := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1401 / 20000)).comp hNat
  have hGrow := hPower.eventually_ge_atTop (256 : ℝ)
  filter_upwards [eventually_nearRootRationalModel_le, eventually_ge_atTop (1 : ℕ), hGrow]
    with n hModel hn hGrowN
  intro y hy q hLo hHi t β hPeak
  let A := residualPolynomial (range (n + 1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t
  let Z := nearRootRationalModel n q β
  change y / 64 < ‖A - Z‖ ^ 2 at hPeak
  change y / 256 < ‖A‖ ^ 2
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hZ : 256 * ‖Z‖ ^ 2 ≤ y := calc
    _ ≤ 256 * ((n : ℝ) ^ (53 / 100 : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hModel q hLo hHi β) 2) (by norm_num)
    _ = 256 * (n : ℝ) ^ (53 / 50 : ℝ) := by
      rw [← Real.rpow_mul_natCast hn_pos.le]
      norm_num
    _ ≤ (n : ℝ) ^ (1401 / 20000 : ℝ) * (n : ℝ) ^ (53 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_right hGrowN (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    _ ≤ y := hy
  have hTriangle := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A Z) 2
  nlinarith only [hZ, hTriangle, hPeak, sq_nonneg (‖A‖ - ‖Z‖)]

/-- A single Fejér grid supported near the witnessed peaks charges their
height times measure to the weighted Mangoldt energy. -/
theorem eventually_exists_fejer_mangoldt_peak_cover :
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
            ‖residualPolynomial (range (n + 1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t‖ ^ 2) := by
  filter_upwards [eventually_nearRoot_mangoldt_peak, eventually_packetFejerMesh_scale,
    eventually_relaxedHalfPacket_measure_le] with n hPeak hScale hVolume
  intro y D hy hD hWindow hWitness
  have hSub : D ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht => Set.Ioc_subset_Icc_self (hWindow ht).1
  have hPacket := fun t (ht : t ∈ D) => (hWindow ht).2
  let M := packetFejerMesh n
  obtain ⟨J, hJ, hBack, hMean, hCover⟩ :=
    exists_fejer_weight_cover _ M (packetFejerMesh_pos n) hScale.1 D hD hSub hPacket
  refine ⟨J, hJ, hBack, hMean.trans (mul_le_mul_of_nonneg_left hVolume (by norm_num)), ?_⟩
  let f (t : ℝ) := ‖residualPolynomial (range (n + 1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t‖ ^ 2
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

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_mangoldt_peak
#print axioms Goldbach.PrivateResearch.eventually_exists_fejer_mangoldt_peak_cover
