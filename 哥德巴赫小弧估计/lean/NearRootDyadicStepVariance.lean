import FejerMangoldtModelCriterion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

def dyadicStepFrequency : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 ^ (i + 1)

def dyadicStepSet (k : ℕ) : Finset ℕ :=
  (((range (k + 1)).product (range (k + 1))).filter (fun p => p.1 < p.2)).image
    (fun p => dyadicStepFrequency p.2 - dyadicStepFrequency p.1)

private theorem dyadicStepFrequency_strictMono : StrictMono dyadicStepFrequency := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [dyadicStepFrequency]
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact Nat.pow_lt_pow_right (by decide) hij

theorem dyadicStepSet_card_le (k : ℕ) : (dyadicStepSet k).card ≤ (k + 1) ^ 2 := by
  calc
    _ ≤ (((range (k + 1)).product (range (k + 1))).filter (fun p => p.1 < p.2)).card :=
      card_image_le
    _ ≤ ((range (k + 1)).product (range (k + 1))).card := card_filter_le _ _
    _ = _ := by simp [pow_two]

theorem dyadicStepSet_bounds {k d : ℕ} (hd : d ∈ dyadicStepSet k) : 0 < d ∧ d ≤ 2 ^ k := by
  obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp hd
  obtain ⟨hm, hij⟩ := mem_filter.mp hp
  have hj : j ≤ k := by have := mem_range.mp (mem_product.mp hm).2; omega
  refine ⟨Nat.sub_pos_of_lt (dyadicStepFrequency_strictMono hij), ?_⟩
  have hf : dyadicStepFrequency j ≤ 2 ^ j := by cases j <;> simp [dyadicStepFrequency]
  exact (Nat.sub_le _ _).trans (hf.trans (Nat.pow_le_pow_right (by decide) hj))

def dyadicStepArc (d H : ℕ) : Set ℝ :=
  {t | ∃ z : ℤ, |(d : ℝ) * t - z| ≤ 1 / (8 * (H : ℝ))}

def DyadicStepReturns (k H : ℕ) (t : ℝ) : Prop :=
  ∃ d ∈ dyadicStepSet k, t ∈ dyadicStepArc d H

theorem measurableSet_dyadicStepArc (d H : ℕ) : MeasurableSet (dyadicStepArc d H) := by
  rw [show dyadicStepArc d H = ⋃ z : ℤ, {t : ℝ | |(d : ℝ) * t - z| ≤ 1 / (8 * (H : ℝ))} by
    ext t
    simp [dyadicStepArc]]
  refine MeasurableSet.iUnion (fun z => ?_)
  have hc : Continuous (fun t : ℝ => |(d : ℝ) * t - z|) := by fun_prop
  exact measurableSet_le hc.measurable measurable_const

theorem dyadicStepArc_iff_exists_numerator {d H : ℕ} {t : ℝ}
    (hd : 0 < d) (hH : 0 < H) (ht : t ∈ Set.Icc 0 1) :
    t ∈ dyadicStepArc d H ↔
      ∃ a : ℕ, a ≤ d ∧ |t - (a : ℝ) / d| ≤ 1 / (8 * (H : ℝ) * (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hden : (0 : ℝ) < 8 * (H : ℝ) := by positivity
  have hrad : 1 / (8 * (H : ℝ)) < 1 :=
    (div_lt_iff₀ hden).mpr (by linarith only [hHR])
  have hscale (z : ℝ) :
      |(d : ℝ) * t - z| ≤ 1 / (8 * (H : ℝ)) ↔
        |t - z / d| ≤ 1 / (8 * (H : ℝ) * (d : ℝ)) := by
    have heq : (d : ℝ) * t - z = (d : ℝ) * (t - z / d) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hdR]
    have h := le_div_iff₀ hdR (a := |t - z / d|) (b := 1 / (8 * (H : ℝ)))
    simpa only [div_div, mul_comm |t - z / ↑d| (d : ℝ)] using h.symm
  constructor
  · rintro ⟨z, hz⟩
    have hz' := abs_le.mp hz
    have hz0 : (0 : ℤ) ≤ z := by
      have hzR : (-1 : ℝ) < z := by nlinarith only [hz'.2, hrad, ht.1, hdR]
      have hzI : (-1 : ℤ) < z := by exact_mod_cast hzR
      omega
    have hzd : z ≤ (d : ℤ) := by
      have hzR : (z : ℝ) < (d : ℝ) + 1 := by nlinarith only [hz'.1, hrad, ht.2, hdR]
      have hzI : z < (d : ℤ) + 1 := by exact_mod_cast hzR
      omega
    refine ⟨z.toNat, by omega, ?_⟩
    have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
    rw [hcast]
    exact (hscale z).mp hz
  · rintro ⟨a, _, ha⟩
    exact ⟨(a : ℤ), by simpa using (hscale (a : ℝ)).mpr ha⟩

noncomputable def dyadicStepWord (r i : ℕ) (t : ℝ) : ℤ :=
  ⌊(2 : ℝ) ^ r * Int.fract ((dyadicStepFrequency i : ℝ) * t)⌋

theorem dyadicStepWord_zero (r : ℕ) (t : ℝ) : dyadicStepWord r 0 t = 0 := by
  simp [dyadicStepWord, dyadicStepFrequency]

theorem dyadicStepReturns_of_same_word {k H r i j : ℕ} {t : ℝ} (hH : 0 < H)
    (hbits : 8 * H ≤ 2 ^ r) (hij : i < j) (hj : j ≤ k)
    (hword : dyadicStepWord r i t = dyadicStepWord r j t) :
    DyadicStepReturns k H t := by
  let d := dyadicStepFrequency j - dyadicStepFrequency i
  let A := (dyadicStepFrequency i : ℝ) * t
  let B := (dyadicStepFrequency j : ℝ) * t
  have hd : d ∈ dyadicStepSet k := by
    apply mem_image.mpr
    exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩, hij⟩, rfl⟩
  have hCast : (d : ℝ) * t = B - A := by
    dsimp only [d, A, B]
    rw [Nat.cast_sub (dyadicStepFrequency_strictMono hij).le]
    ring
  refine ⟨d, hd, ⌊B⌋ - ⌊A⌋, ?_⟩
  have hδ : (d : ℝ) * t - (↑(⌊B⌋ - ⌊A⌋) : ℝ) = Int.fract B - Int.fract A := by
    rw [hCast, Int.cast_sub]
    simp only [Int.fract]
    ring
  rw [hδ, abs_le]
  have h1 := Int.floor_le ((2 : ℝ) ^ r * Int.fract A)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ r * Int.fract A)
  have h3 := Int.floor_le ((2 : ℝ) ^ r * Int.fract B)
  have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ r * Int.fract B)
  change ⌊(2 : ℝ) ^ r * Int.fract A⌋ = ⌊(2 : ℝ) ^ r * Int.fract B⌋ at hword
  rw [hword] at h1 h2
  have hCastBits : 8 * (H : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hbits
  have hdiv : 1 / ((2 : ℝ) ^ r) ≤ 1 / (8 * (H : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hCastBits
  constructor
  · apply (neg_le_neg hdiv).trans
    rw [← neg_div]
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ r)).mpr
    linarith only [h2, h3]
  · apply le_trans _ hdiv
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ r)).mpr
    linarith only [h1, h4]

theorem dyadicStepReturns_of_ones_word {k H r i : ℕ} {t : ℝ} (hH : 0 < H)
    (hbits : 8 * H ≤ 2 ^ r) (hi : 0 < i) (hik : i ≤ k)
    (hword : dyadicStepWord r i t = (2 : ℤ)^r - 1) :
    DyadicStepReturns k H t := by
  let d := dyadicStepFrequency i
  let A := (d : ℝ) * t
  have hd : d ∈ dyadicStepSet k := by
    exact mem_image.mpr ⟨(0, i), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hi⟩, Nat.sub_zero _⟩
  refine ⟨d, hd, ⌊A⌋ + 1, ?_⟩
  change |A - (↑(⌊A⌋ + 1) : ℝ)| ≤ 1 / (8 * (H : ℝ))
  have heq : A - (↑(⌊A⌋ + 1) : ℝ) = Int.fract A - 1 := by
    rw [Int.cast_add, Int.cast_one]
    simp only [Int.fract]
    ring
  rw [heq, abs_of_nonpos (sub_nonpos.mpr (Int.fract_lt_one A).le), neg_sub]
  change ⌊(2 : ℝ) ^ r * Int.fract A⌋ = (2 : ℤ)^r - 1 at hword
  have hfloor := Int.floor_le ((2 : ℝ) ^ r * Int.fract A)
  rw [hword] at hfloor
  push_cast at hfloor
  have hCastBits : 8 * (H : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hbits
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) hCastBits)
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^r)).mpr
  linarith only [hfloor]

noncomputable def dyadicStepKernel (d H : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range H, Complex.exp (((2 * Real.pi * (j : ℝ) * (d : ℝ) * t : ℝ) : ℂ) * Complex.I)

noncomputable def dyadicStepModel (n d : ℕ) (t : ℝ) : ℂ :=
  residualPolynomial (Icc 1 n) (fun m =>
    if m.Coprime d then (d : ℂ) / (d.totient : ℂ) else 0) t

noncomputable def dyadicStepMangoldt (n : ℕ) (t : ℝ) : ℂ :=
  residualPolynomial (range (n + 1)) (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) t

noncomputable def dyadicStepEnergy (n d H : ℕ) (t : ℝ) : ℝ :=
  ‖(dyadicStepMangoldt n t - dyadicStepModel n d t) * dyadicStepKernel d H t‖ ^ 2

theorem dyadicStepKernel_leading_bound {d H : ℕ} {t : ℝ} {z : ℤ}
    (hH : 0 < H) (hδ : |(d : ℝ) * t - z| ≤ 1 / (8 * (H : ℝ))) :
    (H : ℝ) / 2 ≤ ‖dyadicStepKernel d H t‖ := by
  have hHR : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hterm (j : ℕ) (hj : j ∈ range H) :
      1 / 2 ≤ Real.cos (2 * Real.pi * (j : ℝ) * (d : ℝ) * t) := by
    let v := 2 * Real.pi * (j : ℝ) * ((d : ℝ) * t - (z : ℝ))
    have heq : 2 * Real.pi * (j : ℝ) * (d : ℝ) * t =
        v + (↑((j : ℤ) * z) : ℝ) * (2 * Real.pi) := by
      simp only [Int.cast_mul, Int.cast_natCast, v]
      ring
    have hjH : (j : ℝ) ≤ H := by exact_mod_cast (mem_range.mp hj).le
    have hv : |v| ≤ Real.pi / 4 := by
      dsimp only [v]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc
        _ ≤ (2 * Real.pi * (H : ℝ)) * (1 / (8 * (H : ℝ))) := by
          gcongr
        _ = _ := by field_simp; norm_num
    rw [heq, Real.cos_add_int_mul_two_pi]
    have hlow : (1 : ℝ) / 2 ≤ Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    have hcomp := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg v)
      (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi) hv
    exact hlow.trans (hcomp.trans_eq (Real.cos_abs v))
  calc
    _ = ∑ _j ∈ range H, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ j ∈ range H, Real.cos (2 * Real.pi * (j : ℝ) * (d : ℝ) * t) :=
      sum_le_sum hterm
    _ = (dyadicStepKernel d H t).re := by
      rw [dyadicStepKernel, Complex.re_sum]
      exact sum_congr rfl (fun j _ => (Complex.exp_ofReal_mul_I_re _).symm)
    _ ≤ _ := Complex.re_le_norm _

/-- Droll's step-progression variance at the endpoint n=2X.
The genuine centered Mangoldt spectrum and Dirichlet kernel appear in the premise. -/
def DyadicStepVarianceInput (C : ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ∀ d H : ℕ, 0 < d → 0 < H → d * H ≤ n / 2 →
    (∫ t in Set.Icc (0 : ℝ) 1, dyadicStepEnergy n d H t) ≤
      C * n * (H : ℝ) * (1 + Real.log (n : ℝ)) ^ 4

theorem dyadicStepEnergy_continuous (n d H : ℕ) :
    Continuous (dyadicStepEnergy n d H) := by
  have hKernel : Continuous (dyadicStepKernel d H) := by
    unfold dyadicStepKernel
    fun_prop
  have hDifference : Continuous (fun t => dyadicStepMangoldt n t - dyadicStepModel n d t) :=
    (continuous_finitePolynomial _ _).sub (continuous_finitePolynomial _ _)
  exact (hDifference.mul hKernel).norm.pow 2

set_option maxHeartbeats 800000 in
theorem dyadicStepReturns_mass {n k H : ℕ} {y : ℝ} {D : Set ℝ}
    (hH : 0 < H) (hD : MeasurableSet D) (hSub : D ⊆ Set.Icc 0 1)
    (hReturns : ∀ t ∈ D, DyadicStepReturns k H t)
    (hCentered : ∀ t ∈ D, ∀ d ∈ dyadicStepSet k,
      y / 1024 ≤ ‖dyadicStepMangoldt n t - dyadicStepModel n d t‖ ^ 2) :
    y * volume.real D ≤
      4096 / (H : ℝ) ^ 2 *
        ∑ d ∈ dyadicStepSet k, ∫ t in Set.Icc (0 : ℝ) 1, dyadicStepEnergy n d H t := by
  let f (t : ℝ) := ∑ d ∈ dyadicStepSet k, dyadicStepEnergy n d H t
  have hf : Continuous f := continuous_finsetSum _ (fun d _ => dyadicStepEnergy_continuous n d H)
  have hfI : IntegrableOn f (Set.Icc (0 : ℝ) 1) := hf.continuousOn.integrableOn_Icc
  have hfNonneg (t : ℝ) : 0 ≤ f t := sum_nonneg (fun _ _ => sq_nonneg _)
  have hPoint (t : ℝ) (ht : t ∈ D) : y * (H : ℝ)^2 / 4096 ≤ f t := by
    rcases hReturns t ht with ⟨d, hd, z, hz⟩
    have hK := dyadicStepKernel_leading_bound hH hz
    have hK2 := pow_le_pow_left₀ (by positivity : 0 ≤ (H : ℝ) / 2) hK 2
    have hE := hCentered t ht d hd
    calc
      _ = ((H : ℝ) / 2) ^ 2 * (y / 1024) := by ring
      _ ≤ ‖dyadicStepKernel d H t‖ ^ 2 *
          ‖dyadicStepMangoldt n t - dyadicStepModel n d t‖ ^ 2 := by
        calc
          _ ≤ ((H : ℝ) / 2) ^ 2 *
              ‖dyadicStepMangoldt n t - dyadicStepModel n d t‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hE (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right hK2 (by positivity)
      _ = dyadicStepEnergy n d H t := by rw [dyadicStepEnergy, norm_mul, mul_pow, mul_comm]
      _ ≤ f t := by
        change dyadicStepEnergy n d H t ≤ ∑ d' ∈ dyadicStepSet k, dyadicStepEnergy n d' H t
        exact single_le_sum (f := fun d' => dyadicStepEnergy n d' H t)
          (fun d' _ => sq_nonneg ‖(dyadicStepMangoldt n t - dyadicStepModel n d' t) *
            dyadicStepKernel d' H t‖) hd
  have hFinite : volume D ≠ ⊤ := ((measure_mono hSub).trans_lt measure_Icc_lt_top).ne
  have hMass := setIntegral_ge_of_const_le_real hD hFinite hPoint (hfI.mono_set hSub)
  have hMono : (∫ t in D, f t) ≤ ∫ t in Set.Icc (0 : ℝ) 1, f t := by
    exact setIntegral_mono_set hfI (Filter.Eventually.of_forall hfNonneg)
      (Filter.Eventually.of_forall (fun _ h => hSub h))
  have hSum : (∫ t in Set.Icc (0 : ℝ) 1, f t) =
      ∑ d ∈ dyadicStepSet k, ∫ t in Set.Icc (0 : ℝ) 1, dyadicStepEnergy n d H t := by
    exact integral_finsetSum _ (fun d _ => (dyadicStepEnergy_continuous n d H).continuousOn.integrableOn_Icc)
  have hHR : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc
    _ = 4096 / (H : ℝ)^2 * (y * (H : ℝ)^2 / 4096 * volume.real D) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hMass.trans (hMono.trans hSum.le)) (by positivity)

theorem dyadicStepReturns_mass_of_variance {C : ℝ} (hVariance : DyadicStepVarianceInput C)
    {n k H : ℕ} {y : ℝ} {D : Set ℝ} (hn : 6 ≤ n) (hEven : Even n) (hH : 0 < H)
    (hD : MeasurableSet D) (hSub : D ⊆ Set.Icc 0 1)
    (hWindow : ∀ d ∈ dyadicStepSet k, d * H ≤ n / 2)
    (hReturns : ∀ t ∈ D, DyadicStepReturns k H t)
    (hCentered : ∀ t ∈ D, ∀ d ∈ dyadicStepSet k,
      y / 1024 ≤ ‖dyadicStepMangoldt n t - dyadicStepModel n d t‖ ^ 2) :
    y * volume.real D ≤
      4096 * C * n * (1 + Real.log (n : ℝ)) ^ 4 * ((dyadicStepSet k).card : ℝ) / H := by
  have hHR : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc
    _ ≤ 4096 / (H : ℝ)^2 * ∑ d ∈ dyadicStepSet k,
        ∫ t in Set.Icc (0 : ℝ) 1, dyadicStepEnergy n d H t :=
      dyadicStepReturns_mass hH hD hSub hReturns hCentered
    _ ≤ 4096 / (H : ℝ)^2 * ∑ _d ∈ dyadicStepSet k,
        (C * n * (H : ℝ) * (1 + Real.log (n : ℝ))^4) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum (fun d hd => hVariance n hn hEven d H (dyadicStepSet_bounds hd).1 hH
          (hWindow d hd))) (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      field_simp

theorem dyadicStepReturns_arc_mass {k H : ℕ} {y B : ℝ} {D : Set ℝ}
    (hy : 0 ≤ y) (hSub : D ⊆ Set.Icc 0 1)
    (hReturns : ∀ t ∈ D, DyadicStepReturns k H t)
    (hBudget : ∀ d ∈ dyadicStepSet k, y * volume.real (D ∩ dyadicStepArc d H) ≤ B) :
    y * volume.real D ≤ ((dyadicStepSet k).card : ℝ) * B := by
  let S (d : ℕ) := D ∩ dyadicStepArc d H
  have hFinite (d : ℕ) : volume (S d) ≠ ⊤ :=
    ((measure_mono ((Set.inter_subset_left : S d ⊆ D).trans hSub)).trans_lt measure_Icc_lt_top).ne
  have hU : D ⊆ ⋃ d ∈ dyadicStepSet k, S d := by
    intro t ht
    obtain ⟨d, hd, hArc⟩ := hReturns t ht
    exact Set.mem_iUnion₂.mpr ⟨d, hd, ht, hArc⟩
  have hM : volume.real D ≤ ∑ d ∈ dyadicStepSet k, volume.real (S d) := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun d _ => hFinite d)]
    apply ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun d _ => hFinite d))
    exact (measure_mono hU).trans (measure_biUnion_finset_le _ _)
  calc
    _ ≤ y * ∑ d ∈ dyadicStepSet k, volume.real (S d) :=
      mul_le_mul_of_nonneg_left hM hy
    _ = ∑ d ∈ dyadicStepSet k, y * volume.real (S d) := mul_sum _ _ _
    _ ≤ ∑ _d ∈ dyadicStepSet k, B := sum_le_sum hBudget
    _ = _ := by simp

def dyadicStepLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def dyadicStepBitDepth (n : ℕ) : ℕ := Nat.log 2 (dyadicStepLength n ^ 10) + 4

def dyadicStepArcHeight (n : ℕ) : ℕ := 2 ^ (Nat.log 2 (dyadicStepLength n ^ 10) + 1)

theorem dyadicStepBitDepth_spec (n : ℕ) :
    2 ^ dyadicStepBitDepth n = 8 * dyadicStepArcHeight n := by
  unfold dyadicStepBitDepth dyadicStepArcHeight
  rw [show Nat.log 2 (dyadicStepLength n ^ 10) + 4 =
    3 + (Nat.log 2 (dyadicStepLength n ^ 10) + 1) by omega, pow_add]
  norm_num

theorem dyadicStepArcHeight_bounds (n : ℕ) :
    0 < dyadicStepArcHeight n ∧
      dyadicStepLength n ^ 10 ≤ dyadicStepArcHeight n ∧
      dyadicStepArcHeight n ≤ 2 * dyadicStepLength n ^ 10 := by
  have hk : 0 < dyadicStepLength n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨by unfold dyadicStepArcHeight; positivity, ?_, ?_⟩
  · exact (Nat.lt_pow_succ_log_self (by decide) _).le
  · unfold dyadicStepArcHeight
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (pow_ne_zero _ hk.ne'))

private theorem tendsto_dyadicStepLength : Tendsto dyadicStepLength atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (2 ^ (2 * b) : ℕ)] with n hn
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hn
  have h := le_max_right 1 (Nat.log 2 n / 2)
  unfold dyadicStepLength
  omega

theorem eventually_dyadicStepBitDepth_le_length :
    ∀ᶠ n : ℕ in atTop, dyadicStepBitDepth n ≤ dyadicStepLength n := by
  have hLimit := tendsto_pow_const_div_const_pow_of_one_lt 10 (r := 2) (by norm_num)
  have hSmall := hLimit (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
  filter_upwards [tendsto_dyadicStepLength.eventually hSmall] with n hn
  let k := dyadicStepLength n
  have hkn : 16 * k ^ 10 < 2 ^ k := by
    have hknR : 16 * (k : ℝ)^10 < 2 ^ k := by
      have h : (k : ℝ)^10 < (1 / 16 : ℝ) * 2 ^ k :=
        (div_lt_iff₀ (by positivity)).mp hn
      linarith only [h]
    exact_mod_cast hknR
  have hBound : 2 ^ dyadicStepBitDepth n ≤ 2 ^ k := calc
    _ = 8 * dyadicStepArcHeight n := dyadicStepBitDepth_spec n
    _ ≤ 8 * (2 * k ^ 10) := Nat.mul_le_mul_left _ (dyadicStepArcHeight_bounds n).2.2
    _ = 16 * k ^ 10 := by ring
    _ ≤ _ := hkn.le
  exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).le_iff_le.mp hBound

theorem eventually_dyadicStepWindow_fits :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ dyadicStepSet (dyadicStepLength n),
      d * dyadicStepArcHeight n ≤ n / 2 := by
  filter_upwards [eventually_dyadicStepBitDepth_le_length, eventually_ge_atTop (4 : ℕ)]
    with n hr hn
  intro d hd
  let k := dyadicStepLength n
  have hlog := Nat.le_log_of_pow_le (x := 2) (by decide : 1 < (2 : ℕ)) hn
  have hk : 2 * k ≤ Nat.log 2 n := by
    unfold k dyadicStepLength
    omega
  have hPow : 2 ^ (2 * k) ≤ n :=
    (Nat.pow_le_pow_right (by decide) hk).trans (Nat.pow_log_le_self _ (by omega))
  have hH : 2 * dyadicStepArcHeight n ≤ 2 ^ k := calc
    _ ≤ 8 * dyadicStepArcHeight n := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ dyadicStepBitDepth n := (dyadicStepBitDepth_spec n).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hr
  have h := Nat.mul_le_mul (dyadicStepSet_bounds hd).2 hH
  rw [← pow_add, ← two_mul k] at h
  have ht := h.trans hPow
  rw [show d * (2 * dyadicStepArcHeight n) = 2 * (d * dyadicStepArcHeight n) by ring] at ht
  omega

theorem eventually_dyadicStep_window_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ dyadicStepSet (dyadicStepLength n),
      (d : ℝ) ≤ Real.sqrt n ∧ d * (8 * dyadicStepArcHeight n) ≤ n := by
  filter_upwards [eventually_dyadicStepBitDepth_le_length, eventually_ge_atTop (4 : ℕ)]
    with n hr hn
  intro d hd
  let k := dyadicStepLength n
  have hlog := Nat.le_log_of_pow_le (x := 2) (by decide : 1 < (2 : ℕ)) hn
  have hk : 2 * k ≤ Nat.log 2 n := by
    unfold k dyadicStepLength
    omega
  have hPow : 2 ^ (2 * k) ≤ n :=
    (Nat.pow_le_pow_right (by decide) hk).trans (Nat.pow_log_le_self _ (by omega))
  have hdB : d ≤ 2 ^ k := (dyadicStepSet_bounds hd).2
  have hH : 8 * dyadicStepArcHeight n ≤ 2 ^ k := by
    rw [← dyadicStepBitDepth_spec]
    exact Nat.pow_le_pow_right (by decide) hr
  have hProd := Nat.mul_le_mul hdB hH
  have hSq := Nat.mul_le_mul hdB hdB
  rw [← pow_add, ← two_mul k] at hProd hSq
  refine ⟨?_, hProd.trans hPow⟩
  have hsR : (d : ℝ) * d ≤ n := by exact_mod_cast hSq.trans hPow
  have hroot := Real.sq_sqrt (Nat.cast_nonneg n)
  nlinarith [Real.sqrt_nonneg (n : ℝ), show (0 : ℝ) ≤ d from Nat.cast_nonneg d]

private theorem dyadicStep_log_le {n : ℕ} (hn : 0 < n) :
    1 + Real.log n ≤ 6 * (dyadicStepLength n : ℝ) := by
  let k := dyadicStepLength n
  have hk : 1 ≤ k := le_max_left _ _
  have h' := le_max_right 1 (Nat.log 2 n / 2)
  have hx : Nat.log 2 n + 1 ≤ 2 * k + 2 := by unfold k dyadicStepLength; omega
  have hN : (n : ℝ) ≤ (2 : ℝ) ^ (2 * k + 2) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) n).le.trans
      (Nat.pow_le_pow_right (by decide) hx)
  have hLog := Real.log_le_log (Nat.cast_pos.mpr hn) hN
  rw [Real.log_pow] at hLog
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ ((2 * k + 2 : ℕ) : ℝ))
  push_cast at hLog h
  linarith only [hLog, hkr, h]

theorem eventually_dyadicStep_arc_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ), 0 ≤ y → D ⊆ Set.Icc 0 1 →
      (∀ t ∈ D, DyadicStepReturns (dyadicStepLength n) (dyadicStepArcHeight n) t) →
      (∀ d ∈ dyadicStepSet (dyadicStepLength n),
        y * volume.real (D ∩ dyadicStepArc d (dyadicStepArcHeight n)) ≤
          C * n * (1 + Real.log (n : ℝ)) ^ 5 / (dyadicStepArcHeight n : ℝ)) →
      y * volume.real D ≤ ε * n / (1 + Real.log (n : ℝ)) ^ 2 := by
  let B := 4 * (6 : ℝ)^7 * C / ε
  have hGrow := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    tendsto_dyadicStepLength).eventually_ge_atTop B
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow] with n hn hKN
  intro y D hy hSub hReturn hPiece
  let k : ℝ := dyadicStepLength n
  let H : ℝ := dyadicStepArcHeight n
  let L := 1 + Real.log (n : ℝ)
  have hk : 1 ≤ k := by dsimp only [k]; exact_mod_cast le_max_left 1 (Nat.log 2 n / 2)
  have hH : 0 < H := Nat.cast_pos.mpr (dyadicStepArcHeight_bounds n).1
  have hHlow : k ^ 10 ≤ H := by
    dsimp only [k, H]
    exact_mod_cast (dyadicStepArcHeight_bounds n).2.1
  have hL : 0 < L := by
    dsimp only [L]
    linarith [Real.log_natCast_nonneg n]
  have hLk : L ≤ 6 * k := dyadicStep_log_le hn
  have hCard : ((dyadicStepSet (dyadicStepLength n)).card : ℝ) ≤ (2 * k) ^ 2 := by
    have hCard' : ((dyadicStepSet (dyadicStepLength n)).card : ℝ) ≤ (k + 1)^2 := by
      dsimp only [k]
      exact_mod_cast dyadicStepSet_card_le (dyadicStepLength n)
    exact hCard'.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hk]) _)
  have hMass := dyadicStepReturns_arc_mass hy hSub hReturn hPiece
  apply (le_div_iff₀ (pow_pos hL 2)).mpr
  calc
    _ ≤ ((dyadicStepSet (dyadicStepLength n)).card : ℝ) *
        (C * n * L^5 / H) * L^2 := mul_le_mul_of_nonneg_right hMass (by positivity)
    _ = (((dyadicStepSet (dyadicStepLength n)).card : ℝ) * (C * n) * L^7) / H := by ring
    _ ≤ ((2 * k)^2 * (C * n) * (6 * k)^7) / k^10 := by gcongr
    _ = (4 * (6 : ℝ)^7 * C / k) * n := by field_simp; ring
    _ ≤ ε * n := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      have h := (div_le_iff₀ hε).mp hKN
      exact (div_le_iff₀ (by positivity : 0 < k)).mpr (by simpa [mul_comm] using h)

/-- Near-root peak sets with a repeated binary word, with a local estimate
on each step arc as the remaining input. The virtual index zero represents
the word consisting entirely of zeros. -/
theorem eventually_dyadicStep_residual_arc_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      (∀ t ∈ D, ∃ i j, i < j ∧ j ≤ dyadicStepLength n ∧
          dyadicStepWord (dyadicStepBitDepth n) i t = dyadicStepWord (dyadicStepBitDepth n) j t) →
      (∀ d ∈ dyadicStepSet (dyadicStepLength n),
        y * volume.real (D ∩ dyadicStepArc d (dyadicStepArcHeight n)) ≤
          C * n * (1 + Real.log (n : ℝ)) ^ 5 / (dyadicStepArcHeight n : ℝ)) →
      y * volume.real D ≤ ε * n / (1 + Real.log (n : ℝ)) ^ 2 := by
  filter_upwards [eventually_dyadicStep_arc_le hC hε] with n hBound
  intro y D hy hD _ hWord hStep
  refine hBound y D ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hy) hD ?_ hStep
  intro t ht
  obtain ⟨i, j, hij, hj, hw⟩ := hWord t ht
  exact dyadicStepReturns_of_same_word (dyadicStepArcHeight_bounds n).1
    (dyadicStepBitDepth_spec n).symm.le hij hj hw

/-- A local result stated for arbitrary measurable peaks inside a single step
arc can be summed over every different step in the binary-word cover. -/
theorem eventually_dyadicStep_residual_returns_le_of_uniform {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hLocal : ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      ∀ d ∈ dyadicStepSet (dyadicStepLength n), D ⊆ dyadicStepArc d (dyadicStepArcHeight n) →
      y * volume.real D ≤ C * n * (1 + Real.log (n : ℝ)) ^ 5 / (dyadicStepArcHeight n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      (∀ t ∈ D, DyadicStepReturns (dyadicStepLength n) (dyadicStepArcHeight n) t) →
      y * volume.real D ≤ ε * n / (1 + Real.log (n : ℝ)) ^ 2 := by
  filter_upwards [eventually_dyadicStep_arc_le hC hε, hLocal] with n hBudget hPiece
  intro y D hy hD hSubset hPeak hReturn
  refine hBudget y D ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hy) hSubset hReturn ?_
  intro d hd
  exact hPiece y (D ∩ dyadicStepArc d (dyadicStepArcHeight n)) hy
    (hD.inter (measurableSet_dyadicStepArc _ _)) (fun _ ht => hSubset ht.1)
    (fun t ht => hPeak t ht.1) d hd (fun _ ht => ht.2)

theorem eventually_dyadicStep_residual_arc_le_of_uniform {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hLocal : ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      ∀ d ∈ dyadicStepSet (dyadicStepLength n), D ⊆ dyadicStepArc d (dyadicStepArcHeight n) →
      y * volume.real D ≤ C * n * (1 + Real.log (n : ℝ)) ^ 5 / (dyadicStepArcHeight n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ) ^ (1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D → D ⊆ Set.Icc 0 1 →
      HasNearRootResidualPeaks n y D →
      (∀ t ∈ D, ∃ i j, i < j ∧ j ≤ dyadicStepLength n ∧
          dyadicStepWord (dyadicStepBitDepth n) i t = dyadicStepWord (dyadicStepBitDepth n) j t) →
      y * volume.real D ≤ ε * n / (1 + Real.log (n : ℝ)) ^ 2 := by
  filter_upwards [eventually_dyadicStep_residual_returns_le_of_uniform hC hε hLocal] with n hBudget
  intro y D hy hD hSubset hPeak hWord
  refine hBudget y D hy hD hSubset hPeak ?_
  intro t ht
  obtain ⟨i, j, hij, hj, hw⟩ := hWord t ht
  exact dyadicStepReturns_of_same_word (dyadicStepArcHeight_bounds n).1
    (dyadicStepBitDepth_spec n).symm.le hij hj hw

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.dyadicStepReturns_mass_of_variance
#print axioms Goldbach.PrivateResearch.dyadicStepReturns_of_ones_word
#print axioms Goldbach.PrivateResearch.eventually_dyadicStep_residual_arc_le
#print axioms Goldbach.PrivateResearch.eventually_dyadicStep_residual_arc_le_of_uniform
