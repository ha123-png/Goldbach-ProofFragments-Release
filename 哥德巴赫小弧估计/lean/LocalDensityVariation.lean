module

public import PeriodicCellOccupancy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- A small subset of an interval samples at most its density times the
full integral, with an error proportional to an oscillation bound. -/
theorem setIntegral_le_of_local_density_and_oscillation {a b δ Δ : ℝ}
    (hab : a < b) {H : Set ℝ} (hH : MeasurableSet H) (hSub : H ⊆ Set.Ioc a b)
    {F : ℝ → ℝ} (hFc : Continuous F) (hFn : ∀ t, 0 ≤ F t)
    (hMass : volume.real H ≤ δ * (b-a)) (hΔ : 0 ≤ Δ)
    (hOsc : ∀ x ∈ Set.Ioc a b, ∀ y ∈ Set.Icc a b, F x ≤ F y + Δ) :
    (∫ x in H, F x) ≤ δ * (∫ x in a..b, F x) + (δ * (b-a)) * Δ := by
  let M : ℝ := (∫ x in a..b, F x) / (b-a) + Δ
  have hLen : 0 < b-a := sub_pos.mpr hab
  have hInt : IntervalIntegrable F volume a b := hFc.intervalIntegrable a b
  have hConst (c : ℝ) : IntervalIntegrable (fun _ => c) volume a b :=
    intervalIntegrable_const
  have hAvg (x : ℝ) (hx : x ∈ H) : F x ≤ M := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (hConst (F x)) (hInt.add (hConst Δ)) (fun y hy => hOsc x (hSub hx) y hy)
    rw [intervalIntegral.integral_add hInt (hConst Δ),
      intervalIntegral.integral_const, intervalIntegral.integral_const] at h
    simp only [smul_eq_mul] at h
    change F x ≤ (∫ y in a..b, F y) / (b-a) + Δ
    apply (sub_le_iff_le_add).mp
    apply (le_div_iff₀ hLen).mpr
    rw [sub_mul]
    linarith only [h, mul_comm (b-a) (F x), mul_comm (b-a) Δ]
  have hM : 0 ≤ M := add_nonneg
    (div_nonneg (intervalIntegral.integral_nonneg hab.le (fun x _ => hFn x)) hLen.le) hΔ
  calc
    _ ≤ ∫ x in H, M :=
      setIntegral_mono_on (hInt.1.mono_set hSub) ((hConst M).1.mono_set hSub) hH hAvg
    _ = volume.real H * M := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (δ * (b-a)) * M := mul_le_mul_of_nonneg_right hMass hM
    _ = _ := by
      dsimp only [M]
      field_simp [hLen.ne']

/-- The integral of the absolute derivative controls any difference of
values on a fixed interval. -/
theorem abs_sub_le_interval_integral_abs_derivative {F F' : ℝ → ℝ}
    (hF'c : Continuous F') (hDeriv : ∀ x, HasDerivAt F (F' x) x)
    {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |F x - F y| ≤ ∫ t in a..b, |F' t| := by
  have hShort (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
      |F v - F u| ≤ ∫ t in a..b, |F' t| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hDeriv t) (hF'c.intervalIntegrable u v)]
    exact (intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_interval hu huv hv
        (ae_of_all _ (fun t => abs_nonneg (F' t))) (hF'c.abs.intervalIntegrable a b))
  rcases le_total y x with h | h
  · exact hShort y x hy.1 hx.2 h
  · rw [abs_sub_comm]
    exact hShort x y hx.1 hy.2 h

/-- The single-interval local density bound with a continuous derivative. -/
theorem setIntegral_le_of_local_density_and_variation {a b δ : ℝ}
    (hab : a < b) {H : Set ℝ} (hH : MeasurableSet H) (hSub : H ⊆ Set.Ioc a b)
    {F F' : ℝ → ℝ} (hF'c : Continuous F') (hDeriv : ∀ x, HasDerivAt F (F' x) x)
    (hFn : ∀ t, 0 ≤ F t) (hMass : volume.real H ≤ δ * (b-a)) :
    (∫ x in H, F x) ≤
      δ * (∫ x in a..b, F x) + (δ * (b-a)) * (∫ x in a..b, |F' x|) := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hDeriv t).continuousAt)
  apply setIntegral_le_of_local_density_and_oscillation hab hH hSub hFc hFn hMass
    (intervalIntegral.integral_nonneg hab.le (fun t _ => abs_nonneg (F' t)))
  intro x hx y hy
  have h : F x - F y ≤ ∫ t in a..b, |F' t| :=
    (le_abs_self _).trans
      (abs_sub_le_interval_integral_abs_derivative hF'c hDeriv (Set.Ioc_subset_Icc_self hx) hy)
  linarith only [h]

/-- A uniform density bound on the equal cells of a unit mesh controls the
integral of a nonnegative function by its full mass and total variation. -/
theorem setIntegral_le_of_grid_density_and_variation {K : ℕ} (hK : 0 < K) {δ : ℝ}
    {H : Set ℝ} (hH : MeasurableSet H) (hSub : H ⊆ Set.Ioc (0 : ℝ) 1)
    {F F' : ℝ → ℝ} (hF'c : Continuous F') (hDeriv : ∀ x, HasDerivAt F (F' x) x)
    (hFn : ∀ t, 0 ≤ F t)
    (hMass : ∀ i < K, volume.real (H ∩ periodCell K i) ≤ δ * (1 / (K : ℝ))) :
    (∫ x in H, F x) ≤
      δ * (∫ x in (0 : ℝ)..1, F x) + (δ * (1 / (K : ℝ))) * (∫ x in (0 : ℝ)..1, |F' x|) := by
  let a (i : ℕ) : ℝ := (i : ℝ) / (K : ℝ)
  have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have ha0 : a 0 = 0 := by simp [a]
  have haK : a K = 1 := div_self hKR.ne'
  have hLen (i : ℕ) : a (i+1) - a i = 1 / (K : ℝ) := by
    simp only [a, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  have hMono (i : ℕ) : a i < a (i+1) := sub_pos.mp ((hLen i).trans_gt (one_div_pos.mpr hKR))
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hDeriv t).continuousAt)
  have hIndicator (u v : ℝ) : IntervalIntegrable (H.indicator F) volume u v :=
    ⟨(hFc.intervalIntegrable u v).1.indicator hH, (hFc.intervalIntegrable u v).2.indicator hH⟩
  have hMaskLocal {u v : ℝ} (huv : u ≤ v) :
      (∫ x in u..v, H.indicator F x) = ∫ x in H ∩ Set.Ioc u v, F x := by
    rw [intervalIntegral.integral_of_le huv, integral_indicator hH, Measure.restrict_restrict hH]
  have hMask :
      (∫ x in H, F x) = ∑ i ∈ Finset.range K, ∫ x in H ∩ periodCell K i, F x := by
    calc
      _ = ∫ x in (0 : ℝ)..1, H.indicator F x := by
        rw [hMaskLocal zero_le_one, Set.inter_eq_left.mpr hSub]
      _ = ∑ i ∈ Finset.range K, ∫ x in a i..a (i+1), H.indicator F x := by
        simpa only [ha0, haK] using
          (intervalIntegral.sum_integral_adjacent_intervals (a := a)
            (n := K) (fun i _ => hIndicator (a i) (a (i+1)))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hMaskLocal (hMono i).le]
        rfl
  have hSum (f : ℝ → ℝ) (hf : Continuous f) :
      (∑ i ∈ Finset.range K, ∫ x in a i..a (i+1), f x) = ∫ x in (0 : ℝ)..1, f x := by
    simpa only [ha0, haK] using
      intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := K)
        (fun i _ => hf.intervalIntegrable (μ := volume) (a i) (a (i+1)))
  rw [hMask]
  calc
    _ ≤ ∑ i ∈ Finset.range K, (δ * (∫ x in a i..a (i+1), F x) +
          (δ * (1 / (K : ℝ))) * (∫ x in a i..a (i+1), |F' x|)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hCell : MeasurableSet (periodCell K i) := measurableSet_Ioc
      have hCellMass : volume.real (H ∩ periodCell K i) ≤ δ * (a (i+1)-a i) := by
        rw [hLen i]
        exact hMass i (Finset.mem_range.mp hi)
      have hLocal := setIntegral_le_of_local_density_and_variation
        (hMono i) (hH.inter hCell) Set.inter_subset_right hF'c hDeriv hFn hCellMass
      rwa [hLen i] at hLocal
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hSum F hFc,
        hSum (fun x => |F' x|) hF'c.abs]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.setIntegral_le_of_grid_density_and_variation
