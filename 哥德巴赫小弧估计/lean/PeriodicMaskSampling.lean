module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith

public section

open Finset MeasureTheory
open scoped BigOperators

namespace Goldbach.PrivateResearch

/-- Extending from the left endpoint to the next full period costs at most
one period in the upper bound for the integral. -/
theorem periodic_interval_integral_le {p : ℕ} (hp : 0 < p) {F : ℝ → ℝ}
    (hFc : Continuous F) (hFn : ∀ t, 0 ≤ F t) (hPer : Function.Periodic F (1 / (p : ℝ)))
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, F t) ≤ (b - a + 1 / (p : ℝ)) * (∫ t in (0 : ℝ)..1, F t) := by
  let T : ℝ := 1 / (p : ℝ)
  let m : ℤ := ⌈(b - a) * (p : ℝ)⌉
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hInt (u v : ℝ) : IntervalIntegrable F volume u v := hFc.intervalIntegrable u v
  have hPeriods (k : ℤ) (u : ℝ) :
      (∫ t in u..u + (k : ℝ) * T, F t) =
        (k : ℝ) * (∫ t in (0 : ℝ)..T, F t) := by
    have h := hPer.intervalIntegral_add_zsmul_eq k u hInt
    rw [hPer.intervalIntegral_add_eq u 0] at h
    simpa only [T, zero_add, zsmul_eq_mul] using h
  have hOne : (p : ℝ) * T = 1 := by
    change (p : ℝ) * (1 / (p : ℝ)) = 1
    rw [← mul_div_assoc, mul_one, div_self hpR.ne']
  have hUnit : (∫ t in (0 : ℝ)..T, F t) =
      (∫ t in (0 : ℝ)..1, F t) / (p : ℝ) := by
    apply (eq_div_iff hpR.ne').mpr
    simpa only [Int.cast_natCast, hOne, zero_add, mul_comm] using
      (hPeriods (p : ℤ) 0).symm
  have hEndpoint : b ≤ a + (m : ℝ) * T := by
    have hm : (b - a) * (p : ℝ) ≤ (m : ℝ) := Int.le_ceil _
    have h := (le_div_iff₀ hpR).mpr hm
    rw [div_eq_mul_one_div] at h
    change b - a ≤ (m : ℝ) * T at h
    linarith only [h]
  have hLength : (m : ℝ) / (p : ℝ) ≤ b - a + 1 / (p : ℝ) := by
    apply (div_le_iff₀ hpR).mpr
    rw [add_mul, div_mul_cancel₀ 1 hpR.ne']
    exact (Int.ceil_lt_add_one ((b - a) * (p : ℝ))).le
  have hNonneg : 0 ≤ (∫ t in (0 : ℝ)..1, F t) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => hFn t)
  calc
    _ ≤ ∫ t in a..a + (m : ℝ) * T, F t :=
      intervalIntegral.integral_mono_interval le_rfl hab hEndpoint
        (ae_of_all _ hFn) (hInt _ _)
    _ = ((m : ℝ) / (p : ℝ)) * (∫ t in (0 : ℝ)..1, F t) := by
      rw [hPeriods, hUnit, ← mul_div_assoc, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right hLength hNonneg

/-- Sampling on a finite disjoint union of intervals. The almost-everywhere
representation allows arbitrary choices of included endpoints. -/
theorem periodic_mask_integral_le {p : ℕ} (hp : 0 < p) {F : ℝ → ℝ}
    (hFc : Continuous F) (hFn : ∀ t, 0 ≤ F t) (hPer : Function.Periodic F (1 / (p : ℝ)))
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ s, a i ≤ b i)
    (hDis : Set.PairwiseDisjoint (↑s : Set ι) (fun i => Set.Ioc (a i) (b i)))
    {H : Set ℝ} (hEq : H =ᵐ[volume] (⋃ i ∈ s, Set.Ioc (a i) (b i))) :
    (∫ t in H, F t) ≤
      (volume.real H + (s.card : ℝ) / (p : ℝ)) * (∫ t in (0 : ℝ)..1, F t) := by
  have hMeas : volume.real H = ∑ i ∈ s, (b i - a i) := by
    rw [measureReal_congr hEq,
      measureReal_biUnion_finset hDis (fun _ _ => measurableSet_Ioc)
        (fun _ _ => measure_Ioc_lt_top.ne)]
    exact Finset.sum_congr rfl (fun i hi => Real.volume_real_Ioc_of_le (hab i hi))
  rw [setIntegral_congr_set hEq,
    integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) hDis
      (fun i _ => (hFc.intervalIntegrable (μ := volume) (a i) (b i)).1)]
  calc
    _ ≤ ∑ i ∈ s, (b i - a i + 1 / (p : ℝ)) * (∫ t in (0 : ℝ)..1, F t) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (intervalIntegral.integral_of_le (hab i hi)).symm.trans_le
        (periodic_interval_integral_le hp hFc hFn hPer (hab i hi))
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hMeas]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.periodic_mask_integral_le
