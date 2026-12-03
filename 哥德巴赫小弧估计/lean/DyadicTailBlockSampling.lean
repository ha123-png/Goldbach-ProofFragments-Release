import RationalGridIntervalSampling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace Goldbach.PrivateResearch

noncomputable def integerFrequencyEnergy {ι : Type*}
    (S : Finset ι) (k : ι → ℤ) (c : ι → ℂ) (t : ℝ) : ℝ :=
  ‖∑ i ∈ S, c i * integerFourierPhase (k i) t‖ ^ 2

private theorem integerPhase_add_time (k : ℤ) (t u : ℝ) :
    integerFourierPhase k (t + u) = integerFourierPhase k t * integerFourierPhase k u := by
  unfold integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integerPhase_periodic_one (k : ℤ) : Function.Periodic (integerFourierPhase k) 1 := by
  intro t
  rw [integerPhase_add_time]
  have hOne : integerFourierPhase k 1 = 1 := by
    rw [integerFourierPhase, ← Complex.exp_int_mul_two_pi_mul_I k]
    congr 1
    push_cast
    ring
  rw [hOne, mul_one]

private theorem integerPhase_mul_conj (k l : ℤ) (t : ℝ) :
    integerFourierPhase k t * conj (integerFourierPhase l t) =
      integerFourierPhase (k - l) t := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integerFrequencyEnergy_eq_pairs {ι : Type*}
    (S : Finset ι) (k : ι → ℤ) (c : ι → ℂ) (t : ℝ) :
    integerFrequencyEnergy S k c t =
      (∑ i ∈ S, ∑ l ∈ S, c i * conj (c l) * integerFourierPhase (k i - k l) t).re := by
  have h :
      (↑(integerFrequencyEnergy S k c t) : ℂ) =
        ∑ i ∈ S, ∑ l ∈ S, c i * conj (c l) * integerFourierPhase (k i - k l) t := by
    simp only [integerFrequencyEnergy, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    rw [map_mul, mul_mul_mul_comm, integerPhase_mul_conj]
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

/-- Distinct residues of the integer frequencies give exact mean energy
on every translate of the complete grid. -/
theorem integerFrequencyEnergy_grid_mean_eq {ι : Type*} {Q : ℕ} (hQ : 0 < Q)
    (S : Finset ι) (k : ι → ℤ) (c : ι → ℂ)
    (hDistinct : ∀ i ∈ S, ∀ l ∈ S, Int.ModEq (Q : ℤ) (k i) (k l) → i = l) (β : ℝ) :
    (∑ a ∈ range Q, integerFrequencyEnergy S k c (β + (a : ℝ) / Q)) / (Q : ℝ) =
      ∑ i ∈ S, ‖c i‖ ^ 2 := by
  classical
  let : NeZero Q := ⟨hQ.ne'⟩
  have hPair (i : ι) (hi : i ∈ S) (l : ι) (hl : l ∈ S) :
      (∑ a ∈ range Q, (c i * conj (c l) *
        integerFourierPhase (k i - k l) (β + (a : ℝ) / Q)).re) =
        if i = l then (Q : ℝ) * ‖c i‖ ^ 2 else 0 := by
    rw [← Complex.re_sum]
    simp_rw [integerPhase_add_time, ← mul_assoc]
    rw [← mul_sum, sum_grid_integerFourierPhase Q hQ]
    by_cases hil : i = l
    · subst l
      simp only [sub_self, Int.cast_zero, ite_true, integerFourierPhase,
        mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    · have hd : ((k i - k l : ℤ) : ZMod Q) ≠ 0 := by
        rw [Int.cast_sub]
        exact sub_ne_zero.mpr (fun he => hil (hDistinct i hi l hl
          (ZMod.intCast_eq_intCast_iff.mp he)))
      simp only [ite_eq_right hil, ite_eq_right hd, mul_zero, Complex.zero_re]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hQ.ne')).mpr
  rw [mul_comm, mul_sum]
  simp only [integerFrequencyEnergy_eq_pairs, Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm, sum_congr rfl (fun l hl => hPair i hi l hl)]
  simp only [sum_ite_eq, ite_eq_left hi]

/-- A measurable weight periodic on the grid scale keeps just the coefficient
energy on a full period when the frequencies have distinct residues. -/
theorem integerFrequencyEnergy_weighted_integral_eq {ι : Type*} {Q : ℕ} (hQ : 0 < Q)
    (S : Finset ι) (k : ι → ℤ) (c : ι → ℂ)
    (hDistinct : ∀ i ∈ S, ∀ l ∈ S, Int.ModEq (Q : ℤ) (k i) (k l) → i = l)
    {w : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1)
    (hwPer : Function.Periodic w (1 / (Q : ℝ))) :
    (∫ t in (0 : ℝ)..1, w t * integerFrequencyEnergy S k c t) =
      (∫ t in (0 : ℝ)..1, w t) * (∑ i ∈ S, ‖c i‖ ^ 2) := by
  let V := integerFrequencyEnergy S k c
  have hV : Continuous V := by
    unfold V integerFrequencyEnergy integerFourierPhase
    fun_prop
  have hV0 (t : ℝ) : 0 ≤ V t := sq_nonneg _
  have hVP : Function.Periodic V 1 := by
    intro t
    have hPhase (i : ι) :
        integerFourierPhase (k i) (t + 1) = integerFourierPhase (k i) t :=
      integerPhase_periodic_one (k i) t
    simp only [V, integerFrequencyEnergy, hPhase]
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hUnit : (Q : ℝ) * (1 / (Q : ℝ)) = 1 := by rw [one_div, mul_inv_cancel₀ hQ0]
  have hwP : Function.Periodic w 1 := by simpa only [hUnit] using hwPer.nat_mul Q
  have hPoint (a : ℕ) (t : ℝ) : w (t + (a : ℝ) / Q) = w t := by
    simpa only [mul_one_div] using (hwPer.nat_mul a) t
  have hShift (a : ℕ) :
      (∫ t in (0 : ℝ)..1, w t * V (t + (a : ℝ) / Q)) =
        ∫ t in (0 : ℝ)..1, w t * V t := by
    let F (t : ℝ) := w t * V t
    have hFP : Function.Periodic F 1 := fun t => congrArg₂ (· * ·) (hwP t) (hVP t)
    calc
      _ = ∫ t in (0 : ℝ)..1, F (t + (a : ℝ) / Q) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [F, hPoint]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right]
        simpa only [zero_add, add_comm (1 : ℝ)] using hFP.intervalIntegral_add_eq ((a : ℝ) / Q) 0
  have hInt (a : ℕ) :
      IntervalIntegrable (fun t => w t * V (t + (a : ℝ) / Q)) volume 0 1 := by
    have hVc : Continuous (fun t : ℝ => V (t + (a : ℝ) / Q)) :=
      hV.comp (continuous_id.add continuous_const)
    rw [intervalIntegrable_iff]
    refine ((hVc.intervalIntegrable (μ := volume) 0 1).def').mono_nonneg
      (hw.mul hVc.measurable).aestronglyMeasurable
      (ae_of_all _ fun t => mul_nonneg (hw0 t) (hV0 _)) ?_
    exact ae_of_all _ fun t => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw1 t) (hV0 (t + (a : ℝ) / Q))
  calc
    (∫ t in (0 : ℝ)..1, w t * V t) =
        (∑ a ∈ range Q, ∫ t in (0 : ℝ)..1, w t * V (t + (a : ℝ) / Q)) / (Q : ℝ) := by
      simp only [hShift, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hQ0]
    _ = (∫ t in (0 : ℝ)..1, w t * ((∑ a ∈ range Q, V (t + (a : ℝ) / Q)) / (Q : ℝ))) := by
      simp only [← mul_div_assoc, mul_sum, intervalIntegral.integral_div]
      rw [intervalIntegral.integral_finsetSum (s := range Q)
        (f := fun (a : ℕ) (t : ℝ) => w t * V (t + (a : ℝ) / Q))
        (fun a _ => hInt a)]
    _ = _ := by
      simp only [V, integerFrequencyEnergy_grid_mean_eq hQ S k c hDistinct,
        intervalIntegral.integral_mul_const]

/-- A progression up to the order of its step in the grid has no aliases. -/
theorem grid_arithmeticProgression_distinct_residues {Q H d : ℕ} (hQ : 0 < Q)
    (hH : H ≤ Q / Q.gcd d) (b : ℤ) :
    ∀ i ∈ range H, ∀ l ∈ range H,
      Int.ModEq (Q : ℤ) (b + (d : ℤ) * i) (b + (d : ℤ) * l) → i = l := by
  intro i hi l hl hEq
  have hiH := mem_range.mp hi
  have hlH := mem_range.mp hl
  let a : ℤ := (l : ℤ) - i
  have hD : (Q : ℤ) ∣ (d : ℤ) * a := by
    rw [show (d : ℤ) * a = (b + (d : ℤ) * l) - (b + (d : ℤ) * i) by dsimp only [a]; ring]
    exact Int.modEq_iff_dvd.mp hEq
  have hg := Nat.gcd_pos_of_pos_left d hQ
  have hG : (Q : ℤ) ∣ ((Q.gcd d : ℕ) : ℤ) * a := by
    simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] using
      Int.dvd_gcd_mul_iff_dvd_mul.mpr hD
  have hFactor : ((Q.gcd d : ℕ) : ℤ) * ((Q / Q.gcd d : ℕ) : ℤ) = (Q : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d))
  have hA : ((Q / Q.gcd d : ℕ) : ℤ) ∣ a := by
    apply (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hg.ne' : ((Q.gcd d : ℕ) : ℤ) ≠ 0)).mp
    rw [hFactor]
    exact hG
  have hSmall : a.natAbs < H := by
    have hAbs : (a.natAbs : ℤ) < (H : ℤ) := by
      rcases le_total 0 a with ha | ha
      · rw [Int.natAbs_of_nonneg ha]
        dsimp only [a]
        omega
      · rw [Int.ofNat_natAbs_of_nonpos ha]
        dsimp only [a]
        omega
    exact_mod_cast hAbs
  have haz : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hA
    (by simpa only [Int.natAbs_natCast] using hSmall.trans_le hH)
  dsimp only [a] at haz
  omega

theorem dyadicAP_grid_mean_eq (j H d : ℕ) (hH : H ≤ (2 ^ j) / (2 ^ j).gcd d)
    (b : ℤ) (c : ℕ → ℂ) (β : ℝ) :
    (∑ a ∈ range (2 ^ j), integerFrequencyEnergy (range H) (fun i => b + (d : ℤ) * i) c
      (β + (a : ℝ) / ((2 ^ j : ℕ) : ℝ))) / ((2 ^ j : ℕ) : ℝ) =
      ∑ i ∈ range H, ‖c i‖ ^ 2 :=
  integerFrequencyEnergy_grid_mean_eq (pow_pos (by decide : 0 < (2 : ℕ)) j)
    (range H) _ c (grid_arithmeticProgression_distinct_residues (by positivity) hH b) β

theorem dyadicAP_weighted_integral_eq (j H d : ℕ) (hH : H ≤ (2 ^ j) / (2 ^ j).gcd d)
    (b : ℤ) (c : ℕ → ℂ) {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1)
    (hwPer : Function.Periodic w (1 / ((2 ^ j : ℕ) : ℝ))) :
    (∫ t in (0 : ℝ)..1, w t * integerFrequencyEnergy (range H) (fun i => b + (d : ℤ) * i) c t) =
      (∫ t in (0 : ℝ)..1, w t) * (∑ i ∈ range H, ‖c i‖ ^ 2) :=
  integerFrequencyEnergy_weighted_integral_eq (pow_pos (by decide : 0 < (2 : ℕ)) j)
    (range H) _ c (grid_arithmeticProgression_distinct_residues (by positivity) hH b) hw hw0 hw1 hwPer

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integerFrequencyEnergy_grid_mean_eq
#print axioms Goldbach.PrivateResearch.integerFrequencyEnergy_weighted_integral_eq
#print axioms Goldbach.PrivateResearch.dyadicAP_grid_mean_eq
#print axioms Goldbach.PrivateResearch.dyadicAP_weighted_integral_eq
