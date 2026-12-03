import LongConductorModuli

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private noncomputable def halfBlockIndicator (j : ℕ) (t : ℝ) : ℝ :=
  if (j : ℝ) / 2 - 2 < packet j t then 1 else 0

private theorem halfBlockIndicator_nonneg (j : ℕ) (t : ℝ) :
    0 ≤ halfBlockIndicator j t := by unfold halfBlockIndicator; split <;> norm_num

private theorem halfBlock_grid_le {q j : ℕ} (hq : 0 < q) (hScale : 16 * (2 : ℝ)^j ≤ q)
    (β : ℝ) :
    (∑ a ∈ range q, halfBlockIndicator j ((a : ℝ) / q + β)) / q ≤
      2 * Real.exp (39 / 20) * (3340081 / 4000000 : ℝ)^j := by
  classical
  let A : Set ℝ := {t | (j : ℝ) / 2 - 3 < packet j t}
  let f := A.indicator (fun _ => (1 : ℝ))
  let x (a : ℕ) := (a : ℝ) / q + β
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const (by unfold packet; fun_prop)).measurableSet
  have hI (a b : ℝ) : IntervalIntegrable f volume a b := by
    exact ⟨(integrableOn_const measure_Ioc_lt_top.ne).indicator hA,
      (integrableOn_const measure_Ioc_lt_top.ne).indicator hA⟩
  have hPer : Function.Periodic f 1 := by
    intro t
    have h := packet_add_int j t 1
    simp only [Int.cast_one] at h
    simp only [f, A, Set.indicator, Set.mem_setOf_eq, h]
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hStep (a : ℕ) : x (a + 1) = x a + 1 / q := by
    simp only [x, Nat.cast_add, Nat.cast_one, add_div]
    ring
  have hPart (a : ℕ) :
      halfBlockIndicator j (x a) / q ≤ ∫ t in x a..x (a+1), f t := by
    have hOrd : x a ≤ x (a+1) := by rw [hStep]; positivity
    have hPt (t : ℝ) (ht : t ∈ Set.Icc (x a) (x (a+1))) :
        halfBlockIndicator j (x a) ≤ f t := by
      by_cases ha : (j : ℝ)/2-2 < packet j (x a)
      · have hd : |x a - t| ≤ 1 / (q : ℝ) := by
          have hh := ht.2
          rw [hStep] at hh
          rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
          linarith only [hh]
        have hOsc : packet j (x a) - packet j t ≤ 1 := calc
          _ ≤ |packet j (x a) - packet j t| := le_abs_self _
          _ ≤ 16 * (2 : ℝ)^j * |x a - t| := packet_abs_sub_le _ _ _
          _ ≤ (q : ℝ) * (1/q) := mul_le_mul hScale hd (abs_nonneg _) hqR.le
          _ = 1 := by field_simp
        have htA : t ∈ A := by change (j : ℝ)/2-3 < packet j t; linarith only [hOsc,ha]
        simp only [halfBlockIndicator, ite_eq_left ha, f, Set.indicator_of_mem htA, le_refl]
      · rw [halfBlockIndicator, ite_eq_right ha]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hi := intervalIntegral.integral_mono_on hOrd
      (intervalIntegrable_const (c := halfBlockIndicator j (x a))) (hI _ _) hPt
    rw [intervalIntegral.integral_const, hStep, add_sub_cancel_left, smul_eq_mul, mul_comm,
      ← div_eq_mul_one_div] at hi
    simpa only [hStep] using hi
  rw [sum_div]
  apply (sum_le_sum (fun a _ => hPart a)).trans
  have hFold := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := q)
    (f := f) (fun a _ => hI _ _)
  have hx0 : x 0 = β := by simp [x]
  have hxq : x q = β + 1 := by dsimp [x]; rw [div_self hqR.ne']; ring
  rw [hFold, hx0, hxq, hPer.intervalIntegral_add_eq β 0]
  simpa only [zero_add, f, A, Set.indicator, Set.mem_setOf_eq]
    using (half_tail_with_slack j (3 : ℝ))

private theorem odd_dilated_halfBlock_grid_le {q j : ℕ} (hq : 0 < q) (hOdd : q.Coprime 2)
    (hScale : 16 * (2 : ℝ)^j ≤ q) (v : ℕ) (β : ℝ) :
    (∑ a ∈ range q, halfBlockIndicator j ((2 : ℝ)^v * ((a : ℝ)/q + β))) ≤
      (q : ℝ) * (2 * Real.exp (39/20) * (3340081/4000000 : ℝ)^j) := by
  classical
  let s := (2 : ℝ)^v * β
  let f (t : ℝ) := halfBlockIndicator j (t+s)
  have hp : Function.Periodic f 1 := by
    intro t
    change halfBlockIndicator j (t+1+s) = halfBlockIndicator j (t+s)
    rw [show t+1+s = (t+s)+1 by ring]
    have h := packet_add_int j (t+s) 1
    simp only [Int.cast_one] at h
    simp only [halfBlockIndicator, h]
  have he := sum_periodic_coprime_grid hq (hOdd.pow_right v) hp
  simp only [Nat.cast_pow, Nat.cast_ofNat, f] at he
  simp_rw [mul_add]
  change (∑ a ∈ range q, halfBlockIndicator j ((2 : ℝ)^v * ((a : ℝ)/q) + s)) ≤ _
  rw [he]
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hq : 0 < (q : ℝ))).mp
    (halfBlock_grid_le hq hScale s)).trans_eq (mul_comm _ _)

private theorem halfBlock_count {m j : ℕ} (hj : 0 < j) (hB : j + 4 ≤ m/j)
    (t : ℝ) (ht : (m : ℝ)/2 - 2 < packet m t) :
    ((m/j : ℕ) : ℝ) ≤ ((j : ℝ)+2) *
      ∑ i ∈ range (m/j), halfBlockIndicator j ((2 : ℝ)^(i*j)*t) := by
  let b := m/j
  let r := m%j
  have hsplit : b*j+r=m := by dsimp only [b,r]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hPack : packet m t =
      (∑ i ∈ range b, packet j ((2 : ℝ)^(i*j)*t)) + packet r ((2 : ℝ)^(b*j)*t) := by
    calc
      _ = packet (b*j+r) t := congrArg (fun k => packet k t) hsplit.symm
      _ = _ := by rw [packet_prefix_tail, packet_eq_sum_equal_segments]
  have hEach (x : ℝ) : packet j x ≤ (j : ℝ)/2-2 + ((j : ℝ)+2)*halfBlockIndicator j x := by
    unfold halfBlockIndicator
    split
    · linarith only [packet_le_length j x, Nat.cast_nonneg (α := ℝ) j]
    · rename_i h
      simpa using le_of_not_gt h
  have hsum := sum_le_sum (s := range b) (fun i (_ : i ∈ range b) => hEach ((2 : ℝ)^(i*j)*t))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  rw [hPack] at ht
  have hR : (r : ℝ) < j := Nat.cast_lt.mpr (Nat.mod_lt m hj)
  have hm : (b : ℝ)*j+r=m := by exact_mod_cast hsplit
  have hb : (j : ℝ)+4 ≤ b := by exact_mod_cast hB
  have hTail := packet_le_length r ((2 : ℝ)^(b*j)*t)
  change (b : ℝ) ≤ _
  linarith only [ht, hTail, hsum, hR, hm, hb, Nat.cast_nonneg (α := ℝ) j]

/-- An odd grid tests near half-height on each short block, at a cost
linear in the block length. -/
theorem odd_shifted_packet_grid_sharp_block_le {m q j : ℕ} (hq : 0 < q)
    (hOdd : q.Coprime 2) (hj : 0 < j) (hB : j+4 ≤ m/j)
    (hScale : 16*(2 : ℝ)^j ≤ q) (β : ℝ) (w : ℝ → ℝ) (hw : ∀ t, w t ≤ 1)
    (hlow : ∀ t, packet m t ≤ (m : ℝ)/2-2 → w t ≤ 0) :
    (∑ a ∈ range q, w ((a : ℝ)/q+β)) ≤
      (q : ℝ) * (((j : ℝ)+2) * (2*Real.exp (39/20)*(3340081/4000000 : ℝ)^j)) := by
  let b := m/j
  let x (a : ℕ) := (a : ℝ)/q+β
  let f (a i : ℕ) := halfBlockIndicator j ((2 : ℝ)^(i*j)*x a)
  let C := 2*Real.exp (39/20)*(3340081/4000000 : ℝ)^j
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (by dsimp only [b]; omega)
  have hJ : 0 ≤ (j : ℝ)+2 := by positivity
  have hPt (a : ℕ) : (b : ℝ)*w (x a) ≤ ((j : ℝ)+2) * ∑ i ∈ range b, f a i := by
    by_cases ht : packet m (x a) ≤ (m : ℝ)/2-2
    · exact (mul_nonpos_of_nonneg_of_nonpos hb.le (hlow _ ht)).trans
        (mul_nonneg hJ (sum_nonneg (fun i _ => halfBlockIndicator_nonneg _ _)))
    · exact (mul_le_of_le_one_right hb.le (hw _)).trans
        (halfBlock_count hj hB _ (lt_of_not_ge ht))
  have hC (i : ℕ) : (∑ a ∈ range q, f a i) ≤ (q : ℝ)*C :=
    odd_dilated_halfBlock_grid_le hq hOdd hScale (i*j) β
  have hSum := sum_le_sum (s := range q) (fun a _ => hPt a)
  rw [← mul_sum, ← mul_sum, sum_comm (s := range q) (t := range b)] at hSum
  apply le_of_mul_le_mul_left ?_ hb
  calc
    _ ≤ _ := hSum
    _ ≤ ((j : ℝ)+2) * ((b : ℝ)*((q : ℝ)*C)) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum (fun i (_ : i ∈ range b) => hC i)).trans_eq (by simp)) hJ
    _ = _ := by dsimp only [C]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.odd_shifted_packet_grid_sharp_block_le
