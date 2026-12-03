import FejerSquarefreeGrid

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet length)

/-- Sampling a short window after a dyadic dilation of an odd grid works
at every common real displacement, including off its rational centers. -/
theorem odd_shifted_segment_grid_le {q j : ℕ} (hq : 0 < q) (hc : q.Coprime 2)
    (hscale : 16 * (2:ℝ)^j ≤ q) (v : ℕ) (β : ℝ) :
    (∑ a ∈ range q, segmentHighIndicator j ((2:ℝ)^v * ((a:ℝ)/q + β))) / q ≤
      Real.exp (3/50 - (j:ℝ)/250) := by
  let s := (2:ℝ)^v * β
  let f (x : ℝ) := segmentHighIndicator j (x+s)
  have hP : Function.Periodic f 1 := by
    intro t
    change (if _ < packet j (t+1+s) then (1:ℝ) else 0) = _
    rw [show t+1+s = (t+s)+1 by ring]
    have h := packet_add_int j (t+s) 1
    simp only [Int.cast_one] at h
    simp only [h, f, segmentHighIndicator]
  have hSum := sum_periodic_coprime_grid hq (hc.pow_right v) hP
  simp only [Nat.cast_pow, Nat.cast_ofNat, f] at hSum
  simp_rw [mul_add]
  change (∑ a ∈ range q, segmentHighIndicator j ((2:ℝ)^v*((a:ℝ)/q)+s)) / q ≤ _
  rw [hSum]
  have hgrid := short_packet_grid_indicator_le hq hscale ((q:ℝ)*s)
  have he (a : ℕ) : ((q:ℝ)*s + a)/q = (a:ℝ)/q+s := by
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
    ring
  simpa only [he] using hgrid

/-- A packet above half height has a positive fraction of high blocks. This
bound is independent of the number of blocks, even if their length is only
of logarithmic order in the rational denominator. -/
theorem packet_high_block_fraction {m j : ℕ} (hj : 0 < j) (hs : 24 ≤ m/j)
    (t : ℝ) (ht : (m:ℝ)/2 - 2 < packet m t) :
    ((m/j:ℕ):ℝ)/24 ≤
      ∑ i ∈ range (m/j), segmentHighIndicator j ((2:ℝ)^(i*j)*t) := by
  let s := m/j
  let r := m%j
  have hsplit : s*j+r=m := by
    dsimp only [s,r]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hpacket : packet m t =
      (∑ i ∈ range s, packet j ((2:ℝ)^(i*j)*t)) + packet r ((2:ℝ)^(s*j)*t) := by
    calc
      packet m t = packet (s*j+r) t := congrArg (fun a => packet a t) hsplit.symm
      _ = _ := by rw [packet_prefix_tail,packet_eq_sum_equal_segments]
  have hEach (x : ℝ) : packet j x ≤ (j:ℝ)/3 + (j:ℝ)*segmentHighIndicator j x := by
    unfold segmentHighIndicator
    split
    · have h := packet_le_length j x
      linarith only [h,Nat.cast_nonneg (α:=ℝ) j]
    · rename_i h
      simpa using le_of_not_gt h
  have hsum := sum_le_sum (s:=range s) (fun i (_ : i ∈ range s) => hEach ((2:ℝ)^(i*j)*t))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  rw [hpacket] at ht
  have hr : (r:ℝ) < j := Nat.cast_lt.mpr (Nat.mod_lt m hj)
  have hm : (s:ℝ)*j+r = m := by exact_mod_cast hsplit
  have hj1 : (1:ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have hsR : (24:ℝ) ≤ s := by exact_mod_cast hs
  have hsj : (24:ℝ)*j ≤ (s:ℝ)*j := mul_le_mul_of_nonneg_right hsR (Nat.cast_nonneg _)
  have hTail := packet_le_length r ((2:ℝ)^(s*j)*t)
  apply le_of_mul_le_mul_left (a := (j:ℝ)) _ (Nat.cast_pos.mpr hj)
  change (j:ℝ)*((s:ℝ)/24) ≤ _
  linarith only [ht,hTail,hsum,hr,hm,hsj,hj1]

/-- Uniform concentration on shifted rational grids. A small leakage eta
can also be used with a nonnegative Fejer selector of the actual peaks. -/
theorem odd_shifted_packet_grid_average_le {m q j : ℕ} (hq : 0 < q)
    (hc : q.Coprime 2) (hj : 0 < j) (hs : 24 ≤ m/j)
    (hscale : 16 * (2:ℝ)^j ≤ q) (β : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (w : ℝ → ℝ) (hw : ∀ t, w t ≤ 1)
    (hleak : ∀ t, packet m t ≤ (m:ℝ)/2 - 2 → w t ≤ η) :
    (∑ a ∈ range q, w ((a:ℝ)/q+β)) / q ≤
      η + 24 * Real.exp (3/50 - (j:ℝ)/250) := by
  let s := m/j
  let t (a : ℕ) := (a:ℝ)/q+β
  let f (a i : ℕ) := segmentHighIndicator j ((2:ℝ)^(i*j)*t a)
  let C := Real.exp (3/50 - (j:ℝ)/250)
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr (by dsimp [s]; omega)
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hPt (a : ℕ) : (s:ℝ)*w (t a) ≤ (s:ℝ)*η + 24 * ∑ i ∈ range s, f a i := by
    by_cases h : packet m (t a) ≤ (m:ℝ)/2-2
    · have hz : 0 ≤ ∑ i ∈ range s, f a i := sum_nonneg (fun i _ => by
        dsimp only [f,segmentHighIndicator]; split <;> norm_num)
      linarith only [mul_le_mul_of_nonneg_left (hleak _ h) hs0.le,hz]
    · have hh := packet_high_block_fraction hj hs (t a) (lt_of_not_ge h)
      change (s:ℝ)/24 ≤ ∑ i ∈ range s, f a i at hh
      have hi := mul_le_mul_of_nonneg_left (hw (t a)) hs0.le
      linarith only [hi,hh,mul_nonneg hs0.le hη]
  have hC (i : ℕ) : (∑ a ∈ range q, f a i) ≤ C*q :=
    (div_le_iff₀ hq0).mp (odd_shifted_segment_grid_le hq hc hscale (i*j) β)
  have hSi : (∑ i ∈ range s, ∑ a ∈ range q, f a i) ≤ (s:ℝ)*(C*q) :=
    (sum_le_sum (fun i (_ : i ∈ range s) => hC i)).trans_eq (by simp)
  have hAll := sum_le_sum (fun a (_ : a ∈ range q) => hPt a)
  rw [← mul_sum, sum_add_distrib, sum_const,card_range,nsmul_eq_mul, ← mul_sum,
    sum_comm (s:=range q) (t:=range s)] at hAll
  apply (div_le_iff₀ hq0).mpr
  apply le_of_mul_le_mul_left (a := (s:ℝ)) _ hs0
  change (s:ℝ)*(∑ a ∈ range q, w (t a)) ≤ (s:ℝ)*((η+24*C)*q)
  linarith only [hAll,hSi]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.odd_shifted_packet_grid_average_le
