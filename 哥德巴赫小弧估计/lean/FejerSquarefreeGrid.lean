import CofactorFejerGrid
import FejerSmallRationalLeakage
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

theorem packet_eq_sum_equal_segments (j s : ℕ) (t : ℝ) :
    packet (s * j) t =
      ∑ i ∈ range s, packet j ((2 : ℝ) ^ (i * j) * t) := by
  induction s with
  | zero => simp [packet]
  | succ s ih =>
      rw [Nat.succ_mul, packet_prefix_tail, ih, sum_range_succ]

/-- For a packet of sufficiently many terms, exceeding half height with
two units of slack forces at least one of the 512 equal segments above a third. -/
theorem packet_exists_high_segment {m : ℕ} (hm : 4 ≤ m / 512) {t : ℝ}
    (hPeak : (m : ℝ) / 2 - 2 < packet m t) :
    ∃ i ∈ range 512, ((m / 512 : ℕ) : ℝ) / 3 <
      packet (m / 512) ((2 : ℝ) ^ (i * (m / 512)) * t) := by
  let j := m / 512
  let r := m % 512
  have hMr : 512 * j + r = m := Nat.div_add_mod m 512
  have hMreal : 512 * (j : ℝ) + (r : ℝ) = m := by exact_mod_cast hMr
  have hR : (r : ℝ) < 512 := by exact_mod_cast Nat.mod_lt m (by decide : 0 < 512)
  have hJ : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm
  have hPacket : packet m t =
      (∑ i ∈ range 512, packet j ((2 : ℝ) ^ (i * j) * t)) +
        packet r ((2 : ℝ) ^ (512 * j) * t) := by
    calc
      packet m t = packet (512 * j + r) t := congrArg (fun s => packet s t) hMr.symm
      _ = _ := by rw [packet_prefix_tail, packet_eq_sum_equal_segments]
  rw [hPacket] at hPeak
  have hTail := packet_le_length r ((2 : ℝ) ^ (512 * j) * t)
  by_contra! hLow
  have hSum :
      (∑ i ∈ range 512, packet j ((2 : ℝ) ^ (i * j) * t)) ≤ 512 * ((j : ℝ) / 3) := by
    calc
      _ ≤ ∑ _i ∈ range 512, (j : ℝ) / 3 := sum_le_sum (fun i hi => hLow i hi)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  have h := hPeak.trans_le (add_le_add hSum hTail)
  linarith only [h, hMreal, hR, hJ]

noncomputable def segmentHighIndicator (j : ℕ) (t : ℝ) : ℝ :=
  if (j : ℝ) / 3 < packet j t then 1 else 0

private theorem segmentHighIndicator_periodic (j : ℕ) :
    Function.Periodic (segmentHighIndicator j) 1 := by
  intro t
  have h := packet_add_int j t 1
  simpa only [segmentHighIndicator, Int.cast_one] using congrArg
    (fun z : ℝ => if (j : ℝ) / 3 < z then (1 : ℝ) else 0) h

private theorem segmentHighIndicator_nonneg (j : ℕ) (t : ℝ) :
    0 ≤ segmentHighIndicator j t := by
  unfold segmentHighIndicator
  split <;> norm_num

/-- One short segment sampled by a grid above its Lipschitz scale has
exponentially sparse third-height superlevel points. -/
theorem short_packet_grid_indicator_le {j q : ℕ} (hq : 0 < q)
    (hScale : 16 * (2 : ℝ) ^ j ≤ q) (α : ℝ) :
    (∑ a ∈ range q, segmentHighIndicator j ((α + (a : ℝ)) / q)) / q ≤
      Real.exp (3 / 50 - (j : ℝ) / 250) := by
  let m := 3 * j / 2
  have hm : (m : ℝ) ≤ 3 * (j : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast Nat.div_mul_le_self (3 * j) 2
  have hSmall (t : ℝ) (ht : packet j t ≤ (j : ℝ) - (m : ℝ) / 2 - 2) :
      segmentHighIndicator j t ≤ 0 := by
    have hm₀ : (j : ℝ) - (m : ℝ) / 2 - 2 ≤ (j : ℝ) / 3 := by
      have hmLower : 3 * (j : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        have hh : 3 * j ≤ 2 * m + 1 := by dsimp [m]; omega
        exact_mod_cast hh
      linarith only [hmLower, Nat.cast_nonneg (α := ℝ) j]
    simp [segmentHighIndicator, not_lt_of_ge (ht.trans hm₀)]
  have hBound (t : ℝ) : segmentHighIndicator j t ≤ 1 := by
    unfold segmentHighIndicator
    split <;> norm_num
  have h := cofactor_grid_average_le_exp hq hScale α 0 hSmall hBound le_rfl
  rw [zero_add] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  linarith only [hm, Nat.cast_nonneg (α := ℝ) j]

/-- Coprime multiplication permutes any complete rational grid when sampled
by an integer-periodic function. -/
theorem sum_periodic_coprime_grid {q c : ℕ} (hq : 0 < q) (hc : q.Coprime c)
    {f : ℝ → ℝ} (hPer : Function.Periodic f 1) :
    (∑ a ∈ range q, f ((c : ℝ) * ((a : ℝ) / q))) =
      ∑ a ∈ range q, f ((a : ℝ) / q) := by
  let r (a : ℕ) := c * a % q
  have hInject : Set.InjOn r (↑(range q) : Set ℕ) := by
    intro a ha b hb h
    exact (Nat.ModEq.cancel_left_of_coprime hc (show c * a ≡ c * b [MOD q] from h)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have hImage : (range q).image r = range q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · rw [card_image_of_injOn hInject]
  have hF (a : ℕ) : f ((c : ℝ) * ((a : ℝ) / q)) = f ((r a : ℝ) / q) := by
    have hNum := Nat.mod_add_div (c * a) q
    have hNumR : (r a : ℝ) + (q : ℝ) * (((c * a) / q : ℕ) : ℝ) = (c : ℝ) * (a : ℝ) := by
      exact_mod_cast hNum
    have harg : (c : ℝ) * ((a : ℝ) / q) =
        (r a : ℝ) / q + (((c * a) / q : ℕ) : ℝ) := by
      field_simp [show (q : ℝ) ≠ 0 by positivity]
      linarith only [hNumR]
    rw [harg]
    simpa only [nsmul_eq_mul, mul_one] using hPer.nsmul ((c * a) / q) ((r a : ℝ) / q)
  calc
    _ = ∑ a ∈ range q, f ((r a : ℝ) / q) := sum_congr rfl (fun a _ => hF a)
    _ = ∑ a ∈ (range q).image r, f ((a : ℝ) / q) :=
      (sum_image (f := fun a : ℕ => f ((a : ℝ) / q))
        (fun _ ha _ hb hh => hInject ha hb hh)).symm
    _ = _ := by rw [hImage]

private theorem sum_periodic_grid_double {q c : ℕ} (hq : 0 < q)
    {f : ℝ → ℝ} (hPer : Function.Periodic f 1) :
    (∑ a ∈ range (2 * q), f ((c : ℝ) * ((a : ℝ) / q))) =
      2 * (∑ a ∈ range q, f ((c : ℝ) * ((a : ℝ) / q))) := by
  have hStep (a : ℕ) :
      f ((c : ℝ) * (((q + a : ℕ) : ℝ) / q)) = f ((c : ℝ) * ((a : ℝ) / q)) := by
    have hArg : (c : ℝ) * (((q + a : ℕ) : ℝ) / q) =
        (c : ℝ) * ((a : ℝ) / q) + (c : ℝ) := by
      rw [Nat.cast_add, add_comm, add_div, div_self (Nat.cast_ne_zero.mpr hq.ne'), mul_add, mul_one]
    rw [hArg]
    simpa only [nsmul_eq_mul, mul_one] using hPer.nsmul c ((c : ℝ) * ((a : ℝ) / q))
  rw [two_mul, sum_range_add]
  simp_rw [hStep]
  rw [two_mul]

/-- Dyadic dilates of a short segment on a squarefree grid are sampled on
a complete grid of denominator at least half of the original. -/
theorem squarefree_short_segment_grid_le {q j : ℕ} (hq : 0 < q) (hqSq : Squarefree q)
    (hScale : 32 * (2 : ℝ) ^ j ≤ q) (k : ℕ) :
    (∑ a ∈ range q, segmentHighIndicator j ((2 : ℝ) ^ k * ((a : ℝ) / q))) / q ≤
      Real.exp (3 / 50 - (j : ℝ) / 250) := by
  have hHalfScale : 16 * (2 : ℝ) ^ j ≤ (q : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hScale
  have hPeriod := segmentHighIndicator_periodic j
  by_cases hEven : 2 ∣ q
  · obtain ⟨r, rfl⟩ := hEven
    have hr : 0 < r := by omega
    have hNotEven : ¬ 2 ∣ r := by
      rintro ⟨s, rfl⟩
      have hDiv : (2 : ℕ) * 2 ∣ 2 * (2 * s) := ⟨s, by ring⟩
      simpa using hqSq 2 hDiv
    have hCoprime : r.Coprime 2 := Nat.coprime_two_right.mpr
      (Nat.not_even_iff_odd.mp (fun h => hNotEven h.two_dvd))
    cases k with
    | zero => simpa only [pow_zero, one_mul, zero_add] using short_packet_grid_indicator_le hq hHalfScale 0
    | succ k =>
      have hRscale : 16 * (2 : ℝ) ^ j ≤ (r : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat] at hScale
        linarith only [hScale]
      have hArg (a : ℕ) : (2 : ℝ) ^ (k + 1) * ((a : ℝ) / (((2 * r : ℕ) : ℝ))) =
          (((2 ^ k : ℕ) : ℝ)) * ((a : ℝ) / r) := by
        rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [show (r : ℝ) ≠ 0 by positivity]
      simp_rw [hArg]
      rw [sum_periodic_grid_double hr hPeriod, sum_periodic_coprime_grid hr (hCoprime.pow_right k) hPeriod,
        Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      simpa only [zero_add] using short_packet_grid_indicator_le hr hRscale 0
  · have hCoprime : q.Coprime 2 := Nat.coprime_two_right.mpr
      (Nat.not_even_iff_odd.mp (fun h => hEven h.two_dvd))
    have hReindex := sum_periodic_coprime_grid hq (hCoprime.pow_right k) hPeriod
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hReindex
    rw [hReindex]
    simpa only [zero_add] using short_packet_grid_indicator_le hq hHalfScale 0

private theorem segment_length_scale {n : ℕ} (hn : 4 ≤ n) :
    let j := length n / 512
    (2 : ℝ) ^ j ≤ (n : ℝ) ^ (1 / 1024 : ℝ) ∧
      Real.log n ≤ 1024 * (j : ℝ) + 1024 := by
  let m := length n
  let j := m / 512
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJupper : 512 * (j : ℝ) ≤ (m : ℝ) := by
    have h : 512 * j ≤ m := by dsimp [j]; omega
    exact_mod_cast h
  have hJlower : (m : ℝ) ≤ 512 * (j : ℝ) + 511 := by
    have h : m ≤ 512 * j + 511 := by dsimp [j]; omega
    exact_mod_cast h
  obtain ⟨hMlower, hMupper⟩ := packet_length_log_bounds hn
  change 2 * (m : ℝ) * Real.log 2 ≤ Real.log n at hMlower
  change Real.log n ≤ (2 * (m : ℝ) + 2) * Real.log 2 at hMupper
  constructor
  · have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hFirst := mul_le_mul_of_nonneg_right hJupper hL
    have hExp : (j : ℝ) * Real.log 2 ≤ Real.log n * (1 / 1024 : ℝ) := by
      nlinarith only [hFirst, hMlower]
    have hPow : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    rw [hPow, Real.rpow_def_of_pos hnR]
    exact Real.exp_le_exp.mpr hExp
  · have h2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hm₀ : 0 ≤ 2 * (m : ℝ) + 2 := by positivity
    have hStep := mul_le_mul_of_nonneg_left h2 hm₀
    linarith only [hMupper, hStep, hJlower]

/-- Power saving for the original Fejér weight on all squarefree rational
grids of denominator at least `n ^ 0.002`. -/
theorem eventually_fejer_squarefree_grid_average_le :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        ∀ q : ℕ, Squarefree q → (n : ℝ) ^ (1 / 500 : ℝ) ≤ q →
          (∑ a ∈ range q, shiftedFejerPowerSum M J 64 ((a : ℝ) / q)) / q ≤
            (n : ℝ) ^ (-(1 / 512000) : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 5120
  have hScale := ((tendsto_rpow_atTop (show (0 : ℝ) < 131 / 128000 by norm_num)).comp hNat).eventually_ge_atTop 32
  let C := Real.exp (8 / 125 : ℝ)
  have hBig := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 512000 by norm_num)).comp hNat).eventually_ge_atTop (1 + 512 * C)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hLog, hScale, hBig,
    eventually_shiftedFejerPow64_packet_leakage] with n hn hLn hNScale hNBig hLeak
  intro M m H J hJ hPeak hClose q hSq hqLower
  let j := m / 512
  let η : ℝ := (n : ℝ) ^ (-(1 / 10) : ℝ)
  let w := shiftedFejerPowerSum M J 64
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hnR _).trans_le hqLower)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hη : 0 ≤ η := Real.rpow_nonneg hnR.le _
  obtain ⟨hJupper, hJlower⟩ := segment_length_scale hn
  change Real.log n ≤ 1024 * (j : ℝ) + 1024 at hJlower
  have hj : 4 ≤ j := by
    have hJR : (4 : ℝ) ≤ (j : ℝ) := by
      change (5120 : ℝ) ≤ Real.log (n : ℝ) at hLn
      linarith only [hLn, hJlower]
    exact_mod_cast hJR
  have hQScale : 32 * (2 : ℝ) ^ j ≤ q := calc
    _ ≤ 32 * (n : ℝ) ^ (1 / 1024 : ℝ) := mul_le_mul_of_nonneg_left hJupper (by norm_num)
    _ ≤ (n : ℝ) ^ (131 / 128000 : ℝ) * (n : ℝ) ^ (1 / 1024 : ℝ) :=
      mul_le_mul_of_nonneg_right hNScale (Real.rpow_nonneg hnR.le _)
    _ = (n : ℝ) ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
    _ ≤ _ := hqLower
  have hw (t : ℝ) : w t ≤ 1 :=
    (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).2.trans
      (normalizedFejer_grid_partial_nonneg_le_one (packetFejerMesh_pos n) J hJ t).2
  have hPoint (t : ℝ) : w t ≤ η +
      ∑ i ∈ range 512, segmentHighIndicator j ((2 : ℝ) ^ (i * j) * t) := by
    by_cases ht : packet m t ≤ (m : ℝ) / 2 - 2
    · exact (hLeak H J hJ hPeak hClose t ht).trans
        (le_add_of_nonneg_right (sum_nonneg (fun _ _ => segmentHighIndicator_nonneg _ _)))
    · obtain ⟨i, hi, hHigh⟩ := packet_exists_high_segment hj (not_le.mp ht)
      have hOne : 1 ≤ ∑ i ∈ range 512, segmentHighIndicator j ((2 : ℝ) ^ (i * j) * t) := by
        have hh := single_le_sum
          (f := fun i : ℕ => segmentHighIndicator j ((2 : ℝ) ^ (i * j) * t))
          (fun _ _ => segmentHighIndicator_nonneg _ _) hi
        change (↑j / 3 : ℝ) < packet j ((2 : ℝ) ^ (i * j) * t) at hHigh
        simpa only [segmentHighIndicator, ite_eq_left hHigh] using hh
      exact (hw t).trans (hOne.trans (le_add_of_nonneg_left hη))
  have hSeg (i : ℕ) : (∑ a ∈ range q,
      segmentHighIndicator j ((2 : ℝ) ^ (i * j) * ((a : ℝ) / q))) / q ≤
        Real.exp (3 / 50 - (j : ℝ) / 250) :=
    squarefree_short_segment_grid_le hq hSq hQScale _
  have hRaw : (∑ a ∈ range q, w ((a : ℝ) / q)) / q ≤
      η + 512 * Real.exp (3 / 50 - (j : ℝ) / 250) := by
    calc
      _ ≤ (∑ a ∈ range q, (η +
          ∑ i ∈ range 512, segmentHighIndicator j ((2 : ℝ) ^ (i * j) * ((a : ℝ) / q)))) / q :=
        div_le_div_of_nonneg_right (sum_le_sum (fun a _ => hPoint _)) hqR.le
      _ = η + ∑ i ∈ range 512, (∑ a ∈ range q,
          segmentHighIndicator j ((2 : ℝ) ^ (i * j) * ((a : ℝ) / q))) / q := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_div, sum_comm,
          sum_div, mul_comm (q : ℝ) η, mul_div_cancel_right₀ _ hqR.ne']
      _ ≤ _ := by
        have hSum := sum_le_sum (s := range 512) (fun i _ => hSeg i)
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hSum
        exact add_le_add le_rfl hSum
  have hExp : 3 / 50 - (j : ℝ) / 250 ≤ 8 / 125 + Real.log n * (-(1 / 256000) : ℝ) := by
    linarith only [hJlower]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  calc
    _ ≤ _ := hRaw
    _ ≤ (n : ℝ) ^ (-(1 / 256000) : ℝ) +
      512 * Real.exp (8 / 125 + Real.log n * (-(1 / 256000) : ℝ)) :=
        add_le_add (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num))
    _ = (1 + 512 * C) * (n : ℝ) ^ (-(1 / 256000) : ℝ) := by
      rw [Real.exp_add, ← Real.rpow_def_of_pos hnR]
      dsimp [C]
      ring
    _ ≤ (n : ℝ) ^ (1 / 512000 : ℝ) * (n : ℝ) ^ (-(1 / 256000) : ℝ) :=
      mul_le_mul_of_nonneg_right hNBig (Real.rpow_nonneg hnR.le _)
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num

private theorem fejer_pow64_periodic (M : ℕ) (J : Finset ℕ) :
    Function.Periodic (shiftedFejerPowerSum M J 64) 1 := by
  intro t
  unfold shiftedFejerPowerSum
  apply sum_congr rfl
  intro a _
  have hEq : normalizedFejer M (t + 1 - (a : ℝ) / M) = normalizedFejer M (t - (a : ℝ) / M) := by
    have harg : t + 1 - (a : ℝ) / M = (t - (a : ℝ) / M) + ((1 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [harg, normalizedFejer_add_int]
  exact congrArg (fun x : ℝ => x ^ 64) hEq

private theorem sum_periodic_even_grid_halfShift {r : ℕ} (hr : 0 < r)
    {f : ℝ → ℝ} (hPer : Function.Periodic f 1) :
    (∑ a ∈ range (2 * r), f ((a : ℝ) / (((2 * r : ℕ) : ℝ)) + 1 / 2)) =
      ∑ a ∈ range (2 * r), f ((a : ℝ) / (((2 * r : ℕ) : ℝ))) := by
  let q : ℝ := ((2 * r : ℕ) : ℝ)
  have hR : (r : ℝ) / q = 1 / 2 := by
    simp only [q, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [show (r : ℝ) ≠ 0 by positivity]
  change (∑ a ∈ range (2 * r), f ((a : ℝ) / q + 1 / 2)) =
    ∑ a ∈ range (2 * r), f ((a : ℝ) / q)
  rw [show 2 * r = r + r by omega]
  simp only [sum_range_add]
  have hLeft (a : ℕ) : f ((a : ℝ) / q + 1 / 2) = f (((r + a : ℕ) : ℝ) / q) := by
    rw [Nat.cast_add, add_div, hR, add_comm (1 / 2 : ℝ)]
  have hRight (a : ℕ) : f (((r + a : ℕ) : ℝ) / q + 1 / 2) = f ((a : ℝ) / q) := by
    rw [Nat.cast_add, add_div, hR, show 1 / 2 + (a : ℝ) / q + 1 / 2 = (a : ℝ) / q + 1 by ring]
    exact hPer _
  calc
    _ = (∑ a ∈ range r, f (((r + a : ℕ) : ℝ) / q)) +
          (∑ a ∈ range r, f ((a : ℝ) / q)) :=
      congrArg₂ (· + ·) (sum_congr rfl (fun a _ => hLeft a)) (sum_congr rfl (fun a _ => hRight a))
    _ = _ := add_comm _ _

private theorem sum_periodic_grid_halfShift_le_double {q : ℕ} (hq : 0 < q)
    {f : ℝ → ℝ} (hPer : Function.Periodic f 1) (hF : ∀ t, 0 ≤ f t) :
    (∑ a ∈ range q, f ((a : ℝ) / q + 1 / 2)) ≤
      ∑ a ∈ range (2 * q), f ((a : ℝ) / (((2 * q : ℕ) : ℝ))) := by
  let r (a : ℕ) := (2 * a + q) % (2 * q)
  let Q : ℝ := ((2 * q : ℕ) : ℝ)
  have hQ : 0 < 2 * q := Nat.mul_pos (by decide) hq
  have hInject : Set.InjOn r (↑(range q) : Set ℕ) := by
    intro a ha b hb h
    have hMod : 2 * a + q ≡ 2 * b + q [MOD (2 * q)] := h
    have hEq := Nat.ModEq.mul_left_cancel' (by decide : (2 : ℕ) ≠ 0)
      (Nat.ModEq.add_right_cancel' q hMod)
    exact hEq.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have hSubset : (range q).image r ⊆ range (2 * q) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hQ)
  have hFshift (a : ℕ) : f ((a : ℝ) / q + 1 / 2) = f ((r a : ℝ) / Q) := by
    let b := (2 * a + q) / (2 * q)
    have hNum : (r a : ℝ) + Q * (b : ℝ) = 2 * (a : ℝ) + (q : ℝ) := by
      dsimp only [r, Q, b]
      exact_mod_cast Nat.mod_add_div (2 * a + q) (2 * q)
    have harg : (a : ℝ) / q + 1 / 2 = (r a : ℝ) / Q + (b : ℝ) := by
      have hQeq : Q = 2 * (q : ℝ) := by simp only [Q, Nat.cast_mul, Nat.cast_ofNat]
      rw [hQeq] at hNum ⊢
      field_simp [show (q : ℝ) ≠ 0 by positivity]
      linarith only [hNum]
    rw [harg]
    simpa only [nsmul_eq_mul, mul_one] using hPer.nsmul b ((r a : ℝ) / Q)
  calc
    _ = ∑ a ∈ range q, f ((r a : ℝ) / Q) := sum_congr rfl (fun a _ => hFshift a)
    _ = ∑ a ∈ (range q).image r, f ((a : ℝ) / Q) :=
      (sum_image (f := fun a : ℕ => f ((a : ℝ) / Q)) (fun _ ha _ hb hh => hInject ha hb hh)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSubset (fun a _ _ => hF _)

/-- The squarefree-grid estimate persists when all points are shifted by a
half period. Odd denominators use a complete grid of twice the size. -/
theorem eventually_fejer_squarefree_grid_halfShift_average_le :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        ∀ q : ℕ, Squarefree q → (n : ℝ) ^ (1 / 500 : ℝ) ≤ q →
          (∑ a ∈ range q, shiftedFejerPowerSum M J 64 ((a : ℝ) / q + 1 / 2)) / q ≤
            2 * (n : ℝ) ^ (-(1 / 512000) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_fejer_squarefree_grid_average_le]
    with n hn hGrid
  intro M m H J hJ hPeak hClose q hqSq hqLower
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqR : 0 < (q : ℝ) := (Real.rpow_pos_of_pos hnR _).trans_le hqLower
  have hq : 0 < q := Nat.cast_pos.mp hqR
  let f := shiftedFejerPowerSum M J 64
  let η := (n : ℝ) ^ (-(1 / 512000) : ℝ)
  have hη : 0 ≤ η := Real.rpow_nonneg hnR.le _
  have hF := fejer_pow64_periodic M J
  have hF₀ (t : ℝ) : 0 ≤ f t := (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).1
  change (∑ a ∈ range q, f ((a : ℝ) / q + 1 / 2)) / q ≤ 2 * η
  by_cases hEven : 2 ∣ q
  · obtain ⟨r, rfl⟩ := hEven
    have hr : 0 < r := by omega
    rw [sum_periodic_even_grid_halfShift hr hF]
    exact (hGrid H J hJ hPeak hClose _ hqSq hqLower).trans (by linarith only [hη])
  · have hCp : (2 : ℕ).Coprime q := Nat.coprime_two_left.mpr
      (Nat.not_even_iff_odd.mp (fun h => hEven h.two_dvd))
    have hSq : Squarefree (2 * q) := (Nat.squarefree_mul hCp).mpr ⟨Nat.prime_two.squarefree, hqSq⟩
    have hQlo : (n : ℝ) ^ (1 / 500 : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hqLower, hqR]
    have h := hGrid H J hJ hPeak hClose _ hSq hQlo
    have hDouble : 0 < (((2 * q : ℕ) : ℝ)) := by positivity
    have h' := (div_le_iff₀ hDouble).mp h
    apply (div_le_iff₀ hqR).mpr
    refine (sum_periodic_grid_halfShift_le_double hq hF hF₀).trans (h'.trans_eq ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- Near-root separation handles small grids, and a half-period shift either
permutes the original grid or embeds it in twice the grid. -/
theorem eventually_nearRoot_fejer_squarefree_grid_sums_le :
    ∀ᶠ n : ℕ in atTop, ∀ (H : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M →
      (∀ x ∈ H, (length n : ℝ) / 2 < packet (length n) x) →
      (∀ x ∈ H, ∃ a q : ℕ, 0 < q ∧
        Real.sqrt n / (1 + Real.log n) ^ 8 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
        a.Coprime q ∧ |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) →
      (∀ j ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((j : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
      ∀ q : ℕ, 0 < q → Squarefree q →
        (∑ a ∈ range q, w ((a : ℝ) / q)) ≤ (q : ℝ) * (n : ℝ) ^ (-(1 / 512000) : ℝ) ∧
        (∑ a ∈ range q, w ((a : ℝ) / q + 1 / 2)) ≤
          (q : ℝ) * (2 * (n : ℝ) ^ (-(1 / 512000) : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_fejer_squarefree_grid_average_le,
    eventually_nearRoot_fejerPow64_small_rational_le] with n hn hGrid hLeak
  intro H J M w hJ hPeak hNear hBack q hq hSq
  let η := (n : ℝ) ^ (-(1 / 512000) : ℝ)
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hAll (r : ℕ) (hr : 0 < r) (hrSq : Squarefree r) :
      (∑ a ∈ range r, w ((a : ℝ) / r)) ≤ (r : ℝ) * η := by
    by_cases hrSmall : (r : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ)
    · have hEach (a : ℕ) : w ((a : ℝ) / r) ≤ η := by
        have hDist : |(a : ℝ) / r - ((a : ℤ) : ℝ) / r| ≤ 1 / (4 * (r : ℝ) * Real.sqrt n) := by
          simp only [Int.cast_natCast, sub_self, abs_zero]
          positivity
        exact (hLeak H J hJ hNear hBack r (a : ℤ) ((a : ℝ) / r) hr hrSmall hDist).trans
          (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
      calc
        _ ≤ ∑ _a ∈ range r, η := Finset.sum_le_sum fun a _ => hEach a
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
      exact ((div_le_iff₀ hr₀).mp (hGrid H J hJ hPeak hBack r hrSq (le_of_not_ge hrSmall))).trans_eq (mul_comm _ _)
  have hPer := fejer_pow64_periodic M J
  have hw (t : ℝ) : 0 ≤ w t := (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).1
  refine ⟨hAll q hq hSq, ?_⟩
  by_cases hEven : 2 ∣ q
  · obtain ⟨r, rfl⟩ := hEven
    have hr : 0 < r := by omega
    rw [sum_periodic_even_grid_halfShift hr hPer]
    exact (hAll _ hq hSq).trans (mul_le_mul_of_nonneg_left (by linarith only [hη]) (Nat.cast_nonneg _))
  · have hCp : (2 : ℕ).Coprime q := Nat.coprime_two_left.mpr
      (Nat.not_even_iff_odd.mp (fun h => hEven h.two_dvd))
    have hDoubleSq : Squarefree (2 * q) := (Nat.squarefree_mul hCp).mpr ⟨Nat.prime_two.squarefree, hSq⟩
    have hDouble := hAll (2 * q) (by omega) hDoubleSq
    refine (sum_periodic_grid_halfShift_le_double hq hPer hw).trans (hDouble.trans_eq ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.packet_exists_high_segment
#print axioms Goldbach.PrivateResearch.short_packet_grid_indicator_le
#print axioms Goldbach.PrivateResearch.sum_periodic_coprime_grid
#print axioms Goldbach.PrivateResearch.squarefree_short_segment_grid_le
#print axioms Goldbach.PrivateResearch.eventually_fejer_squarefree_grid_average_le
#print axioms Goldbach.PrivateResearch.eventually_fejer_squarefree_grid_halfShift_average_le
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_fejer_squarefree_grid_sums_le
