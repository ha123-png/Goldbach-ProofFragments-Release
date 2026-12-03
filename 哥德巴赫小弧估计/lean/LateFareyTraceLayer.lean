import HalfHighFareyLayerBudget
import FrozenDyadicShallowSplit

open Filter Finset MeasureTheory
namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- The omitted initial block has j summands, each at least -1. -/
theorem latePacket_full_lower {k j : ℕ} (hj : j ≤ k) {t : ℝ}
    (ht : t ∈ latePacketSet k j) : (k : ℝ)/2 - 3*(j : ℝ)/2 < packet k t := by
  have hInit : -(j : ℝ) ≤ packet j t := by
    unfold packet
    have h := sum_le_sum (s := range j) (fun i _ =>
      Real.neg_one_le_cos (2*Real.pi*(2:ℝ)^(i+1)*t))
    simpa using h
  have hs := packet_prefix_tail j (k-j) t
  rw [Nat.add_sub_of_le hj] at hs
  change ((k-j : ℕ) : ℝ)/2 < packet (k-j) ((2:ℝ)^j*t) at ht
  rw [Nat.cast_sub hj] at ht
  linarith only [hInit, hs, ht]

theorem frozenTrace_continuous_on_line (n j : ℕ) : Continuous (frozenPrimeTrace n j) := by
  change Continuous (fun t => frozenPrimeTrace n j t)
  simp_rw [frozenPrimeTrace, shiftMean, frozenPrimeSpectrum, residualPolynomial_eq_sum]
  fun_prop

theorem frozenTrace_nonnegative (n j : ℕ) (t : ℝ) : 0 ≤ frozenPrimeTrace n j t := by
  unfold frozenPrimeTrace shiftMean
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Frequencies where the second Fourier band is selected by its late packet,
where the shallow trace is moderate, and where a standard rational arc is available. -/
noncomputable def lateTraceStandardLayer (n j : ℕ) (u σ : ℝ) : Set ℝ :=
  ((Set.Ioc 0 1 ∩ latePacketSet (length n) j) ∩
    {t | frozenPrimeTrace n j t ≤ ((n : ℝ)^σ)^2}) ∩
    ⋃ q ∈ Icc 1 ⌊(n : ℝ)^u⌋₊, ⋃ a ∈ (range q).filter (fun a => a.Coprime q),
      orbitArc q a ((1 / Real.sqrt n) / q)

theorem lateTraceStandardLayer_measurable (n j : ℕ) (u σ : ℝ) :
    MeasurableSet (lateTraceStandardLayer n j u σ) := by
  exact ((measurableSet_Ioc.inter (latePacketSet_measurable _ _)).inter
    (isClosed_le (frozenTrace_continuous_on_line n j) continuous_const).measurableSet).inter
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc)

theorem lateTraceStandardLayer_finite {n j : ℕ} (hn : 4 ≤ n) (hj : j ≤ length n) (u σ : ℝ) :
    (∫ t in lateTraceStandardLayer n j u σ, frozenPrimeTrace n j t) ≤
      2 * ((n : ℝ)^σ)^2 * (1 / Real.sqrt n) *
        ((n : ℝ)^(1/4:ℝ) + 2 * (2 * Real.exp (1 + (13/20 : ℝ)*(3*(j:ℝ)/2 + 32))) *
          (n : ℝ)^(-(13/100):ℝ) * (n : ℝ)^u) := by
  classical
  let R := ⌊(n : ℝ)^u⌋₊
  let d := 1 / Real.sqrt (n : ℝ)
  let slack : ℝ := 3*(j : ℝ)/2 + 16
  let P (z : ℕ × ℕ) := (length n : ℝ)/2 - slack < packet (length n) ((z.2 : ℝ)/z.1)
  let A (q : ℕ) := (range q).filter (fun a => a.Coprime q ∧ P (q,a))
  let C := 2 * Real.exp (1 + (13/20 : ℝ)*(3*(j:ℝ)/2 + 32)) * (n : ℝ)^(-(13/100):ℝ)
  let D := lateTraceStandardLayer n j u σ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hCount := weighted_reduced_rows_of_count R A P hC
    (M := (n : ℝ)^(1/4:ℝ)) (by positivity)
    (fun _ _ ha => ⟨mem_range.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
    (fun K _ hK S hred hpacket =>
      (halfHigh_farey_card_le_of_packet hn hK slack S hred hpacket).trans_eq (by
        dsimp only [C, slack]
        rw [show 3*(j:ℝ)/2 + 16 + 16 = 3*(j:ℝ)/2 + 32 by ring]
        ring))
  have hCover (t : ℝ) (ht : t ∈ D) : ∃ q ∈ Icc 1 R, ∃ a ∈ A q, t ∈ orbitArc q a (d/q) := by
    have hu := ht.2
    simp only [Set.mem_iUnion, exists_prop] at hu
    obtain ⟨q,hq,a,ha,hm⟩ := hu
    have hqOne : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hq).1
    have hrad : d / q ≤ d := (div_le_iff₀ (zero_lt_one.trans_le hqOne)).mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hqOne hd)
    have hdist : |t - (a : ℝ)/q| ≤ d / q :=
      abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
    have hOsc : packet (length n) t - packet (length n) ((a : ℝ)/q) ≤ 16 := calc
      _ ≤ |packet (length n) t - packet (length n) ((a : ℝ)/q)| := le_abs_self _
      _ ≤ 16*(2:ℝ)^length n * |t - (a:ℝ)/q| := packet_abs_sub_le _ _ _
      _ ≤ 16*Real.sqrt n*d := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (packet_length_bounds hn).1) (by norm_num))
        (hdist.trans hrad) (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [d]; field_simp [(Real.sqrt_pos.mpr hnR).ne']
    have hP : P (q,a) := by
      change (length n:ℝ)/2 - (3*(j:ℝ)/2+16) < packet (length n) ((a:ℝ)/q)
      linarith only [hOsc, latePacket_full_lower hj ht.1.1.2]
    exact ⟨q, hq, a, mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hP⟩, hm⟩
  have hD := lateTraceStandardLayer_measurable n j u σ
  have hI : D ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1.1
  have h := integral_covered_rational_rows_le_uniform_energy hD hI (Icc 1 R) A (fun q => d / q)
    (frozenPrimeTrace n j) (frozenTrace_continuous_on_line n j) (frozenTrace_nonnegative n j)
    (sq_nonneg ((n : ℝ)^σ)) (fun _ _ => div_nonneg hd (Nat.cast_nonneg _)) hCover (fun _ ht => ht.1.2)
  have hw : (∑ q ∈ Icc 1 R, d / q * ((A q).card : ℝ)) =
      d * ∑ q ∈ Icc 1 R, ((A q).card : ℝ) / q := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hw, ← mul_assoc] at h
  have hFloor : (R : ℝ) ≤ (n : ℝ)^u := Nat.floor_le (by positivity)
  have hsum := hCount.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hFloor
    (mul_nonneg (by norm_num) hC)))
  have hb := h.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) hd))
  apply hb.trans_eq
  dsimp only [C,d]
  ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.lateTraceStandardLayer_finite

