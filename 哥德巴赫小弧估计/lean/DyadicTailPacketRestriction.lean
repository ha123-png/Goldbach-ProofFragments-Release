import DyadicTailBlockSampling
import PacketSubgaussian
import FactorGraphDiagonalBudget

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

noncomputable def dyadicTailThreshold (m j : ℕ) : ℝ :=
  (m : ℝ) / 2 - (j : ℝ) - 2

noncomputable def dyadicTailProbabilityBound (m j : ℕ) : ℝ :=
  Real.exp (-(dyadicTailThreshold m j ^ 2) / (2 * ((m - j : ℕ) : ℝ)))

private def packetLevelSet (m : ℕ) (z : ℝ) : Set ℝ := {t | z < packet m t}

private theorem packetLevelSet_measurable (m : ℕ) (z : ℝ) :
    MeasurableSet (packetLevelSet m z) := by
  have hp : Continuous (packet m) := by unfold packet; fun_prop
  exact (isOpen_lt continuous_const hp).measurableSet

private noncomputable def packetLevelIndicator (m : ℕ) (z : ℝ) : ℝ → ℝ :=
  (packetLevelSet m z).indicator (fun _ => 1)

private theorem packetLevelIndicator_periodic (m : ℕ) (z : ℝ) :
    Function.Periodic (packetLevelIndicator m z) 1 := by
  classical
  intro t
  have hp : packet m (t + 1) = packet m t := by
    simpa only [Int.cast_one] using packet_add_int m t 1
  simp only [packetLevelIndicator, Set.indicator_apply, packetLevelSet, Set.mem_setOf_eq, hp]

private theorem packetLevelIndicator_intervalIntegrable (m : ℕ) (z a b : ℝ) :
    IntervalIntegrable (packetLevelIndicator m z) volume a b :=
  ⟨intervalIntegrable_const.1.indicator (packetLevelSet_measurable m z),
    intervalIntegrable_const.2.indicator (packetLevelSet_measurable m z)⟩

private theorem packetLevelIndicator_integral (m : ℕ) (z : ℝ) :
    (∫ t in (0 : ℝ)..1, packetLevelIndicator m z t) =
      volume.real (packetLevelSet m z ∩ Set.Icc 0 1) := by
  unfold packetLevelIndicator
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_indicator (packetLevelSet_measurable m z),
    Measure.restrict_restrict (packetLevelSet_measurable m z)]
  simp

private noncomputable def dyadicTailWeight (m j : ℕ) (t : ℝ) : ℝ :=
  packetLevelIndicator (m - j) (dyadicTailThreshold m j) ((2 : ℝ) ^ j * t)

private theorem dyadicTailWeight_measurable (m j : ℕ) : Measurable (dyadicTailWeight m j) := by
  have hBase : Measurable (packetLevelIndicator (m - j) (dyadicTailThreshold m j)) :=
    measurable_const.indicator (packetLevelSet_measurable _ _)
  exact hBase.comp (continuous_const.mul continuous_id).measurable

private theorem dyadicTailWeight_bounds (m j : ℕ) (t : ℝ) :
    0 ≤ dyadicTailWeight m j t ∧ dyadicTailWeight m j t ≤ 1 := by
  classical
  simp only [dyadicTailWeight, packetLevelIndicator, Set.indicator_apply]
  split <;> norm_num

private theorem dyadicTailWeight_periodic (m j : ℕ) :
    Function.Periodic (dyadicTailWeight m j) (1 / ((2 ^ j : ℕ) : ℝ)) := by
  intro t
  have hPow : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hUnit : (2 : ℝ) ^ j * (1 / (2 : ℝ) ^ j) = 1 := by rw [one_div, mul_inv_cancel₀ hPow]
  simp only [dyadicTailWeight, Nat.cast_pow, Nat.cast_ofNat, mul_add, hUnit]
  exact packetLevelIndicator_periodic _ _ _

private theorem dyadicTailWeight_integral_le {m j : ℕ} (hj : j < m)
    (hz : 0 ≤ dyadicTailThreshold m j) :
    (∫ t in (0 : ℝ)..1, dyadicTailWeight m j t) ≤ dyadicTailProbabilityBound m j := by
  let z := dyadicTailThreshold m j
  let r : ℝ := ((m - j : ℕ) : ℝ)
  let Q : ℕ := 2 ^ j
  let g := packetLevelIndicator (m - j) z
  have hr : 0 < r := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj)
  have hScale : (Q : ℝ) = (2 : ℝ) ^ j := by simp [Q]
  have hQ : (Q : ℝ) ≠ 0 := by rw [hScale]; positivity
  have hLong : (∫ t in (0 : ℝ)..(Q : ℝ), g t) = (Q : ℝ) * (∫ t in (0 : ℝ)..1, g t) := by
    have he := (packetLevelIndicator_periodic (m - j) z).intervalIntegral_add_zsmul_eq (Q : ℤ) 0
      (packetLevelIndicator_intervalIntegrable (m - j) z)
    simpa only [g, zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] using he
  have hRescale :
      (∫ t in (0 : ℝ)..1, dyadicTailWeight m j t) = ∫ t in (0 : ℝ)..1, g t := by
    change (∫ t in (0 : ℝ)..1, g ((2 : ℝ) ^ j * t)) = _
    rw [← hScale, intervalIntegral.integral_comp_mul_left g hQ, mul_zero, mul_one, smul_eq_mul,
      hLong, ← mul_assoc, inv_mul_cancel₀ hQ, one_mul]
  have hMoment : (∫ t in (0 : ℝ)..1, g t) ≤ Real.exp (r * ((z / r) ^ 2 / 2) - (z / r) * z) := by
    dsimp only [g]
    rw [packetLevelIndicator_integral]
    exact packet_superlevel_measure_le_exp _ _ _ (div_nonneg hz hr.le)
  rw [hRescale]
  change _ ≤ Real.exp (-(z ^ 2) / (2 * r))
  refine hMoment.trans_eq (congrArg Real.exp ?_)
  field_simp [hr.ne'] <;> ring

private theorem relaxedHalfheight_le_dyadicTailWeight {m j : ℕ} (hj : j ≤ m)
    {t : ℝ} (ht : (m : ℝ) / 2 - 2 < packet m t) :
    dyadicTailWeight m j t = 1 := by
  have hs := packet_prefix_tail j (m - j) t
  rw [Nat.add_sub_of_le hj] at hs
  have hp := packet_le_length j t
  have hu : (2 : ℝ) ^ j * t ∈ packetLevelSet (m - j) (dyadicTailThreshold m j) := by
    change (m : ℝ) / 2 - (j : ℝ) - 2 < packet (m - j) ((2 : ℝ) ^ j * t)
    linarith only [ht, hs, hp]
  exact Set.indicator_of_mem hu _

/-- A measurable weight supported by the relaxed half-height packet has
small energy on any frequency set with distinct residues on the tail grid. -/
theorem integerFrequencyEnergy_relaxedHalfheight_integral_le
    {ι : Type*} {m j : ℕ} (hj : j < m) (hz : 0 ≤ dyadicTailThreshold m j)
    (S : Finset ι) (k : ι → ℤ) (c : ι → ℂ)
    (hDistinct : ∀ i ∈ S, ∀ l ∈ S, Int.ModEq ((2 ^ j : ℕ) : ℤ) (k i) (k l) → i = l)
    {w : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1)
    (hSupport : ∀ t, packet m t ≤ (m : ℝ) / 2 - 2 → w t = 0) :
    (∫ t in (0 : ℝ)..1, w t * integerFrequencyEnergy S k c t) ≤
      dyadicTailProbabilityBound m j * (∑ i ∈ S, ‖c i‖ ^ 2) := by
  let E := integerFrequencyEnergy S k c
  have hE : Continuous E := by unfold E integerFrequencyEnergy integerFourierPhase; fun_prop
  have hE0 (t : ℝ) : 0 ≤ E t := sq_nonneg _
  have hInt (u : ℝ → ℝ) (hu : Measurable u) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) :
      IntervalIntegrable (fun t => u t * E t) volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine ((hE.intervalIntegrable (μ := volume) 0 1).def').mono_nonneg
      (hu.mul hE.measurable).aestronglyMeasurable (ae_of_all _ fun t => mul_nonneg (hu0 t) (hE0 t)) ?_
    exact ae_of_all _ fun t => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hu1 t) (hE0 t)
  have hPoint (t : ℝ) : w t ≤ dyadicTailWeight m j t := by
    by_cases ht : (m : ℝ) / 2 - 2 < packet m t
    · rw [relaxedHalfheight_le_dyadicTailWeight hj.le ht]
      exact hw1 t
    · rw [hSupport t (not_lt.mp ht)]
      exact (dyadicTailWeight_bounds m j t).1
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, dyadicTailWeight m j t * E t :=
      intervalIntegral.integral_mono_on zero_le_one (hInt w hw hw0 hw1)
        (hInt _ (dyadicTailWeight_measurable m j) (fun t => (dyadicTailWeight_bounds m j t).1)
          (fun t => (dyadicTailWeight_bounds m j t).2))
        (fun t _ => mul_le_mul_of_nonneg_right (hPoint t) (hE0 t))
    _ = (∫ t in (0 : ℝ)..1, dyadicTailWeight m j t) * (∑ i ∈ S, ‖c i‖ ^ 2) :=
      integerFrequencyEnergy_weighted_integral_eq (pow_pos (by decide : 0 < (2 : ℕ)) j)
        S k c hDistinct (dyadicTailWeight_measurable m j) (fun t => (dyadicTailWeight_bounds m j t).1)
        (fun t => (dyadicTailWeight_bounds m j t).2) (dyadicTailWeight_periodic m j)
    _ ≤ _ := mul_le_mul_of_nonneg_right (dyadicTailWeight_integral_le hj hz)
      (sum_nonneg fun _ _ => sq_nonneg _)

/-- The relaxed half-height estimate for a short progression also holds
after any common real translation of the phase. -/
theorem dyadicAP_relaxedHalfheight_integral_le
    {m j H d : ℕ} (hj : j < m) (hz : 0 ≤ dyadicTailThreshold m j)
    (hH : H ≤ (2 ^ j) / (2 ^ j).gcd d)
    (D : Set ℝ) (hD : MeasurableSet D)
    (hHalf : ∀ t ∈ D, (m : ℝ) / 2 - 2 < packet m t)
    (b : ℤ) (c : ℕ → ℂ) (β : ℝ) :
    (∫ t in (0 : ℝ)..1, D.indicator (fun u =>
      integerFrequencyEnergy (range H) (fun i => b + (d : ℤ) * i) c (u + β)) t) ≤
      dyadicTailProbabilityBound m j * (∑ i ∈ range H, ‖c i‖ ^ 2) := by
  let k (i : ℕ) := b + (d : ℤ) * i
  let c' (i : ℕ) := c i * integerFourierPhase (k i) β
  let w := D.indicator (fun _ => (1 : ℝ))
  have hPhase (i : ℕ) (t : ℝ) :
      integerFourierPhase (k i) (t + β) =
        integerFourierPhase (k i) β * integerFourierPhase (k i) t := by
    unfold integerFourierPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hRephase (t : ℝ) :
      integerFrequencyEnergy (range H) k c (t + β) = integerFrequencyEnergy (range H) k c' t := by
    simp only [integerFrequencyEnergy, hPhase, c', mul_assoc]
  have hNorm (i : ℕ) : ‖c' i‖ ^ 2 = ‖c i‖ ^ 2 := by
    simp only [c', norm_mul, integerFourierPhase, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hW (t : ℝ) : 0 ≤ w t ∧ w t ≤ 1 := by
    classical
    simp only [w, Set.indicator_apply]
    split <;> norm_num
  have hSupport (t : ℝ) (ht : packet m t ≤ (m : ℝ) / 2 - 2) : w t = 0 :=
    Set.indicator_of_notMem (fun htD => (not_lt.mpr ht) (hHalf t htD)) _
  have hTerm (t : ℝ) :
      D.indicator (fun u => integerFrequencyEnergy (range H) k c (u + β)) t =
        w t * integerFrequencyEnergy (range H) k c' t := by
    classical
    by_cases ht : t ∈ D <;> simp [ht, w, hRephase]
  change (∫ t in (0 : ℝ)..1, D.indicator
    (fun u => integerFrequencyEnergy (range H) k c (u + β)) t) ≤ _
  simp only [hTerm, ← hNorm]
  exact integerFrequencyEnergy_relaxedHalfheight_integral_le hj hz (range H) k c'
    (grid_arithmeticProgression_distinct_residues (by positivity) hH b)
    (measurable_const.indicator hD) (fun t => (hW t).1) (fun t => (hW t).2) hSupport

section HardLagWindow

noncomputable def hardLagWindowKernel (R : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ r ∈ R.image (fun r => -r), integerFourierPhase r t

private theorem hardLagWindowKernel_mul_phase_integral (R : Finset ℤ) (k : ℤ) :
    (∫ t in (0 : ℝ)..1, hardLagWindowKernel R t * integerFourierPhase k t) =
      if k ∈ R then 1 else 0 := by
  have hMem : -k ∈ R.image (fun r => -r) ↔ k ∈ R := by simp
  simpa only [hMem, hardLagWindowKernel, one_mul] using
    integral_finite_fourier_sum_mul_phase (R.image (fun r => -r)) (fun _ => 1) k

private theorem window_phase_mul_conj (k l : ℤ) (t : ℝ) :
    integerFourierPhase k t * conj (integerFourierPhase l t) =
      integerFourierPhase (k - l) t := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A hard window on the index differences is exactly the Fourier integral
of the product of two complete phase-twisted blocks. -/
theorem hardLagWindow_cross_eq_integral {ι κ : Type*}
    (S : Finset ι) (T : Finset κ) (u : ι → ℤ) (v : κ → ℤ)
    (a : ι → ℂ) (b : κ → ℂ) (R : Finset ℤ) :
    (∑ i ∈ S, ∑ l ∈ T, if u i - v l ∈ R then a i * conj (b l) else 0) =
      ∫ t in (0 : ℝ)..1, hardLagWindowKernel R t *
        ((∑ i ∈ S, a i * integerFourierPhase (u i) t) *
          conj (∑ l ∈ T, b l * integerFourierPhase (v l) t)) := by
  let F (i : ι) (l : κ) (t : ℝ) :=
    hardLagWindowKernel R t * ((a i * conj (b l)) * integerFourierPhase (u i - v l) t)
  have hF (i : ι) (l : κ) : Continuous (F i l) := by
    unfold F hardLagWindowKernel integerFourierPhase
    fun_prop
  have hExpand (t : ℝ) :
      hardLagWindowKernel R t * ((∑ i ∈ S, a i * integerFourierPhase (u i) t) *
        conj (∑ l ∈ T, b l * integerFourierPhase (v l) t)) =
      ∑ i ∈ S, ∑ l ∈ T, F i l t := by
    rw [map_sum, sum_mul_sum]
    simp only [map_mul, mul_sum]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun l _ => ?_))
    rw [mul_mul_mul_comm (a i), window_phase_mul_conj]
  symm
  simp_rw [hExpand]
  have hSum (i : ι) : Continuous (fun t => ∑ l ∈ T, F i l t) :=
    continuous_finsetSum _ (fun l _ => hF i l)
  rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ l ∈ T, F i l t)
    (fun i _ => (hSum i).intervalIntegrable ..)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun l _ => (hF i l).intervalIntegrable ..)]
  apply sum_congr rfl
  intro l _
  have hMove : F i l = fun t => (a i * conj (b l)) *
      (hardLagWindowKernel R t * integerFourierPhase (u i - v l) t) := by
    funext t
    exact mul_left_comm _ _ _
  rw [hMove, intervalIntegral.integral_const_mul, hardLagWindowKernel_mul_phase_integral]
  split <;> simp only [mul_one, mul_zero]

private theorem card_le_three_of_sub_le_two (S : Finset ℤ)
    (hSpan : ∀ i ∈ S, ∀ l ∈ S, l - i ≤ 2) : S.card ≤ 3 := by
  by_cases hS : S.Nonempty
  · let b := S.min' hS
    have hb : b ∈ S := S.min'_mem hS
    have hSub : S ⊆ Icc b (b + 2) := by
      intro i hi
      exact mem_Icc.mpr ⟨S.min'_le i hi, by have := hSpan b hb i hi; omega⟩
    have hCard : (Icc b (b + 2)).card = 3 := by rw [Int.card_Icc]; omega
    exact (card_le_card hSub).trans_eq hCard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, card_empty]
    decide

/-- A block of length H can meet at most three opposite blocks through
an integer difference window of length H. The block and window origins may be negative. -/
theorem hardLagWindow_neighbor_card_le_three {H : ℤ} (hH : 0 < H)
    (B a : ℤ) (S : Finset ℤ)
    (hEdges : ∀ i ∈ S, ∃ u v : ℤ,
      u ∈ Ico (B * H) ((B + 1) * H) ∧ v ∈ Ico (i * H) ((i + 1) * H) ∧
        u - v ∈ Ico a (a + H)) :
    S.card ≤ 3 := by
  apply card_le_three_of_sub_le_two
  intro i hi l hl
  obtain ⟨u, v, hu, hv, hw⟩ := hEdges i hi
  obtain ⟨u', v', hu', hv', hw'⟩ := hEdges l hl
  simp only [mem_Ico] at hu hv hw hu' hv' hw'
  by_contra! hFar
  have hOrder : (i + 3) * H ≤ l * H :=
    mul_le_mul_of_nonneg_right (by omega) hH.le
  have hInput : u' - u < H := by linarith only [hu.1, hu'.2, add_mul B 1 H, one_mul H]
  have hOutput : 2 * H < v' - v := by
    linarith only [hv.2, hv'.1, hOrder, add_mul i 1 H, add_mul i 3 H, one_mul H]
  linarith only [hInput, hOutput, hw.2, hw'.1]

/-- The same degree bound holds with the other end fixed. -/
theorem hardLagWindow_reverse_neighbor_card_le_three {H : ℤ} (hH : 0 < H)
    (B a : ℤ) (S : Finset ℤ)
    (hEdges : ∀ i ∈ S, ∃ u v : ℤ,
      u ∈ Ico (i * H) ((i + 1) * H) ∧ v ∈ Ico (B * H) ((B + 1) * H) ∧
        u - v ∈ Ico a (a + H)) :
    S.card ≤ 3 := by
  apply hardLagWindow_neighbor_card_le_three hH B (1 - a - H)
  intro i hi
  obtain ⟨u, v, hu, hv, hw⟩ := hEdges i hi
  refine ⟨v, u, hv, hu, ?_⟩
  simp only [mem_Ico] at hw ⊢
  omega

/-- Complete phase-twisted block energies control a center-weighted hard
window sum. The logarithmic loss may enter through any common kernel majorant. -/
theorem norm_hardLagWindow_center_sum_le {V X : Type*} [DecidableEq V]
    (P : Finset V) (G : Finset (V × V)) (degree : ℕ)
    (hVertices : G ⊆ P.product P)
    (hOut : ∀ i ∈ P, (G.filter fun e => e.1 = i).card ≤ degree)
    (hIn : ∀ i ∈ P, (G.filter fun e => e.2 = i).card ≤ degree)
    (C : Finset X) (w : X → ℂ)
    (S : V → Finset ℕ) (u : V → ℕ → ℤ) (a : X → V → ℕ → ℂ)
    (R : V × V → Finset ℤ) {M : ℝ → ℝ}
    (hMI : IntervalIntegrable M volume 0 1) (hM : ∀ t, 0 ≤ M t)
    (hK : ∀ e ∈ G, ∀ t, ‖hardLagWindowKernel (R e) t‖ ≤ M t)
    {B : ℝ}
    (hB : ∀ t, (∑ x ∈ C, ‖w x‖ * ∑ i ∈ P,
      ‖∑ j ∈ S i, a x i j * integerFourierPhase (u i j) t‖ ^ 2) ≤ B) :
    ‖∑ x ∈ C, w x * ∑ e ∈ G, ∑ j ∈ S e.1, ∑ l ∈ S e.2,
      if u e.1 j - u e.2 l ∈ R e then a x e.1 j * conj (a x e.2 l) else 0‖ ≤
      (degree : ℝ) * B * (∫ t in (0 : ℝ)..1, M t) := by
  let f (t : ℝ) (x : X) (i : V) := ∑ j ∈ S i, a x i j * integerFourierPhase (u i j) t
  let L (x : X) (e : V × V) (t : ℝ) :=
    hardLagWindowKernel (R e) t * (f t x e.1 * conj (f t x e.2))
  let F (t : ℝ) := ∑ x ∈ C, w x * ∑ e ∈ G, L x e t
  have hL (x : X) (e : V × V) : Continuous (L x e) := by
    unfold L f hardLagWindowKernel integerFourierPhase
    fun_prop
  have hC (x : X) : Continuous (fun t => ∑ e ∈ G, L x e t) :=
    continuous_finsetSum _ (fun e _ => hL x e)
  have hF : Continuous F :=
    continuous_finsetSum _ (fun x _ => continuous_const.mul (hC x))
  have hEdge (x : X) (e : V × V) :
      (∑ j ∈ S e.1, ∑ l ∈ S e.2,
        if u e.1 j - u e.2 l ∈ R e then a x e.1 j * conj (a x e.2 l) else 0) =
          ∫ t in (0 : ℝ)..1, L x e t :=
    hardLagWindow_cross_eq_integral _ _ _ _ _ _ _
  have hSum :
      (∑ x ∈ C, w x * ∑ e ∈ G, ∑ j ∈ S e.1, ∑ l ∈ S e.2,
        if u e.1 j - u e.2 l ∈ R e then a x e.1 j * conj (a x e.2 l) else 0) =
          ∫ t in (0 : ℝ)..1, F t := by
    simp_rw [hEdge]
    unfold F
    rw [intervalIntegral.integral_finsetSum (fun x _ =>
      (continuous_const.mul (hC x)).intervalIntegrable ..)]
    apply sum_congr rfl
    intro x _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun e _ => (hL x e).intervalIntegrable ..)]
  have hGraph (x : X) (t : ℝ) :
      ‖∑ e ∈ G, L x e t‖ ≤ M t * ((degree : ℝ) * ∑ i ∈ P, ‖f t x i‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ e ∈ G, M t * ‖f t x e.1 * conj (f t x e.2)‖ := by
        apply sum_le_sum
        intro e he
        rw [L, norm_mul]
        exact mul_le_mul_of_nonneg_right (hK e he t) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_norm_factorGraph_le P G degree hVertices hOut hIn (f t x)) (hM t)
  have hPoint (t : ℝ) : ‖F t‖ ≤ (degree : ℝ) * B * M t := by
    unfold F
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ C, ‖w x‖ * (M t * ((degree : ℝ) * ∑ i ∈ P, ‖f t x i‖ ^ 2)) := by
        apply sum_le_sum
        intro x _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hGraph x t) (norm_nonneg _)
      _ = (M t * (degree : ℝ)) * (∑ x ∈ C, ‖w x‖ * ∑ i ∈ P, ‖f t x i‖ ^ 2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        ring
      _ ≤ (M t * (degree : ℝ)) * B :=
        mul_le_mul_of_nonneg_left (hB t) (mul_nonneg (hM t) (Nat.cast_nonneg _))
      _ = _ := by ring
  rw [hSum]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (degree : ℝ) * B * M t :=
      intervalIntegral.integral_mono_on zero_le_one (hF.norm.intervalIntegrable ..)
        (hMI.const_mul _) (fun t _ => hPoint t)
    _ = _ := by rw [intervalIntegral.integral_const_mul]

end HardLagWindow

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.integerFrequencyEnergy_relaxedHalfheight_integral_le
#print axioms Goldbach.PrivateResearch.dyadicAP_relaxedHalfheight_integral_le
#print axioms Goldbach.PrivateResearch.hardLagWindow_cross_eq_integral
#print axioms Goldbach.PrivateResearch.hardLagWindow_neighbor_card_le_three
#print axioms Goldbach.PrivateResearch.hardLagWindow_reverse_neighbor_card_le_three
#print axioms Goldbach.PrivateResearch.norm_hardLagWindow_center_sum_le
