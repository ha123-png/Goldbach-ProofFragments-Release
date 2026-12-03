import GuardedRamanujanModel
import RamanujanModelTail

open Finset MeasureTheory OAI.Problem337
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

/-- The positive model on a band of denominators, with the same flat kernel
and reduced numerator convention as the full truncated model. -/
noncomputable def pairModelBandEnergy (B S Q : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Ioc S Q, ((μ q : ℝ) / (q.totient : ℝ))^2 *
    ∑ a ∈ reducedNumerators q, flatIntervalEnergy B (t - (a : ℝ) / q)

theorem truncatedPairModelEnergy_add_band (B : ℕ) {S Q : ℕ} (hSQ : S ≤ Q) (t : ℝ) :
    truncatedPairModelEnergy B S t + pairModelBandEnergy B S Q t =
      truncatedPairModelEnergy B Q t := by
  have hDisjoint : Disjoint (Icc 1 S) (Ioc S Q) :=
    disjoint_left.mpr fun q hq₁ hq₂ => (not_lt_of_ge (mem_Icc.mp hq₁).2) (mem_Ioc.mp hq₂).1
  have hUnion : Icc 1 S ∪ Ioc S Q = Icc 1 Q := by
    ext q
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  unfold truncatedPairModelEnergy pairModelBandEnergy
  rw [← sum_union hDisjoint, hUnion]

private theorem intervalIntegrable_weight_mul_continuous {w f : ℝ → ℝ} (hw : Measurable w)
    (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun t => w t * f t) volume a b := by
  refine (hf.norm.intervalIntegrable a b).mono_fun' (hw.mul hf.measurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by
    change ‖w t * f t‖ ≤ ‖f t‖
    rw [norm_mul, Real.norm_of_nonneg (hw₀ t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw₁ t)

theorem flatIntervalEnergy_continuous (B : ℕ) : Continuous (flatIntervalEnergy B) := by
  unfold flatIntervalEnergy RealPhase.phase
  fun_prop

theorem flatIntervalEnergy_periodic (B : ℕ) : Function.Periodic (flatIntervalEnergy B) 1 := by
  have hPhase (k : ℕ) : RealPhase.phase (k : ℝ) = 1 := by
    have he : RealPhase.phase (k : ℝ) =
        Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      unfold RealPhase.phase
      congr 1
      push_cast
      ring
    rw [he, Complex.exp_nat_mul_two_pi_mul_I]
  intro t
  simp only [flatIntervalEnergy, mul_add, mul_one, RealPhase.phase_add, hPhase, mul_one]

private theorem flatIntervalEnergy_eq_shiftPhase (B : ℕ) (t : ℝ) :
    flatIntervalEnergy B t = ‖ramanujanPhaseSum (range B) t‖^2 := by
  simp only [flatIntervalEnergy, ramanujanPhaseSum, RealPhase.phase, mul_comm Complex.I]

private theorem norm_shiftedRamanujanModel_sq_eq_flat (B q : ℕ) (β : ℝ) :
    ‖shiftedRamanujanModel (range B) q β‖^2 =
      ((μ q : ℝ) / (q.totient : ℝ))^2 * flatIntervalEnergy B β := by
  have he : (μ q : ℂ) / (q.totient : ℂ) =
      (((μ q : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [shiftedRamanujanModel, norm_mul, mul_pow, he, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, flatIntervalEnergy_eq_shiftPhase]

/-- Integrating the displaced row through a whole period is the same as
integrating its positive rational-center model over the circle. -/
theorem shifted_ramanujan_model_row_eq_circle (B q : ℕ) {w : ℝ → ℝ}
    (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1)
    (hPer : Function.Periodic w 1) :
    shiftedRamanujanModelArcEnergy (range B) (reducedNumerators q) q w (1/2) =
      ∫ t in (0 : ℝ)..1, w t * (((μ q : ℝ) / (q.totient : ℝ))^2 *
        ∑ a ∈ reducedNumerators q, flatIntervalEnergy B (t - (a : ℝ) / q)) := by
  let C := ((μ q : ℝ) / (q.totient : ℝ))^2
  let K := flatIntervalEnergy B
  let A := reducedNumerators q
  have hK : Continuous K := flatIntervalEnergy_continuous B
  have hP : Function.Periodic K 1 := flatIntervalEnergy_periodic B
  have hShift (a : ℕ) :
      (∫ β in (-(1/2) : ℝ)..1/2, w ((a : ℝ) / q + β) * (C * K β)) =
        ∫ t in (0 : ℝ)..1, w t * (C * K (t - (a : ℝ) / q)) := by
    let c := (a : ℝ) / q
    let f (t : ℝ) := w t * (C * K (t-c))
    have hp : Function.Periodic f 1 := by
      intro t
      change w (t+1) * (C * K (t+1-c)) = w t * (C * K (t-c))
      rw [hPer t, show t+1-c = (t-c)+1 by ring, hP (t-c)]
    calc
      _ = ∫ β in (-(1/2) : ℝ)..1/2, f (β+c) := by
        apply intervalIntegral.integral_congr
        intro β _
        simp only [f, add_sub_cancel_right]
        rw [add_comm β c]
      _ = ∫ t in (-(1/2) : ℝ)+c..1/2+c, f t := intervalIntegral.integral_comp_add_right (f := f) c
      _ = _ := by
        have he := hp.intervalIntegral_add_eq (-(1/2)+c) 0
        rw [show -(1/2)+c+(1:ℝ) = 1/2+c by ring, zero_add] at he
        exact he
  have hLeft (a : ℕ) (_ : a ∈ A) :
      IntervalIntegrable (fun β => w ((a : ℝ) / q + β) * (C * K β)) volume (-(1/2)) (1/2) :=
    intervalIntegrable_weight_mul_continuous (hw.comp (measurable_const.add measurable_id))
      (fun _ => hw₀ _) (fun _ => hw₁ _) (continuous_const.mul hK) _ _
  have hRight (a : ℕ) (_ : a ∈ A) :
      IntervalIntegrable (fun t => w t * (C * K (t-(a : ℝ)/q))) volume 0 1 :=
    intervalIntegrable_weight_mul_continuous hw hw₀ hw₁
      (continuous_const.mul (hK.comp (continuous_id.sub continuous_const))) _ _
  have hExpandLeft (β : ℝ) :
      (∑ a ∈ A, w ((a : ℝ) / q + β)) * ‖shiftedRamanujanModel (range B) q β‖^2 =
        ∑ a ∈ A, w ((a : ℝ) / q + β) * (C * K β) := by
    rw [norm_shiftedRamanujanModel_sq_eq_flat, Finset.sum_mul]
  have hExpandRight (t : ℝ) :
      w t * (C * ∑ a ∈ A, K (t-(a : ℝ)/q)) =
        ∑ a ∈ A, w t * (C * K (t-(a : ℝ)/q)) := by
    calc
      _ = w t * (∑ a ∈ A, C * K (t-(a : ℝ)/q)) := by rw [Finset.mul_sum]
      _ = _ := by rw [Finset.mul_sum]
  change (∫ β in (-(1/2) : ℝ)..1/2,
    (∑ a ∈ A, w ((a : ℝ) / q + β)) * ‖shiftedRamanujanModel (range B) q β‖^2) =
    ∫ t in (0 : ℝ)..1, w t * (C * ∑ a ∈ A, K (t-(a : ℝ)/q))
  simp_rw [hExpandLeft, hExpandRight]
  rw [intervalIntegral.integral_finsetSum hLeft, intervalIntegral.integral_finsetSum hRight]
  exact sum_congr rfl fun a _ => hShift a

/-- The sum over the translated rows is the whole-circle integral of the
band model weighted by the original periodic packet weight. -/
theorem shifted_ramanujan_model_band_eq_circle (B S Q : ℕ) {w : ℝ → ℝ}
    (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1)
    (hPer : Function.Periodic w 1) :
    (∑ q ∈ Ioc S Q, shiftedRamanujanModelArcEnergy (range B) (reducedNumerators q) q w (1/2)) =
      ∫ t in (0 : ℝ)..1, w t * pairModelBandEnergy B S Q t := by
  simp_rw [shifted_ramanujan_model_row_eq_circle B _ hw hw₀ hw₁ hPer]
  have hExpand (t : ℝ) : w t * pairModelBandEnergy B S Q t =
      ∑ q ∈ Ioc S Q, w t * (((μ q : ℝ) / (q.totient : ℝ))^2 *
        ∑ a ∈ reducedNumerators q, flatIntervalEnergy B (t-(a : ℝ)/q)) := by
    rw [pairModelBandEnergy, Finset.mul_sum]
  simp_rw [hExpand]
  symm
  apply intervalIntegral.integral_finsetSum
  intro q _
  apply intervalIntegrable_weight_mul_continuous hw hw₀ hw₁
  have hSum : Continuous (fun t : ℝ =>
      ∑ a ∈ reducedNumerators q, flatIntervalEnergy B (t-(a : ℝ)/q)) :=
    continuous_finsetSum (reducedNumerators q) (fun a _ =>
      (flatIntervalEnergy_continuous B).comp (continuous_id.sub continuous_const))
  exact continuous_const.mul hSum

/-- The existing shifted Ramanujan estimate on a full displacement interval
gives the full-circle model tail, uniformly in the flat interval length. -/
theorem pairModelCircleTail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n B S Q : ℕ}, 2^49 ≤ S → Q ≤ n → B ≤ n+1 →
      ∀ (w : ℝ → ℝ), Measurable w → (∀ t, 0 ≤ w t) → (∀ t, w t ≤ 1) →
      Function.Periodic w 1 →
      (∀ t, packet (length n) t ≤ (length n : ℝ)/2-2 → w t ≤ 0) →
      (∫ t in (0 : ℝ)..1, w t * pairModelBandEnergy B S Q t) ≤
        C * ((n : ℝ)+1) * (S : ℝ)^(-(1/24000) : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := shifted_ramanujan_model_tail_le
  refine ⟨C, hC, ?_⟩
  intro n B S Q hS hQ hB w hw hw₀ hw₁ hPer hLow
  rw [← shifted_ramanujan_model_band_eq_circle B S Q hw hw₀ hw₁ hPer]
  simpa only using hTail hS hQ (range B) (range_subset_range.mpr hB)
    reducedNumerators (fun _ => filter_subset _ _) w hw hw₀ hw₁ hLow
    (fun _ => (1/2 : ℝ)) (fun _ => by norm_num) (fun _ => le_rfl)

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.shifted_ramanujan_model_row_eq_circle
#print axioms Goldbach.PrivateResearch.FrozenFarey.shifted_ramanujan_model_band_eq_circle
#print axioms Goldbach.PrivateResearch.FrozenFarey.pairModelCircleTail_le
