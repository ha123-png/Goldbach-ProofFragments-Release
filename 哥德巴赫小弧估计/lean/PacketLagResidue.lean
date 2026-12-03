import ShiftedPacketGrid
import CardinalFejerGrid
import SharpPolynomialParseval

open Filter Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

private noncomputable def residueTrace (q : ℕ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ a ∈ range q, V (t+(a:ℝ)/q)) / q

private theorem residueTrace_periodic {q : ℕ} (hq : 0 < q) (V : ℝ → ℝ)
    (hp : Function.Periodic V 1) : Function.Periodic (residueTrace q V) (1/(q:ℝ)) := by
  intro t
  let f (a : ℕ) := V (t+(a:ℝ)/q)
  have h0 : f q = f 0 := by simpa [f, Nat.cast_ne_zero.mpr hq.ne'] using hp t
  have h1 : (∑ a ∈ range q, f (a+1)) + f 0 = (∑ a ∈ range q, f a) + f q :=
    (sum_range_succ' f q).symm.trans (sum_range_succ f q)
  rw [h0] at h1
  unfold residueTrace
  congr 1
  have hshift (a : ℕ) : V (t+1/(q:ℝ)+(a:ℝ)/q) = f (a+1) := by
    change V (t+1/(q:ℝ)+(a:ℝ)/q) = V (t+((a+1:ℕ):ℝ)/q)
    congr 1
    push_cast
    ring
  simp_rw [hshift]
  exact add_right_cancel h1

private theorem residueTrace_integral {q : ℕ} (hq : 0 < q) (V : ℝ → ℝ)
    (hc : Continuous V) (hp : Function.Periodic V 1) :
    (∫ t in (0:ℝ)..1, residueTrace q V t) = ∫ t in (0:ℝ)..1, V t := by
  have hs (a : ℕ) : (∫ t in (0:ℝ)..1, V (t+(a:ℝ)/q)) = ∫ t in (0:ℝ)..1, V t := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1:ℝ)] using hp.intervalIntegral_add_eq ((a:ℝ)/q) 0
  unfold residueTrace
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (f := fun (a : ℕ) (t : ℝ) => V (t + (a:ℝ)/q))
    (fun a _ => (hc.comp (continuous_id.add continuous_const)).intervalIntegrable ..)]
  simp_rw [hs]
  rw [sum_const,card_range,nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]

noncomputable def lagCharacterNorm (q : ℕ) (r : ℤ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  ‖∑ a ∈ range q, integerFourierPhase (-r) ((a:ℝ)/q) * (V (t+(a:ℝ)/q):ℂ)‖/(q:ℝ)

private theorem lagCharacterNorm_le_trace (q : ℕ) (r : ℤ) (V : ℝ → ℝ)
    (hV : ∀ t, 0 ≤ V t) (x : ℝ) : lagCharacterNorm q r V x ≤ residueTrace q V x := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro a _
  rw [norm_mul,integerFourierPhase,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (hV _)]

/-- A grid average of the weight controls every signed lag class against
the original energy, including smooth weights that leak beyond the packet. -/
theorem weighted_lag_character_integral_le {q : ℕ} (hq : 0 < q)
    {V w : ℝ → ℝ} (hc : Continuous V) (hp : Function.Periodic V 1) (hV : ∀ t, 0 ≤ V t)
    (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t) {δ : ℝ}
    (hAvg : ∀ α : ℝ, (∑ a ∈ range q, w ((α+(a:ℝ))/q))/(q:ℝ) ≤ δ) (r : ℤ) :
    (∫ t in (0:ℝ)..1, w t * lagCharacterNorm q r V t) ≤ δ * ∫ t in (0:ℝ)..1, V t := by
  have hP : Continuous (residueTrace q V) := by unfold residueTrace; fun_prop
  have hR : Continuous (lagCharacterNorm q r V) := by unfold lagCharacterNorm; fun_prop
  have hpos (t : ℝ) : 0 ≤ residueTrace q V t :=
    div_nonneg (sum_nonneg fun a _ => hV _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∫ t in (0:ℝ)..1, w t * residueTrace q V t :=
      intervalIntegral.integral_mono zero_le_one ((hw.mul hR).intervalIntegrable ..)
        ((hw.mul hP).intervalIntegrable ..) (fun t =>
          mul_le_mul_of_nonneg_left (lagCharacterNorm_le_trace q r V hV t) (hw0 t))
    _ ≤ δ * ∫ t in (0:ℝ)..1, residueTrace q V t :=
      weighted_periodic_integral_le_of_grid_average hq hw hP hpos (residueTrace_periodic hq V hp) hAvg
    _ = _ := by rw [residueTrace_integral hq V hc hp]

private noncomputable def halfPacketCut (m : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (packet m t - ((m:ℝ)/2-2)))

/-- Each lag residue is tested on the same half-packet set. The upper bound
uses the period average of the original nonnegative energy and is uniform
in the chosen residue. -/
theorem packet_lag_character_integral_le {m q j : ℕ} (hq : 0 < q) (hq2 : q.Coprime 2)
    (hj : 0 < j) (hs : 24 ≤ m/j) (hscale : 16*(2:ℝ)^j ≤ q)
    {V : ℝ → ℝ} (hc : Continuous V) (hp : Function.Periodic V 1) (hV : ∀ t, 0 ≤ V t)
    (r : ℤ) {H : Set ℝ} (hH : MeasurableSet H) (hHalf : ∀ t ∈ H, (m:ℝ)/2 < packet m t) :
    (∫ t in (0:ℝ)..1, H.indicator (fun x =>
      ‖∑ a ∈ range q, integerFourierPhase (-r) ((a:ℝ)/q) * (V (x+(a:ℝ)/q):ℂ)‖/(q:ℝ)) t) ≤
      (24 * Real.exp (3/50 - (j:ℝ)/250)) * ∫ t in (0:ℝ)..1, V t := by
  let P := residueTrace q V
  let w := halfPacketCut m
  let R (x : ℝ) := ‖∑ a ∈ range q, integerFourierPhase (-r) ((a:ℝ)/q) *
    (V (x+(a:ℝ)/q):ℂ)‖/(q:ℝ)
  have hP : Continuous P := by
    change Continuous (fun t : ℝ => (∑ a ∈ range q, V (t+(a:ℝ)/q))/(q:ℝ))
    fun_prop
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hw : Continuous w := by
    change Continuous (fun t : ℝ => max 0 (min 1 (packet m t - ((m:ℝ)/2-2))))
    unfold packet
    fun_prop
  have hpos (t : ℝ) : 0 ≤ P t := div_nonneg (sum_nonneg fun a _ => hV _) (Nat.cast_nonneg _)
  have hNorm (x : ℝ) : R x ≤ P x := lagCharacterNorm_le_trace q r V hV x
  have hPt (x : ℝ) : H.indicator R x ≤ w x * P x := by
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx]
      have he : w x = 1 := by
        dsimp [w,halfPacketCut]
        rw [min_eq_left (by linarith only [hHalf x hx]),max_eq_right zero_le_one]
      simpa only [he,one_mul] using hNorm x
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (le_max_left ..) (hpos x)
  have hAvg (α : ℝ) : (∑ a ∈ range q, w ((α+(a:ℝ))/q))/(q:ℝ) ≤
      24 * Real.exp (3/50-(j:ℝ)/250) := by
    have h := odd_shifted_packet_grid_average_le hq hq2 hj hs hscale (α/q) (η:=0) le_rfl w
      (fun _ => max_le zero_le_one (min_le_left ..)) (fun t ht => by
        change max 0 (min 1 _) ≤ 0
        exact max_le le_rfl ((min_le_right ..).trans (sub_nonpos.mpr ht)))
    simpa only [add_div,add_comm (α/(q:ℝ)), zero_add] using h
  change (∫ t in (0:ℝ)..1, H.indicator R t) ≤ _
  calc
    _ ≤ ∫ t in (0:ℝ)..1, w t*P t := intervalIntegral.integral_mono (by norm_num)
      ⟨(hR.intervalIntegrable 0 1).1.indicator hH,
        (hR.intervalIntegrable 0 1).2.indicator hH⟩ ((hw.mul hP).intervalIntegrable ..) hPt
    _ ≤ (24 * Real.exp (3/50 - (j:ℝ)/250)) * ∫ t in (0:ℝ)..1, P t :=
      weighted_periodic_integral_le_of_grid_average hq hw hP hpos (residueTrace_periodic hq V hp) hAvg
    _ = _ := by rw [show (∫ t in (0:ℝ)..1, P t) = _ from residueTrace_integral hq V hc hp]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.packet_lag_character_integral_le
#print axioms Goldbach.PrivateResearch.weighted_lag_character_integral_le
