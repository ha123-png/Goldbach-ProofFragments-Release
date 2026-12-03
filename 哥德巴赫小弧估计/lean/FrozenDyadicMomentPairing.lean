import ImprovedPacketTail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

/-- Each step chooses one signed frequency from the frozen packet. -/
def dyadicLagSum (k : ℕ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, c, h => c h
  | r+1, c, h => ∑ j ∈ range k, (dyadicLagSum k r c (h+(2:ℤ)^(j+1)) +
      dyadicLagSum k r c (h-(2:ℤ)^(j+1)))

noncomputable def realLagCos (h : ℤ) (t : ℝ) : ℝ := Real.cos (2*Real.pi*((h:ℝ)*t))

private theorem packet_mul_lagCos (k : ℕ) (h : ℤ) (t : ℝ) :
    (2*ImprovedPacketTail.packet k t)*realLagCos h t =
      ∑ j ∈ range k, (realLagCos (h+(2:ℤ)^(j+1)) t + realLagCos (h-(2:ℤ)^(j+1)) t) := by
  unfold ImprovedPacketTail.packet
  calc
    _ = ∑ j ∈ range k, 2*(Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)*realLagCos h t) := by
      rw [← mul_sum,← sum_mul]; ring
    _ = _ := by
      apply sum_congr rfl
      intro j _
      unfold realLagCos
      push_cast
      let a := 2*Real.pi*((h:ℝ)*t)
      let b := 2*Real.pi*(2:ℝ)^(j+1)*t
      have ha : 2*Real.pi*(((h:ℝ)+(2:ℝ)^(j+1))*t) = a+b := by dsimp [a,b]; ring
      have hs : 2*Real.pi*(((h:ℝ)-(2:ℝ)^(j+1))*t) = a-b := by dsimp [a,b]; ring
      rw [ha,hs,Real.cos_add,Real.cos_sub]
      change 2*(Real.cos b*Real.cos a) = _
      ring

/-- The Fourier pairing with an even packet power requires only sums of
the indicated signed binary lags. This identity holds for every power. -/
theorem integral_packetPower_eq_dyadicLagSum (k r : ℕ) (f : ℝ → ℝ) (hf : Continuous f) (h : ℤ) :
    (∫ t in (0:ℝ)..1, f t*(2*ImprovedPacketTail.packet k t)^r*realLagCos h t) =
      dyadicLagSum k r (fun d => ∫ t in (0:ℝ)..1, f t*realLagCos d t) h := by
  induction r generalizing h with
  | zero => simp [dyadicLagSum]
  | succ r ih =>
    let A (t : ℝ) := f t*(2*ImprovedPacketTail.packet k t)^r
    have hInt (u : ℤ) : IntervalIntegrable (fun t => A t*realLagCos u t) volume 0 1 := by
      apply Continuous.intervalIntegrable
      dsimp [A,realLagCos,ImprovedPacketTail.packet]
      fun_prop
    have hPt (t : ℝ) :
        f t*(2*ImprovedPacketTail.packet k t)^(r+1)*realLagCos h t =
          ∑ j ∈ range k, (A t*realLagCos (h+(2:ℤ)^(j+1)) t +
            A t*realLagCos (h-(2:ℤ)^(j+1)) t) := by
      calc
        _ = A t*((2*ImprovedPacketTail.packet k t)*realLagCos h t) := by dsimp only [A]; ring
        _ = _ := by rw [packet_mul_lagCos,mul_sum]; simp only [mul_add]
    simp_rw [hPt]
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hInt _).add (hInt _))]
    unfold dyadicLagSum
    apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_add (hInt _) (hInt _)]
    exact congrArg₂ (·+·) (ih (h+(2:ℤ)^(j+1))) (ih (h-(2:ℤ)^(j+1)))

/-- The recursion visits exactly (2k)^r terms, counted with multiplicity. -/
theorem dyadicLagSum_one (k r : ℕ) (h : ℤ) :
    dyadicLagSum k r (fun _ => 1) h = (2*(k:ℝ))^r := by
  induction r generalizing h with
  | zero => simp [dyadicLagSum]
  | succ r ih =>
    simp only [dyadicLagSum,ih,sum_const,card_range,nsmul_eq_mul,pow_succ]
    ring

/-- The normalized moment uses four signed lags at order four and eight at order eight. -/
theorem integral_normalized_packet_power (k r : ℕ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t*(2*ImprovedPacketTail.packet k t/(k:ℝ))^r) =
      dyadicLagSum k r (fun h => ∫ t in (0:ℝ)..1, f t*realLagCos h t) 0 / (k:ℝ)^r := by
  have h := integral_packetPower_eq_dyadicLagSum k r f hf 0
  have hz (t : ℝ) : realLagCos 0 t = 1 := by simp [realLagCos]
  simp only [hz,mul_one] at h
  rw [← h]
  simpa only [div_pow, ← mul_div_assoc] using
    (intervalIntegral.integral_div ((k:ℝ)^r) (fun t : ℝ => f t*(2*ImprovedPacketTail.packet k t)^r)
      (a := (0:ℝ)) (b := (1:ℝ)) (μ := volume))

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.integral_packetPower_eq_dyadicLagSum
#print axioms Goldbach.PrivateResearch.FrozenFarey.integral_normalized_packet_power
