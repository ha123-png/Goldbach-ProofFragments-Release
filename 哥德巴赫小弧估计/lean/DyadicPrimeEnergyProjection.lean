import LocalPacketDensity
import SharpPolynomialParseval
import SparsePrimeResidual
import DivisibilityProjection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

noncomputable def shiftMean (D : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ a ∈ range D, f (t + (a : ℝ) / (D : ℝ))) / (D : ℝ)

noncomputable def binaryPrefix (k : ℕ) (u : ℝ) : ℝ :=
  packet k (u / 2)

private theorem binaryPrefix_periodic (k : ℕ) : Function.Periodic (binaryPrefix k) 1 := by
  intro t
  unfold binaryPrefix packet
  apply sum_congr rfl
  intro j _
  have hPhase :
      2 * Real.pi * (2 : ℝ) ^ (j + 1) * ((t + 1) / 2) =
      2 * Real.pi * (2 : ℝ) ^ (j + 1) * (t / 2) + ((2 ^ j : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    rw [pow_succ]
    ring
  rw [hPhase, Real.cos_add_nat_mul_two_pi]

private theorem binaryPrefix_one (u : ℝ) : binaryPrefix 1 u = Real.cos (2 * Real.pi * u) := by
  unfold binaryPrefix packet
  simp only [sum_range_one, zero_add, pow_one]
  congr 1
  ring

theorem binaryPrefix_split (j r : ℕ) (u : ℝ) :
    binaryPrefix (j + r) u = binaryPrefix j u + binaryPrefix r ((2 : ℝ) ^ j * u) := by
  unfold binaryPrefix
  rw [packet_prefix_tail]
  congr 2
  ring

private theorem binaryPrefix_succ (j : ℕ) (u : ℝ) :
    binaryPrefix (j + 1) u = Real.cos (2 * Real.pi * u) + binaryPrefix j (2 * u) := by
  rw [Nat.add_comm, binaryPrefix_split, binaryPrefix_one, pow_one]

private theorem binaryPrefix_succ_half (j : ℕ) (u : ℝ) :
    binaryPrefix (j + 1) (u + 1 / 2) = -Real.cos (2 * Real.pi * u) + binaryPrefix j (2 * u) := by
  rw [binaryPrefix_succ, show 2 * Real.pi * (u + 1 / 2) = 2 * Real.pi * u + Real.pi by ring,
    Real.cos_add_pi, show 2 * (u + 1 / 2) = 2 * u + 1 by ring, binaryPrefix_periodic]

private theorem binaryPrefix_pair_bound (j : ℕ) (θ u : ℝ) :
    (Real.exp (θ * binaryPrefix (j + 1) u) + Real.exp (θ * binaryPrefix (j + 1) (u + 1 / 2))) / 2 ≤
      Real.exp (θ^2 / 2) * Real.exp (θ * binaryPrefix j (2 * u)) := by
  let c := Real.cos (2 * Real.pi * u)
  have hc : c ^ 2 ≤ 1 := by
    dsimp only [c]
    nlinarith only [Real.sin_sq_add_cos_sq (2 * Real.pi * u), sq_nonneg (Real.sin (2 * Real.pi * u))]
  have hsq : (θ * c) ^ 2 / 2 ≤ θ ^ 2 / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [mul_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (sq_nonneg θ)
  have hpair :
      (Real.exp (θ * binaryPrefix (j + 1) u) +
          Real.exp (θ * binaryPrefix (j + 1) (u + 1 / 2))) / 2 =
      Real.cosh (θ * c) * Real.exp (θ * binaryPrefix j (2 * u)) := by
    rw [binaryPrefix_succ, binaryPrefix_succ_half]
    change (Real.exp (θ * (c + binaryPrefix j (2 * u))) +
        Real.exp (θ * (-c + binaryPrefix j (2 * u)))) / 2 = _
    rw [mul_add, mul_add, mul_neg, Real.exp_add, Real.exp_add, Real.cosh_eq]
    ring
  rw [hpair]
  exact mul_le_mul_of_nonneg_right
    ((Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr hsq)) (Real.exp_pos _).le

private theorem shiftMean_half_pair (D : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    shiftMean (2 * D) f t =
      (∑ a ∈ range D, (f (t + (a : ℝ) / (2 * (D : ℝ))) +
        f (t + (a : ℝ) / (2 * (D : ℝ)) + 1 / 2)) / 2) / (D : ℝ) := by
  by_cases hD : D = 0
  · simp [hD, shiftMean]
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  unfold shiftMean
  rw [two_mul D, sum_range_add, ← sum_add_distrib]
  push_cast
  simp_rw [← two_mul (D : ℝ)]
  rw [← div_div]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  have he : t + ((D : ℝ) + (a : ℝ)) / (2 * (D : ℝ)) =
      t + (a : ℝ) / (2 * (D : ℝ)) + 1 / 2 := by field_simp; ring
  rw [he]

theorem shiftMean_exp_binaryPrefix_le (j : ℕ) (θ t : ℝ) :
    shiftMean (2^j) (fun x => Real.exp (θ * binaryPrefix j x)) t ≤
      Real.exp ((j : ℝ) * (θ^2 / 2)) := by
  induction j generalizing t with
  | zero =>
      simp [shiftMean, binaryPrefix, packet]
  | succ j ih =>
      rw [pow_succ, mul_comm, shiftMean_half_pair]
      have hTerm (a : ℕ) : 2 * (t + (a : ℝ) / (2 * ((2^j : ℕ) : ℝ))) =
          2 * t + (a : ℝ) / ((2^j : ℕ) : ℝ) := by
        rw [mul_add, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      calc
        _ ≤ (∑ a ∈ range (2^j), Real.exp (θ^2 / 2) *
            Real.exp (θ * binaryPrefix j (2 * t + (a : ℝ) / ((2^j : ℕ) : ℝ)))) /
            ((2^j : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply sum_le_sum
          intro a _
          have h := binaryPrefix_pair_bound j θ (t + (a : ℝ) / (2 * ((2^j : ℕ) : ℝ)))
          rwa [hTerm a] at h
        _ = Real.exp (θ^2 / 2) * shiftMean (2^j) (fun x => Real.exp (θ * binaryPrefix j x)) (2 * t) := by
          rw [shiftMean, ← mul_div_assoc, mul_sum]
        _ ≤ Real.exp (θ^2 / 2) * Real.exp ((j : ℝ) * (θ^2 / 2)) :=
          mul_le_mul_of_nonneg_left (ih (2 * t)) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

noncomputable def binaryHalfMask (k : ℕ) (u : ℝ) : ℝ :=
  ({x : ℝ | (k : ℝ) / 2 < binaryPrefix k x}).indicator (fun _ => 1) u

theorem shiftMean_binaryHalfMask_le {k j : ℕ} (hj : j ≤ k) {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    shiftMean (2^j) (binaryHalfMask k) t ≤
      Real.exp ((j : ℝ) * (θ^2 / 2) - θ * ((j : ℝ) - (k : ℝ) / 2)) := by
  have hPoint (u : ℝ) : binaryHalfMask k u ≤
      Real.exp (-θ * ((j : ℝ) - (k : ℝ) / 2)) * Real.exp (θ * binaryPrefix j u) := by
    unfold binaryHalfMask
    by_cases hu : (k : ℝ) / 2 < binaryPrefix k u
    · rw [Set.indicator_of_mem (show u ∈ {x : ℝ | (k : ℝ) / 2 < binaryPrefix k x} from hu),
        ← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hSplit := binaryPrefix_split j (k - j) u
      rw [Nat.add_sub_of_le hj] at hSplit
      have hBound : binaryPrefix (k - j) ((2 : ℝ) ^ j * u) ≤ ((k - j : ℕ) : ℝ) :=
        packet_le_length _ _
      rw [Nat.cast_sub hj] at hBound
      have hLower : (j : ℝ) - (k : ℝ) / 2 ≤ binaryPrefix j u := by linarith only [hu, hSplit, hBound]
      linarith only [mul_le_mul_of_nonneg_left hLower hθ]
    · rw [Set.indicator_of_notMem (show u ∉ {x : ℝ | (k : ℝ) / 2 < binaryPrefix k x} from hu)]
      positivity
  calc
    _ ≤ shiftMean (2^j) (fun u => Real.exp (-θ * ((j : ℝ) - (k : ℝ) / 2)) *
          Real.exp (θ * binaryPrefix j u)) t := by
      exact div_le_div_of_nonneg_right (sum_le_sum (fun a _ => hPoint _)) (by positivity)
    _ = Real.exp (-θ * ((j : ℝ) - (k : ℝ) / 2)) *
        shiftMean (2^j) (fun u => Real.exp (θ * binaryPrefix j u)) t := by
      rw [shiftMean, shiftMean, ← mul_sum, mul_div_assoc]
    _ ≤ Real.exp (-θ * ((j : ℝ) - (k : ℝ) / 2)) * Real.exp ((j : ℝ) * (θ^2 / 2)) :=
      mul_le_mul_of_nonneg_left (shiftMean_exp_binaryPrefix_le j θ t) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem shiftMean_double {D : ℕ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (t : ℝ) :
    shiftMean (2 * D) (fun x => f (2 * x)) t = shiftMean D f (2 * t) := by
  rw [shiftMean_half_pair]
  unfold shiftMean
  congr 1
  apply sum_congr rfl
  intro a _
  have h0 : 2 * (t + (a : ℝ) / (2 * (D : ℝ))) = 2 * t + (a : ℝ) / (D : ℝ) := by
    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  have h1 : 2 * (t + (a : ℝ) / (2 * (D : ℝ)) + 1 / 2) = 2 * t + (a : ℝ) / (D : ℝ) + 1 := by
    linarith only [h0]
  change (f _ + f _) / 2 = f _
  rw [h0, h1, hf]
  ring

theorem shiftMean_exp_frozenPrefix_le (j : ℕ) (θ t : ℝ) :
    shiftMean (2^(j+1)) (fun x => Real.exp (θ * packet j x)) t ≤
      Real.exp ((j : ℝ) * (θ^2 / 2)) := by
  let f (u : ℝ) := Real.exp (θ * binaryPrefix j u)
  have hp : Function.Periodic f 1 :=
    fun u => congrArg (fun z : ℝ => Real.exp (θ * z)) (binaryPrefix_periodic j u)
  have hEq : (fun x => Real.exp (θ * packet j x)) = fun x => f (2 * x) := by
    funext x
    simp [f, binaryPrefix]
  rw [hEq, pow_succ, mul_comm, shiftMean_double (by positivity) hp]
  exact shiftMean_exp_binaryPrefix_le j θ (2 * t)

private theorem shiftMean_continuous (D : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (shiftMean D f) := by
  unfold shiftMean
  fun_prop

private theorem shiftMean_nonneg (D : ℕ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (t : ℝ) :
    0 ≤ shiftMean D f t :=
  div_nonneg (sum_nonneg (fun _ _ => hf _)) (Nat.cast_nonneg D)

private theorem backward_sum_eq_shiftMean {D : ℕ} (hD : 0 < D) (f : ℝ → ℝ) (t : ℝ) :
    (∑ a ∈ range D, f (t - (a : ℝ) / (D : ℝ))) / (D : ℝ) =
      shiftMean D f (t - ((D : ℝ) - 1) / (D : ℝ)) := by
  unfold shiftMean
  congr 1
  rw [← sum_range_reflect (fun a : ℕ => f (t - (a : ℝ) / (D : ℝ))) D]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_range.mp ha
  have hCast : ((D - 1 - a : ℕ) : ℝ) = (D : ℝ) - 1 - (a : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hCast]
  congr 1
  rw [sub_div]
  ring

private theorem integral_mul_shiftMean {D : ℕ} (hD : 0 < D) {f W : ℝ → ℝ}
    (hf : Continuous f) (hW : Continuous W) (hfP : Function.Periodic f 1)
    (hWP : Function.Periodic W 1) :
    (∫ t in (0 : ℝ)..1, f t * shiftMean D W t) =
      ∫ t in (0 : ℝ)..1, shiftMean D f (t - ((D : ℝ) - 1) / (D : ℝ)) * W t := by
  let a₁ (a : ℕ) (t : ℝ) := f t * W (t + (a : ℝ) / (D : ℝ))
  let a₂ (a : ℕ) (t : ℝ) := f (t - (a : ℝ) / (D : ℝ)) * W t
  have hc₁ (a : ℕ) : Continuous (a₁ a) := by unfold a₁; fun_prop
  have hc₂ (a : ℕ) : Continuous (a₂ a) := by unfold a₂; fun_prop
  have hPair (a : ℕ) : (∫ t in (0 : ℝ)..1, a₁ a t) = ∫ t in (0 : ℝ)..1, a₂ a t := by
    let c := (a : ℝ) / (D : ℝ)
    have hp : Function.Periodic (a₂ a) 1 := by
      intro x
      change f (x + 1 - c) * W (x + 1) = f (x - c) * W x
      rw [show x + 1 - c = x - c + 1 by ring, hfP, hWP]
    have hEq : a₁ a = fun t => a₂ a (t + c) := by
      funext t
      change f t * W (t + c) = f (t + c - c) * W (t + c)
      rw [add_sub_cancel_right]
    rw [hEq, intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1 : ℝ) c] using hp.intervalIntegral_add_eq c 0
  calc
    _ = (∑ a ∈ range D, ∫ t in (0 : ℝ)..1, a₁ a t) / (D : ℝ) := by
      rw [← intervalIntegral.integral_finsetSum (fun a _ => (hc₁ a).intervalIntegrable ..),
        ← intervalIntegral.integral_div]
      congr 1
      funext t
      rw [shiftMean, ← mul_div_assoc, mul_sum]
    _ = (∑ a ∈ range D, ∫ t in (0 : ℝ)..1, a₂ a t) / (D : ℝ) := by
      rw [show (∑ a ∈ range D, ∫ t in (0 : ℝ)..1, a₁ a t) =
        ∑ a ∈ range D, ∫ t in (0 : ℝ)..1, a₂ a t from sum_congr rfl (fun a _ => hPair a)]
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum (fun a _ => (hc₂ a).intervalIntegrable ..),
        ← intervalIntegral.integral_div]
      congr 1
      funext t
      rw [← backward_sum_eq_shiftMean hD f, div_mul_eq_mul_div, sum_mul]

/-- The step on the frozen variable is 1/2^(j+1). In the doubled phase
the step is 1/2^j. -/
theorem integral_shiftMean_on_frozenHalf_le {D : Set ℝ} (hD : MeasurableSet D)
    (hDomain : D ⊆ Set.Icc 0 1) {k j : ℕ} (hj : j ≤ k)
    (hHalf : ∀ t ∈ D, (k : ℝ) / 2 < packet k t)
    {θ : ℝ} (hθ : 0 ≤ θ) {W : ℝ → ℝ} (hW : Continuous W)
    (hWP : Function.Periodic W 1) (hW₀ : ∀ t, 0 ≤ W t) :
    (∫ t in D, shiftMean (2^(j+1)) W t) ≤
      Real.exp ((j : ℝ) * (θ^2 / 2) - θ * ((j : ℝ) - (k : ℝ) / 2)) *
        ∫ t in (0 : ℝ)..1, W t := by
  let M : ℕ := 2^(j+1)
  let v (t : ℝ) := Real.exp (θ * packet j t)
  let c := Real.exp (-θ * ((j : ℝ) - (k : ℝ) / 2))
  let A := shiftMean M W
  have hM : 0 < M := by unfold M; positivity
  have hA : Continuous A := shiftMean_continuous M hW
  have hv : Continuous v := by unfold v packet; fun_prop
  have hvP : Function.Periodic v 1 := by
    intro t
    dsimp only [v]
    rw [show packet j (t + 1) = packet j t by
      simpa only [Int.cast_one] using packet_add_int j t 1]
  have hz : ∀ t, 0 ≤ c * (v t * A t) := fun t =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (shiftMean_nonneg M hW₀ t))
  have hcvA : Continuous (fun t => c * (v t * A t)) := continuous_const.mul (hv.mul hA)
  have hOn (t : ℝ) (ht : t ∈ D) : A t ≤ c * (v t * A t) := by
    have hSplit := packet_prefix_tail j (k-j) t
    rw [Nat.add_sub_of_le hj] at hSplit
    have hUpper := packet_le_length (k-j) ((2 : ℝ)^j * t)
    rw [Nat.cast_sub hj] at hUpper
    have hLower : (j : ℝ) - (k : ℝ) / 2 ≤ packet j t := by
      linarith only [hHalf t ht, hSplit, hUpper]
    have hExp : 1 ≤ c * v t := by
      dsimp only [c, v]
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left hLower hθ])
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hExp (shiftMean_nonneg M hW₀ t)
  calc
    _ ≤ ∫ t in D, c * (v t * A t) :=
      setIntegral_mono_on (hA.continuousOn.integrableOn_Icc.mono_set hDomain)
        (hcvA.continuousOn.integrableOn_Icc.mono_set hDomain) hD hOn
    _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, c * (v t * A t) :=
      setIntegral_mono_set hcvA.continuousOn.integrableOn_Icc (Filter.Eventually.of_forall hz)
        (Filter.Eventually.of_forall (fun _ ht => hDomain ht))
    _ = c * ∫ t in (0 : ℝ)..1, v t * A t := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_const_mul]
    _ = c * ∫ t in (0 : ℝ)..1, shiftMean M v (t - ((M : ℝ) - 1) / (M : ℝ)) * W t := by
      rw [integral_mul_shiftMean hM hv hW hvP hWP]
    _ ≤ c * ∫ t in (0 : ℝ)..1, Real.exp ((j : ℝ) * (θ ^ 2 / 2)) * W t := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply intervalIntegral.integral_mono_on zero_le_one
        (((shiftMean_continuous M hv).comp (continuous_id.sub continuous_const)).mul hW |>.intervalIntegrable ..)
        ((continuous_const.mul hW).intervalIntegrable ..)
      intro t _
      exact mul_le_mul_of_nonneg_right (shiftMean_exp_frozenPrefix_le j θ _) (hW₀ t)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring

def frozenPrimeSupport (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun p => p.Prime ∧ n < p ^ 3)

noncomputable def frozenPrimeSpectrum (n : ℕ) (t : ℝ) : ℂ :=
  residualPolynomial (frozenPrimeSupport n) (fun p => (Real.log (p : ℝ) : ℂ)) t

theorem frozenPrimeSpectrum_eq_frozen (n : ℕ) (t : ℝ) :
    frozenPrimeSpectrum n t = residualPolynomial (range (n + 1))
      (fun p =>
        let w : ℝ := if p.Prime then Real.log p else 0
        ((w - if p^3 ≤ n then w else 0 : ℝ) : ℂ)) t := by
  unfold frozenPrimeSpectrum frozenPrimeSupport
  rw [residualPolynomial_eq_sum, residualPolynomial_eq_sum, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> by_cases hpn : p ^ 3 ≤ n <;> simp [hp, hpn, not_lt.mpr]

private theorem frozenPrimeSpectrum_continuous (n : ℕ) :
    Continuous (frozenPrimeSpectrum n) := by
  change Continuous (fun t => frozenPrimeSpectrum n t)
  simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
  fun_prop

private theorem frozenPrimeSpectrum_periodic (n : ℕ) :
    Function.Periodic (frozenPrimeSpectrum n) 1 := by
  intro t
  simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
  apply sum_congr rfl
  intro p _
  congr 1
  have hP : (((2 * Real.pi * ((p : ℝ) * (t + 1)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((p : ℝ) * t) : ℝ) : ℂ) * Complex.I) +
        (p : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hP, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

noncomputable def frozenPrimeTrace (n j : ℕ) (t : ℝ) : ℝ :=
  shiftMean (2^(j+1)) (fun x => ‖frozenPrimeSpectrum n x‖ ^ 2) t

theorem integral_frozenPrimeSpectralEnergy_le (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
      (n : ℝ) * (1 + Real.log (n : ℝ))^2 := by
  simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum, finite_polynomial_parseval]
  have hCard : (frozenPrimeSupport n).card ≤ n := by
    have hSub : frozenPrimeSupport n ⊆ Icc 1 n := by
      intro p hp
      obtain ⟨hpn, hPr, _⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨hPr.one_lt.le, by have := mem_range.mp hpn; omega⟩
    exact (card_le_card hSub).trans_eq (by simp [Nat.card_Icc] : (Icc 1 n).card = n)
  calc
    _ ≤ ∑ p ∈ frozenPrimeSupport n, (1 + Real.log (n : ℝ))^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpn, hPr, _⟩ := mem_filter.mp hp
      have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hPr.pos
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      have hpLn : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hp0 (by exact_mod_cast (show p ≤ n by have := mem_range.mp hpn; omega))
      rw [Complex.norm_real, Real.norm_of_nonneg hlogp]
      exact pow_le_pow_left₀ hlogp (by linarith only [hpLn]) 2
    _ = ((frozenPrimeSupport n).card : ℝ) * (1 + Real.log (n : ℝ))^2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (sq_nonneg _)

/-- An unconditional bound for the same-residue component of the frozen
prime spectrum on an arbitrary measurable subset of its half-height packet. -/
theorem integral_frozenPrimeTrace_frozenHalf_le {D : Set ℝ} (hD : MeasurableSet D)
    (hDomain : D ⊆ Set.Icc 0 1) (n : ℕ) {k j : ℕ} (hj : j ≤ k)
    (hHalf : ∀ t ∈ D, (k : ℝ) / 2 < packet k t) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫ t in D, frozenPrimeTrace n j t) ≤
      Real.exp ((j : ℝ) * (θ^2 / 2) - θ * ((j : ℝ) - (k : ℝ) / 2)) *
        ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) := by
  have hPeriod : Function.Periodic (fun t => ‖frozenPrimeSpectrum n t‖^2) 1 :=
    fun t => congrArg (fun z : ℂ => ‖z‖^2) (frozenPrimeSpectrum_periodic n t)
  refine (integral_shiftMean_on_frozenHalf_le hD hDomain hj hHalf hθ
    ((frozenPrimeSpectrum_continuous n).norm.pow 2) hPeriod (fun _ => sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (integral_frozenPrimeSpectralEnergy_le n) (Real.exp_pos _).le

theorem shiftMean_cos_mode {D : ℕ} (hD : 0 < D) (h : ℕ) (t : ℝ) :
    shiftMean D (fun x => Real.cos (2 * Real.pi * ((h : ℝ) * x))) t =
      if D ∣ h then Real.cos (2 * Real.pi * ((h : ℝ) * t)) else 0 := by
  have hComplex := average_shift_polynomial ({h} : Finset ℕ) (fun _ => (1 : ℂ)) hD t
  by_cases hh : D ∣ h
  · have hFilter : ({h} : Finset ℕ).filter (fun k => D ∣ k) = {h} := by simp [hh]
    rw [hFilter] at hComplex
    simp only [residualPolynomial_eq_sum, sum_singleton, one_mul] at hComplex
    have hReal := congrArg Complex.re hComplex
    simpa only [Complex.div_natCast_re, Complex.re_sum, Complex.exp_ofReal_mul_I_re,
      shiftMean, ite_eq_left hh] using hReal
  · have hFilter : ({h} : Finset ℕ).filter (fun k => D ∣ k) = ∅ := by simp [hh]
    rw [hFilter] at hComplex
    simp only [residualPolynomial_eq_sum, sum_singleton, one_mul, sum_empty] at hComplex
    have hReal := congrArg Complex.re hComplex
    simpa only [Complex.div_natCast_re, Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re,
      shiftMean, ite_eq_right hh] using hReal

private theorem shiftMean_finset_sum {ι : Type*} (D : ℕ) (S : Finset ι)
    (f : ι → ℝ → ℝ) (t : ℝ) :
    shiftMean D (fun x => ∑ p ∈ S, f p x) t = ∑ p ∈ S, shiftMean D (f p) t := by
  simp only [shiftMean, ← sum_div]
  rw [sum_comm]

private theorem shiftMean_const_mul (D : ℕ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftMean D (fun x => c * f x) t = c * shiftMean D f t := by
  simp only [shiftMean, ← mul_sum, mul_div_assoc]

private theorem cos_realDifference_eq_cos_abs (p q : ℕ) (t : ℝ) :
    Real.cos (2 * Real.pi * (((p : ℝ) - (q : ℝ)) * t)) =
      Real.cos (2 * Real.pi * ((((p : ℤ) - (q : ℤ)).natAbs : ℝ) * t)) := by
  let h := (p : ℤ) - (q : ℤ)
  have hR : (h : ℝ) = (p : ℝ) - (q : ℝ) := by simp [h]
  have habs : (h.natAbs : ℝ) = |(h : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs h)
  change Real.cos (2 * Real.pi * (((p : ℝ) - (q : ℝ)) * t)) =
    Real.cos (2 * Real.pi * ((h.natAbs : ℝ) * t))
  rw [← hR, habs]
  by_cases hs : (0 : ℝ) ≤ h
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos (le_of_not_ge hs)]
    rw [show 2 * Real.pi * (-(h : ℝ) * t) = -(2 * Real.pi * ((h : ℝ) * t)) by ring, Real.cos_neg]

private theorem real_polynomial_energy_eq_pair (S : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) :
    ‖residualPolynomial S (fun p => (c p : ℂ)) t‖^2 =
      ∑ p ∈ S, ∑ q ∈ S, c p * c q *
        Real.cos (2 * Real.pi * ((((p : ℤ) - (q : ℤ)).natAbs : ℝ) * t)) := by
  let a (p : ℕ) := (((2 * Real.pi * ((p : ℝ) * t) : ℝ) : ℂ) * Complex.I)
  let e (p : ℕ) := (c p : ℂ) * Complex.exp (a p)
  let b (p q : ℕ) := (((2 * Real.pi * (((p : ℝ) - (q : ℝ)) * t) : ℝ) : ℂ) * Complex.I)
  have hPair (p q : ℕ) : e p * conj (e q) = ((c p * c q : ℝ) : ℂ) * Complex.exp (b p q) := by
    have hConj : conj (a q) = -(a q) := by
      unfold a
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hArg : a p + -(a q) = b p q := by
      unfold a b
      push_cast
      ring
    unfold e
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hConj, Complex.ofReal_mul,
      mul_mul_mul_comm, ← Complex.exp_add, hArg]
  have hComp : ((‖residualPolynomial S (fun p => (c p : ℂ)) t‖^2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, ((c p * c q : ℝ) : ℂ) * Complex.exp (b p q) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', residualPolynomial_eq_sum]
    change (∑ p ∈ S, e p) * conj (∑ p ∈ S, e p) = _
    rw [map_sum, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    exact sum_congr rfl (fun q _ => hPair p q)
  have h := congrArg Complex.re hComp
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul,
    b, Complex.exp_ofReal_mul_I_re, cos_realDifference_eq_cos_abs] at h
  exact h

/-- The projection retains exactly the true prime pairs whose difference
is a multiple of the dyadic modulus in the original phase. -/
theorem frozenPrimeTrace_eq_divisible_prime_pairs (n j : ℕ) (t : ℝ) :
    frozenPrimeTrace n j t =
      ∑ p ∈ frozenPrimeSupport n, ∑ q ∈ frozenPrimeSupport n,
        if 2^(j+1) ∣ ((p : ℤ) - (q : ℤ)).natAbs then
          Real.log (p : ℝ) * Real.log (q : ℝ) *
            Real.cos (2 * Real.pi * ((((p : ℤ) - (q : ℤ)).natAbs : ℝ) * t))
        else 0 := by
  have hD : 0 < (2 : ℕ)^(j+1) := by positivity
  simp_rw [frozenPrimeTrace, frozenPrimeSpectrum, real_polynomial_energy_eq_pair,
    shiftMean_finset_sum, shiftMean_const_mul, shiftMean_cos_mode hD]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  split <;> simp_all

/-- A layer of the true frozen prime spectrum can be paid whenever its
pointwise square is at most a fixed multiple of its projected row energy. -/
theorem frozenPrimeTrace_peak_mass_le {D : Set ℝ} (hD : MeasurableSet D)
    (hDomain : D ⊆ Set.Icc 0 1) (n : ℕ) {k j : ℕ} (hj : j ≤ k)
    (hHalf : ∀ t ∈ D, (k : ℝ) / 2 < packet k t) {θ : ℝ} (hθ : 0 ≤ θ)
    {y B : ℝ} (hB : 0 ≤ B)
    (hPeak : ∀ t ∈ D, y ≤ ‖frozenPrimeSpectrum n t‖^2)
    (hRatio : ∀ t ∈ D, ‖frozenPrimeSpectrum n t‖^2 ≤ B * frozenPrimeTrace n j t) :
    y * volume.real D ≤
      B * Real.exp ((j : ℝ) * (θ^2 / 2) - θ * ((j : ℝ) - (k : ℝ) / 2)) *
        ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) := by
  have hFinite : volume D ≠ ⊤ := ((measure_mono hDomain).trans_lt measure_Icc_lt_top).ne
  have hCont : Continuous (fun t => B * frozenPrimeTrace n j t) :=
    continuous_const.mul (shiftMean_continuous _ ((frozenPrimeSpectrum_continuous n).norm.pow 2))
  have hLocal := setIntegral_ge_of_const_le_real hD hFinite (fun t ht => (hPeak t ht).trans (hRatio t ht))
    (hCont.continuousOn.integrableOn_Icc.mono_set hDomain)
  rw [integral_const_mul] at hLocal
  rw [mul_assoc]
  exact hLocal.trans (mul_le_mul_of_nonneg_left
    (integral_frozenPrimeTrace_frozenHalf_le hD hDomain n hj hHalf hθ) hB)

private theorem dyadicTrace_chernoff_log {n k j : ℕ} (hj0 : 0 < j)
    (hScale : (14 : ℝ) * j * Real.log (1 + Real.log (n : ℝ)) ≤
      ((j : ℝ) - (k : ℝ) / 2)^2) :
    let θ := ((j : ℝ) - (k : ℝ) / 2) / (j : ℝ)
    Real.exp ((j : ℝ) * (θ^2 / 2) - θ * ((j : ℝ) - (k : ℝ) / 2)) ≤
      1 / (1 + Real.log (n : ℝ))^7 := by
  intro θ
  let L := 1 + Real.log (n : ℝ)
  let d := (j : ℝ) - (k : ℝ) / 2
  have hJ : 0 < (j : ℝ) := Nat.cast_pos.mpr hj0
  have hL : 0 < L := by dsimp only [L]; linarith [Real.log_natCast_nonneg n]
  have hExp : (j : ℝ) * (θ^2 / 2) - θ * d = -(d^2 / (2 * (j : ℝ))) := by
    change (j : ℝ) * ((d / (j : ℝ))^2 / 2) - (d / (j : ℝ)) * d = _
    field_simp
    ring
  have hNeg : -(d^2 / (2 * (j : ℝ))) ≤ -(7 * Real.log L) := by
    apply neg_le_neg
    apply (le_div_iff₀ (by positivity : 0 < 2 * (j : ℝ))).mpr
    calc
      _ = 14 * (j : ℝ) * Real.log L := by ring
      _ ≤ _ := hScale
  change Real.exp ((j : ℝ) * (θ^2 / 2) - θ * d) ≤ 1 / L^7
  rw [hExp]
  calc
    _ ≤ Real.exp (-(7 * Real.log L)) := Real.exp_le_exp.mpr hNeg
    _ = _ := by
      rw [Real.exp_neg, show (7 : ℝ) = ((7 : ℕ) : ℝ) from rfl, Real.exp_nat_mul, Real.exp_log hL,
        one_div]

/-- Taking seven powers of logarithmic savings in the conditional row
bound pays the full projected prime spectrum even when every coefficient
has the pointwise upper bound log n. -/
theorem integral_frozenPrimeTrace_log_le {D : Set ℝ} (hD : MeasurableSet D)
    (hDomain : D ⊆ Set.Icc 0 1) (n : ℕ) {k j : ℕ} (hj : j ≤ k) (hj0 : 0 < j)
    (hHalf : ∀ t ∈ D, (k : ℝ) / 2 < packet k t)
    (hDepth : (k : ℝ) / 2 ≤ (j : ℝ))
    (hScale : (14 : ℝ) * j * Real.log (1 + Real.log (n : ℝ)) ≤
      ((j : ℝ) - (k : ℝ) / 2)^2) :
    (∫ t in D, frozenPrimeTrace n j t) ≤
      (n : ℝ) / (1 + Real.log (n : ℝ))^5 := by
  let θ := ((j : ℝ) - (k : ℝ) / 2) / (j : ℝ)
  let L := 1 + Real.log (n : ℝ)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hDepth) (Nat.cast_nonneg j)
  have hL : 0 < L := by dsimp only [L]; linarith [Real.log_natCast_nonneg n]
  calc
    _ ≤ Real.exp ((j : ℝ) * (θ^2 / 2) - θ * ((j : ℝ) - (k : ℝ) / 2)) * (n * L^2) :=
      integral_frozenPrimeTrace_frozenHalf_le hD hDomain n hj hHalf hθ
    _ ≤ (1 / L^7) * (n * L^2) :=
      mul_le_mul_of_nonneg_right (dyadicTrace_chernoff_log hj0 hScale) (by positivity)
    _ = _ := by change (1 / L^7) * (n * L^2) = (n : ℝ) / L^5; field_simp

theorem integral_frozenPrime_weakRow_le {D : Set ℝ} (hD : MeasurableSet D)
    (hDomain : D ⊆ Set.Icc 0 1) (n : ℕ) {k j : ℕ} (hj : j ≤ k) (hj0 : 0 < j)
    (hHalf : ∀ t ∈ D, (k : ℝ) / 2 < packet k t)
    (hDepth : (k : ℝ) / 2 ≤ (j : ℝ))
    (hScale : (14 : ℝ) * j * Real.log (1 + Real.log (n : ℝ)) ≤
      ((j : ℝ) - (k : ℝ) / 2)^2)
    (hRatio : ∀ t ∈ D, ‖frozenPrimeSpectrum n t‖^2 ≤
      (1 + Real.log (n : ℝ))^2 * frozenPrimeTrace n j t) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
      (n : ℝ) / (1 + Real.log (n : ℝ))^3 := by
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 < L := by dsimp only [L]; linarith [Real.log_natCast_nonneg n]
  have hCont : Continuous (fun t => L^2 * frozenPrimeTrace n j t) :=
    continuous_const.mul (shiftMean_continuous _ ((frozenPrimeSpectrum_continuous n).norm.pow 2))
  calc
    _ ≤ ∫ t in D, L^2 * frozenPrimeTrace n j t :=
      setIntegral_mono_on (((frozenPrimeSpectrum_continuous n).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hDomain)
        (hCont.continuousOn.integrableOn_Icc.mono_set hDomain) hD hRatio
    _ = L^2 * ∫ t in D, frozenPrimeTrace n j t := integral_const_mul _ _
    _ ≤ L^2 * (n / L^5) := mul_le_mul_of_nonneg_left
      (integral_frozenPrimeTrace_log_le hD hDomain n hj hj0 hHalf hDepth hScale) (by positivity)
    _ = _ := by change L^2 * ((n : ℝ) / L^5) = (n : ℝ) / L^3; field_simp

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shiftMean_binaryHalfMask_le
#print axioms Goldbach.PrivateResearch.integral_shiftMean_on_frozenHalf_le
#print axioms Goldbach.PrivateResearch.integral_frozenPrimeTrace_frozenHalf_le
#print axioms Goldbach.PrivateResearch.shiftMean_cos_mode
#print axioms Goldbach.PrivateResearch.frozenPrimeTrace_eq_divisible_prime_pairs
#print axioms Goldbach.PrivateResearch.frozenPrimeTrace_peak_mass_le
#print axioms Goldbach.PrivateResearch.integral_frozenPrimeTrace_log_le
#print axioms Goldbach.PrivateResearch.integral_frozenPrime_weakRow_le
