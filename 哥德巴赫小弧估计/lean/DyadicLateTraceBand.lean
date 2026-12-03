import DyadicPrefixTailSplit
import DyadicOrbitIntegral

open Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

private theorem shiftMean_doubled {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (t : ℝ) :
    shiftMean (m + m) (fun x => f (2 * x)) t = shiftMean m f (2 * t) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hFirst (a : ℕ) : 2 * (t + (a : ℝ) / ((m + m : ℕ) : ℝ)) =
      2 * t + (a : ℝ) / (m : ℝ) := by
    push_cast
    field_simp
    ring
  have hSecond (a : ℕ) : 2 * (t + ((m + a : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)) =
      (2 * t + (a : ℝ) / (m : ℝ)) + 1 := by
    push_cast
    field_simp
    ring
  have hSum : (∑ a ∈ range (m + m), f (2 * (t + (a : ℝ) / ((m + m : ℕ) : ℝ)))) =
      2 * ∑ a ∈ range m, f (2 * t + (a : ℝ) / (m : ℝ)) := by
    rw [sum_range_add]
    have hL : (∑ a ∈ range m, f (2 * (t + (a : ℝ) / ((m + m : ℕ) : ℝ)))) =
        ∑ a ∈ range m, f (2 * t + (a : ℝ) / (m : ℝ)) :=
      sum_congr rfl (fun a _ => congrArg f (hFirst a))
    have hR : (∑ a ∈ range m, f (2 * (t + ((m + a : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)))) =
        ∑ a ∈ range m, f (2 * t + (a : ℝ) / (m : ℝ)) :=
      sum_congr rfl (fun a _ => (congrArg f (hSecond a)).trans (hf _))
    rw [hL, hR]
    ring
  unfold shiftMean
  rw [hSum, Nat.cast_add, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem shiftMean_scaled_pow (s m : ℕ) {f : ℝ → ℝ} (hf : Function.Periodic f 1) (t : ℝ) :
    shiftMean (2^(m+s)) (fun x => f ((2 : ℝ)^s * x)) t =
      shiftMean (2^m) f ((2 : ℝ)^s * t) := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
      have hg : Function.Periodic (fun x => f ((2 : ℝ)^s * x)) 1 := by
        intro x
        have h := (hf.nat_mul (2^s)) ((2 : ℝ)^s * x)
        simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, mul_add] using h
      rw [show m + (s + 1) = m + s + 1 by omega, pow_succ, mul_two]
      have hScale : (fun x : ℝ => f ((2 : ℝ)^(s+1) * x)) = (fun x => f ((2 : ℝ)^s * (2*x))) := by
        funext x
        rw [pow_succ, mul_assoc]
      rw [hScale]
      rw [shiftMean_doubled (m := 2^(m+s)) (by positivity) hg, ih, pow_succ, mul_assoc]

private theorem packet_exp_unit_periodic (r : ℕ) (θ : ℝ) :
    Function.Periodic (fun x => Real.exp (θ * packet r x)) 1 := by
  intro x
  simpa only [Int.cast_one] using congrArg (fun u : ℝ => Real.exp (θ * u)) (packet_add_int r x 1)

/-- The late packet on any fine row has the exponential moment of a packet
of length `k-j`, with the row projected to a uniformly repeated shorter row. -/
theorem shiftMean_exp_latePacket_le {j k : ℕ} (hjk : j ≤ k) (θ t : ℝ) :
    shiftMean (2^(k+1)) (fun x => Real.exp (θ * packet (k-j) ((2 : ℝ)^j * x))) t ≤
      Real.exp (((k-j : ℕ) : ℝ) * (θ^2 / 2)) := by
  let f (x : ℝ) := Real.exp (θ * packet (k-j) x)
  have hf : Function.Periodic f 1 := packet_exp_unit_periodic (k-j) θ
  change shiftMean (2^(k+1)) (fun x => f ((2 : ℝ)^j * x)) t ≤ _
  rw [show k+1 = (k-j+1)+j by omega, shiftMean_scaled_pow j (k-j+1) hf]
  exact shiftMean_exp_frozenPrefix_le (k-j) θ ((2 : ℝ)^j * t)

private theorem shiftMean_step_periodic {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) : Function.Periodic (shiftMean m f) (1 / (m : ℝ)) := by
  intro t
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hmR : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold shiftMean
  have hShift (a : ℕ) : t + 1 / ((d + 1 : ℕ) : ℝ) + (a : ℝ) / ((d + 1 : ℕ) : ℝ) =
      t + ((a + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one, add_div]
    ring
  simp_rw [hShift]
  congr 1
  rw [sum_range_succ, sum_range_succ']
  simp only [Nat.cast_zero, zero_div, add_zero, div_self hmR]
  rw [hf t]

private theorem unitIntegral_eq_shiftMean {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ}
    (hf : Continuous f) (hfp : Function.Periodic f 1) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, shiftMean m f t := by
  simpa only [Set.indicator_univ] using integral_indicator_shiftMean (E := Set.univ) hm
    MeasurableSet.univ (fun _ => rfl) hf hfp

private theorem shiftMean_mul_of_step {m : ℕ} {v A : ℝ → ℝ}
    (hA : Function.Periodic A (1 / (m : ℝ))) (t : ℝ) :
    shiftMean m (fun x => v x * A x) t = shiftMean m v t * A t := by
  unfold shiftMean
  simp_rw [show ∀ a : ℕ, A (t + (a : ℝ) / (m : ℝ)) = A t from fun a => by
    simpa only [nsmul_eq_mul, mul_one_div] using (hA.nat_mul a) t, ← sum_mul]
  ring

private theorem continuous_shiftMean_local (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (shiftMean m f) := by
  unfold shiftMean
  fun_prop

private theorem continuous_frozenEnergy_local (n : ℕ) :
    Continuous (fun t => ‖frozenPrimeSpectrum n t‖^2) := by
  simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
  fun_prop

/-- The depth `k` trace contributes an exponentially small integral on any
measurable part of the late half-height packet. -/
theorem integral_frozenPrimeTrace_latePacket_le {D : Set ℝ} (hD : MeasurableSet D)
    (hI : D ⊆ Set.Icc (0 : ℝ) 1) (n : ℕ) {j k : ℕ} (hjk : j ≤ k)
    (hLate : D ⊆ latePacketSet k j) :
    (∫ t in D, frozenPrimeTrace n k t) ≤
      Real.exp (-((k-j : ℕ) : ℝ) / 8) * (((n : ℝ) + 1) * (1 + Real.log (n : ℝ))^2) := by
  let m : ℕ := 2^(k+1)
  let A := frozenPrimeTrace n k
  let U (x : ℝ) := ‖frozenPrimeSpectrum n x‖^2
  let v (x : ℝ) := Real.exp ((1/2 : ℝ) * packet (k-j) ((2 : ℝ)^j * x))
  let c : ℝ := Real.exp (-((k-j : ℕ) : ℝ) / 4)
  have hm : 0 < m := by dsimp [m]; positivity
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hU : Continuous U := continuous_frozenEnergy_local n
  have hUp : Function.Periodic U 1 := by
    intro t
    apply congrArg (fun z : ℂ => ‖z‖^2)
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    apply sum_congr rfl
    intro p _
    congr 1
    have hPhase : (((2 * Real.pi * ((p : ℝ) * (t + 1)) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((p : ℝ) * t) : ℝ) : ℂ) * Complex.I) +
        (p : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hPhase, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hA : Continuous A := continuous_shiftMean_local m hU
  have hA₀ (x : ℝ) : 0 ≤ A x := by
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg m)
  have hStep : Function.Periodic A (1 / (m : ℝ)) := shiftMean_step_periodic hm hUp
  have hAp : Function.Periodic A 1 := by
    simpa only [nsmul_eq_mul, mul_one_div, div_self hmR] using hStep.nat_mul m
  have hAint : (∫ t in (0 : ℝ)..1, A t) = ∫ t in (0 : ℝ)..1, U t :=
    (unitIntegral_eq_shiftMean hm hU hUp).symm
  have hv : Continuous v := by dsimp only [v, packet]; fun_prop
  have hvp : Function.Periodic v 1 := by
    intro x
    have h := ((packet_exp_unit_periodic (k-j) (1/2 : ℝ)).nat_mul (2^j)) ((2 : ℝ)^j * x)
    simpa only [v, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, mul_add] using h
  have hcvA : Continuous (fun x => c * (v x * A x)) := continuous_const.mul (hv.mul hA)
  have hPoint (x : ℝ) (hx : x ∈ D) : A x ≤ c * (v x * A x) := by
    have hLate' : ((k-j : ℕ) : ℝ)/2 < packet (k-j) ((2 : ℝ)^j*x) := hLate hx
    have hExp : 1 ≤ c * v x := by
      dsimp only [c, v]
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith only [hLate'])
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hExp (hA₀ x)
  have hUpper (x : ℝ) : shiftMean m v x ≤ Real.exp (((k-j : ℕ) : ℝ) / 8) := by
    simpa only [m, v, show (1/2 : ℝ)^2/2 = 1/8 by norm_num, ← div_eq_mul_inv, mul_one_div]
      using shiftMean_exp_latePacket_le hjk (1/2 : ℝ) x
  have hTrace : (∫ t in (0 : ℝ)..1, A t) ≤ ((n : ℝ) + 1) * (1 + Real.log (n : ℝ))^2 := by
    rw [hAint]
    exact (integral_frozenPrimeSpectralEnergy_le n).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  calc
    _ ≤ ∫ t in D, c * (v t * A t) :=
      setIntegral_mono_on (hA.continuousOn.integrableOn_Icc.mono_set hI)
        (hcvA.continuousOn.integrableOn_Icc.mono_set hI) hD hPoint
    _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, c * (v t * A t) :=
      setIntegral_mono_set hcvA.continuousOn.integrableOn_Icc
        (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le (hA₀ t))) (Filter.Eventually.of_forall fun _ ht => hI ht)
    _ = c * ∫ t in (0 : ℝ)..1, v t * A t := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_const_mul]
    _ = c * ∫ t in (0 : ℝ)..1, shiftMean m v t * A t := by
      rw [unitIntegral_eq_shiftMean (f := fun x => v x * A x) hm (hv.mul hA) (hvp.mul hAp)]
      simp_rw [shiftMean_mul_of_step hStep]
    _ ≤ c * ∫ t in (0 : ℝ)..1, Real.exp (((k-j : ℕ) : ℝ) / 8) * A t := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hMean : Continuous (shiftMean m v) := continuous_shiftMean_local m hv
      exact intervalIntegral.integral_mono_on zero_le_one ((hMean.mul hA).intervalIntegrable ..)
        ((continuous_const.mul hA).intervalIntegrable ..) (fun t _ =>
          mul_le_mul_of_nonneg_right (hUpper t) (hA₀ t))
    _ = Real.exp (-((k-j : ℕ) : ℝ) / 8) * ∫ t in (0 : ℝ)..1, A t := by
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTrace (Real.exp_pos _).le

/-- The change of trace is integrated on the original guarded late mask.
Only the nonnegative finer trace is estimated using its whole-period budget. -/
theorem guarded_lateTrace_le {G : Set ℝ} (hG : MeasurableSet G) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (∫ t in (0 : ℝ)..1, (G ∩ latePacketSet k j).indicator (frozenPrimeTrace n j) t) ≤
      (∫ t in (0 : ℝ)..1, (G ∩ latePacketSet k j).indicator
        (fun x => frozenPrimeTrace n j x - frozenPrimeTrace n k x) t) +
      Real.exp (-((k-j : ℕ) : ℝ) / 8) * (((n : ℝ) + 1) * (1 + Real.log (n : ℝ))^2) := by
  let S := G ∩ latePacketSet k j
  let D := Set.Ioc (0 : ℝ) 1 ∩ S
  have hS : MeasurableSet S := hG.inter (latePacketSet_measurable k j)
  have hD : MeasurableSet D := measurableSet_Ioc.inter hS
  have hI : D ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left.trans Set.Ioc_subset_Icc_self
  have hLate : D ⊆ latePacketSet k j := Set.inter_subset_right.trans Set.inter_subset_right
  have hBound := integral_frozenPrimeTrace_latePacket_le hD hI n hjk hLate
  have hC (a : ℕ) : Continuous (frozenPrimeTrace n a) := by
    exact continuous_shiftMean_local (2^(a+1)) (continuous_frozenEnergy_local n)
  have hJ : IntegrableOn (frozenPrimeTrace n j) D := (hC j).continuousOn.integrableOn_Icc.mono_set hI
  have hK : IntegrableOn (frozenPrimeTrace n k) D := (hC k).continuousOn.integrableOn_Icc.mono_set hI
  simp only [intervalIntegral.integral_of_le zero_le_one]
  change (∫ t in Set.Ioc (0 : ℝ) 1, S.indicator (frozenPrimeTrace n j) t) ≤
    (∫ t in Set.Ioc (0 : ℝ) 1, S.indicator (fun x => frozenPrimeTrace n j x - frozenPrimeTrace n k x) t) + _
  rw [setIntegral_indicator hS, setIntegral_indicator hS]
  change (∫ t in D, frozenPrimeTrace n j t) ≤
    (∫ t in D, frozenPrimeTrace n j t - frozenPrimeTrace n k t) + _
  rw [integral_sub hJ hK]
  linarith only [hBound]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shiftMean_exp_latePacket_le
#print axioms Goldbach.PrivateResearch.integral_frozenPrimeTrace_latePacket_le
#print axioms Goldbach.PrivateResearch.guarded_lateTrace_le
