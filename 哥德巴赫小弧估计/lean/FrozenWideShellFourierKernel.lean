import FrozenWideShellFourier
import Mathlib.Analysis.Fourier.AddCircle

open Filter Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)
open UnconditionalSmallDenominatorTail (frozenWideShell measurable_frozenWideShell)

/-- Bessel's inequality for the real Fourier coefficients of the indicator of a mask. -/
theorem sum_sq_re_maskFourierCoeff_le_volume {H : Set ℝ} (hH : MeasurableSet H)
    (hSub : H ⊆ Set.Ioc (0 : ℝ) 1) (S : Finset ℤ) :
    (∑ h ∈ S, (maskFourierCoeff H h).re ^ 2) ≤ volume.real H := by
  let f : ℝ → ℂ := H.indicator (fun _ => 1)
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hLp : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (memLp_const (1 : ℂ)).indicator hH.nullMeasurableSet
  have hPhase (h : ℤ) (x : ℝ) :
      fourier h (x : AddCircle (1 : ℝ)) = integerFourierPhase h x := by
    rw [fourier_coe_apply, integerFourierPhase]
    congr 1
    push_cast
    ring
  have hCoeff (h : ℤ) : fourierCoeffOn zero_lt_one f h = maskFourierCoeff H h := by
    calc
      _ = ∫ x in (0 : ℝ)..1, H.indicator (integerFourierPhase (-h)) x := by
        rw [fourierCoeffOn_eq_integral]
        simp only [sub_zero, div_one, one_smul]
        apply intervalIntegral.integral_congr
        intro x _
        change fourier (-h) (x : AddCircle (1 : ℝ)) • f x = _
        rw [hPhase]
        by_cases hx : x ∈ H <;> simp [f, hx, smul_eq_mul]
      _ = _ := by
        rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hH,
          Set.inter_eq_right.mpr hSub]
        rfl
  have hSq : (fun x => ‖f x‖ ^ 2) = H.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ H <;> simp [f, hx]
  have h := hasSum_sq_fourierCoeffOn zero_lt_one hLp
  rw [hSq, intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hH,
    Set.inter_eq_right.mpr hSub, setIntegral_const] at h
  simp only [sub_zero, inv_one, one_smul, smul_eq_mul, mul_one] at h
  simp_rw [hCoeff] at h
  refine (sum_le_sum fun i _ => ?_).trans (sum_le_hasSum S (fun _ _ => sq_nonneg _) h)
  simpa only [sq_abs] using
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (maskFourierCoeff H i)) 2)

/-- Real signed lag weights from the two disjoint projection bands. -/
noncomputable def twoBandSignedKernel (n j k : ℕ) (E T : Set ℝ) (h : ℤ) : ℝ :=
  (if h ∈ frozenPrimeCrossFrequencies n j then 2 * (maskFourierCoeff E h).re else 0) +
  (if h ∈ intermediatePrimeDifferences n j k then 2 * (maskFourierCoeff T h).re else 0)

private theorem crossFrequencies_subset (n j : ℕ) :
    frozenPrimeCrossFrequencies n j ⊆ Icc (1 : ℤ) (n : ℤ) :=
  filter_subset _ _

private theorem intermediateDifferences_subset (n j k : ℕ) :
    intermediatePrimeDifferences n j k ⊆ Icc (1 : ℤ) (n : ℤ) :=
  sdiff_subset.trans (crossFrequencies_subset n k)

private theorem filter_mem_eq_of_subset {S I : Finset ℤ} (hS : S ⊆ I) :
    (I.filter fun h => h ∈ S) = S := by
  ext h
  exact mem_filter.trans ⟨fun hp => hp.2, fun hp => ⟨hS hp, hp⟩⟩

theorem twoBandSignedKernel_pairing (n j k : ℕ) (E T : Set ℝ) (C : ℤ → ℝ) :
    (∑ h ∈ Icc (1 : ℤ) (n : ℤ), C h * twoBandSignedKernel n j k E T h) =
      2 * (∑ h ∈ frozenPrimeCrossFrequencies n j, C h * (maskFourierCoeff E h).re) +
      2 * (∑ h ∈ intermediatePrimeDifferences n j k, C h * (maskFourierCoeff T h).re) := by
  have hEach (S : Finset ℤ) (hS : S ⊆ Icc (1 : ℤ) (n : ℤ)) (H : Set ℝ) :
      (∑ h ∈ Icc (1 : ℤ) (n : ℤ), C h *
        (if h ∈ S then 2 * (maskFourierCoeff H h).re else 0)) =
        2 * ∑ h ∈ S, C h * (maskFourierCoeff H h).re := by
    simp only [mul_ite, mul_zero, ← sum_filter, filter_mem_eq_of_subset hS, mul_sum]
    apply sum_congr rfl
    intro h _
    ring
  simp only [twoBandSignedKernel, mul_add, sum_add_distrib]
  rw [hEach _ (crossFrequencies_subset n j), hEach _ (intermediateDifferences_subset n j k)]

/-- Bessel's inequality on the actual two disjoint frequency bands. -/
theorem twoBandSignedKernel_sum_sq_le (n j k : ℕ) {E T : Set ℝ}
    (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hEI : E ⊆ Set.Ioc (0 : ℝ) 1) (hTI : T ⊆ Set.Ioc (0 : ℝ) 1) :
    (∑ h ∈ Icc (1 : ℤ) (n : ℤ), twoBandSignedKernel n j k E T h ^ 2) ≤
      4 * (volume.real E + volume.real T) := by
  let A := frozenPrimeCrossFrequencies n j
  let B := intermediatePrimeDifferences n j k
  have hSquare (h : ℤ) : twoBandSignedKernel n j k E T h ^ 2 =
      (if h ∈ A then 4 * (maskFourierCoeff E h).re ^ 2 else 0) +
      (if h ∈ B then 4 * (maskFourierCoeff T h).re ^ 2 else 0) := by
    change ((if h ∈ A then 2 * (maskFourierCoeff E h).re else 0) +
      (if h ∈ B then 2 * (maskFourierCoeff T h).re else 0)) ^ 2 = _
    by_cases ha : h ∈ A
    · have hb : h ∉ B := fun hb => (mem_sdiff.mp hb).2 ha
      simp only [ha, hb, ite_true, ite_false, add_zero]
      ring
    · by_cases hb : h ∈ B
      · simp only [ha, hb, ite_true, ite_false, zero_add]
        ring
      · simp [ha, hb]
  simp_rw [hSquare, sum_add_distrib, ← sum_filter,
    filter_mem_eq_of_subset (show A ⊆ Icc (1 : ℤ) (n : ℤ) from crossFrequencies_subset n j),
    filter_mem_eq_of_subset (show B ⊆ Icc (1 : ℤ) (n : ℤ) from intermediateDifferences_subset n j k),
    ← mul_sum]
  linarith only [sum_sq_re_maskFourierCoeff_le_volume hE hEI A,
    sum_sq_re_maskFourierCoeff_le_volume hT hTI B]

noncomputable def frozenWideShellKernel (n : ℕ) (h : ℤ) : ℝ :=
  twoBandSignedKernel n (shallowPacketDepth n) (length n)
    (frozenIntermediateEarlyMask n \ frozenWideShell n) (frozenIntermediateLateMask n) h

private theorem frozenWideShellEarly_ioc (n : ℕ) :
    frozenIntermediateEarlyMask n \ frozenWideShell n ⊆ Set.Ioc (0 : ℝ) 1 :=
  fun _ ht => (earlyTrimmedFourierMask_subset_frozen n ht.1.1).1

private theorem frozenWideShellLate_ioc (n : ℕ) : frozenIntermediateLateMask n ⊆ Set.Ioc (0 : ℝ) 1 :=
  fun _ ht => ht.1.1.1

theorem frozenWideShellKernel_zero (n : ℕ) : frozenWideShellKernel n 0 = 0 := by
  simp [frozenWideShellKernel, twoBandSignedKernel, frozenPrimeCrossFrequencies,
    intermediatePrimeDifferences]

theorem frozenWideShellFourierSum_eq_kernel (n : ℕ) :
    frozenWideShellFourierSum n =
      ∑ h ∈ Icc (1 : ℤ) (n : ℤ), frozenPrimeDifferenceWeight n h * frozenWideShellKernel n h :=
  (twoBandSignedKernel_pairing n (shallowPacketDepth n) (length n)
    (frozenIntermediateEarlyMask n \ frozenWideShell n) (frozenIntermediateLateMask n)
    (frozenPrimeDifferenceWeight n)).symm

theorem frozenWideShellKernel_sum_sq_le (n : ℕ) :
    (∑ h ∈ Icc (1 : ℤ) (n : ℤ), frozenWideShellKernel n h ^ 2) ≤
      4 * (volume.real (frozenIntermediateEarlyMask n \ frozenWideShell n) +
        volume.real (frozenIntermediateLateMask n)) := by
  apply twoBandSignedKernel_sum_sq_le n (shallowPacketDepth n) (length n)
  · exact (frozenIntermediateEarlyMask_measurable n).diff (measurable_frozenWideShell n)
  · exact frozenIntermediateLateMask_measurable n
  · exact frozenWideShellEarly_ioc n
  · exact frozenWideShellLate_ioc n

theorem frozenWideShellKernel_sum_sq_le_eight (n : ℕ) :
    (∑ h ∈ Icc (1 : ℤ) (n : ℤ), frozenWideShellKernel n h ^ 2) ≤ 8 := by
  have hUnit : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by simp
  have hf : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hEm := measureReal_mono (frozenWideShellEarly_ioc n) hf
  have hTm := measureReal_mono (frozenWideShellLate_ioc n) hf
  rw [hUnit] at hEm hTm
  linarith only [frozenWideShellKernel_sum_sq_le n, hEm, hTm]

/-- An error of size at most B at each lag costs at most sqrt(8n) times B. -/
theorem frozenWideShellKernel_error_sq_le (n : ℕ) (r : ℤ → ℝ) {B : ℝ}
    (hB : ∀ h ∈ Icc (1 : ℤ) (n : ℤ), |r h| ≤ B) :
    (∑ h ∈ Icc (1 : ℤ) (n : ℤ), r h * frozenWideShellKernel n h) ^ 2 ≤
      8 * (n : ℝ) * B ^ 2 := by
  let I := Icc (1 : ℤ) (n : ℤ)
  have hCard : I.card = n := by simp [I, Int.card_Icc]
  have hR : (∑ h ∈ I, r h ^ 2) ≤ (n : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _h ∈ I, B ^ 2 := sum_le_sum fun h hh => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB h hh) 2
      _ = _ := by simp [hCard, nsmul_eq_mul]
  have hK := frozenWideShellKernel_sum_sq_le_eight n
  calc
    _ ≤ (∑ h ∈ I, r h ^ 2) * ∑ h ∈ I, frozenWideShellKernel n h ^ 2 :=
      sum_mul_sq_le_sq_mul_sq I r (frozenWideShellKernel n)
    _ ≤ ((n : ℝ) * B ^ 2) * 8 := mul_le_mul hR hK
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Every uniformly bounded coefficient error contributes arbitrarily small linear mass. -/
theorem eventually_frozenWideShellKernel_bounded_error_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ → ℝ, (∀ h ∈ Icc (1 : ℤ) (n : ℤ), |r h| ≤ B) →
      |∑ h ∈ Icc (1 : ℤ) (n : ℤ), r h * frozenWideShellKernel n h| ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop ⌈8 * B ^ 2 / ε ^ 2⌉₊] with n hn
  intro r hr
  have hn' : 8 * B ^ 2 / ε ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hScale := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hε)).mp hn')
    (Nat.cast_nonneg (α := ℝ) n)
  have hSquare := frozenWideShellKernel_error_sq_le n r hr
  exact abs_le_of_sq_le_sq (by nlinarith only [hScale, hSquare])
    (mul_nonneg hε.le (Nat.cast_nonneg n))

/-- Replacing the true pair weights by any uniformly bounded-error model
changes the actual wide-shell pairing by at most an arbitrarily small linear amount. -/
theorem eventually_frozenWideShell_model_error_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ model : ℤ → ℝ,
      (∀ h ∈ Icc (1 : ℤ) (n : ℤ), |frozenPrimeDifferenceWeight n h - model h| ≤ B) →
      |frozenWideShellFourierSum n -
        ∑ h ∈ Icc (1 : ℤ) (n : ℤ), model h * frozenWideShellKernel n h| ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_frozenWideShellKernel_bounded_error_le B hε] with n hn
  intro model hModel
  simpa only [frozenWideShellFourierSum_eq_kernel, sub_mul, sum_sub_distrib] using
    hn (fun h => frozenPrimeDifferenceWeight n h - model h) hModel

private noncomputable def periodicUnitMask (E : Set ℝ) (t : ℝ) : ℝ :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  AddCircle.liftIoc 1 0 (E.indicator (fun _ => (1 : ℝ))) (t : AddCircle (1 : ℝ))

private theorem periodicUnitMask_measurable {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (periodicUnitMask E) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact ((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).indicator hE).comp
    (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc (T := (1 : ℝ)) 0).measurable.comp AddCircle.measurable_mk'))

private theorem periodicUnitMask_periodic (E : Set ℝ) : Function.Periodic (periodicUnitMask E) 1 := by
  intro t
  unfold periodicUnitMask
  rw [AddCircle.coe_add_period]

private theorem periodicUnitMask_bounds (E : Set ℝ) (t : ℝ) :
    0 ≤ periodicUnitMask E t ∧ periodicUnitMask E t ≤ 1 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let u : ℝ := AddCircle.equivIoc (1 : ℝ) 0 (t : AddCircle (1 : ℝ))
  change 0 ≤ E.indicator (fun _ => (1 : ℝ)) u ∧ E.indicator (fun _ => (1 : ℝ)) u ≤ 1
  by_cases hu : u ∈ E <;> simp [hu]

private theorem shiftMean_unit_bounds {D : ℕ} (hD : 0 < D) {f : ℝ → ℝ}
    (hF : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (t : ℝ) :
    0 ≤ shiftMean D f t ∧ shiftMean D f t ≤ 1 := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  refine ⟨div_nonneg (sum_nonneg fun a _ => (hF _).1) hDr.le, (div_le_one hDr).mpr ?_⟩
  calc
    (∑ a ∈ range D, f (t + (a : ℝ) / D)) ≤ ∑ _a ∈ range D, (1 : ℝ) :=
      sum_le_sum fun a _ => (hF (t + (a : ℝ) / D)).2
    _ = (D : ℝ) := by simp

private theorem bounded_intervalIntegrable {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) : IntervalIntegrable f volume 0 1 := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

private theorem integral_shiftMean_mul_cos {D : ℕ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : Measurable f) (hfP : Function.Periodic f 1)
    (hF : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (h : ℕ) :
    (∫ t in (0 : ℝ)..1, shiftMean D f t * Real.cos (2 * Real.pi * ((h : ℝ) * t))) =
      if D ∣ h then ∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * ((h : ℝ) * t)) else 0 := by
  let v (t : ℝ) := Real.cos (2 * Real.pi * ((h : ℝ) * t))
  let A (a : ℕ) (t : ℝ) := f (t + (a : ℝ) / D) * v t
  let B (a : ℕ) (t : ℝ) := f t * v (t - (a : ℝ) / D)
  have hv : Continuous v := by unfold v; fun_prop
  have hvP : Function.Periodic v 1 := by
    intro t
    unfold v
    rw [show 2 * Real.pi * ((h : ℝ) * (t + 1)) =
      2 * Real.pi * ((h : ℝ) * t) + (h : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hProd (t u : ℝ) : ‖f t * v u‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF t).1]
    exact (mul_le_mul (hF t).2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hIntA (a : ℕ) : IntervalIntegrable (A a) volume 0 1 :=
    bounded_intervalIntegrable ((hf.comp (measurable_id.add measurable_const)).mul hv.measurable)
      1 (fun t => hProd (t + (a : ℝ) / D) t)
  have hIntB (a : ℕ) : IntervalIntegrable (B a) volume 0 1 :=
    bounded_intervalIntegrable (hf.mul (hv.measurable.comp (measurable_id.sub measurable_const)))
      1 (fun t => hProd t (t - (a : ℝ) / D))
  have hTranslate (a : ℕ) : (∫ t in (0 : ℝ)..1, A a t) = ∫ t in (0 : ℝ)..1, B a t := by
    let u := (a : ℝ) / (D : ℝ)
    have hBP : Function.Periodic (B a) 1 := by
      intro t
      change f (t + 1) * v (t + 1 - u) = f t * v (t - u)
      rw [hfP, show t + 1 - u = (t - u) + 1 by ring, hvP]
    have hAB : A a = fun t => B a (t + u) := by
      funext t
      change f (t + u) * v t = f (t + u) * v (t + u - u)
      rw [add_sub_cancel_right]
    rw [hAB, intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1 : ℝ) u] using hBP.intervalIntegral_add_eq u 0
  have hBackward (t : ℝ) :
      (∑ a ∈ range D, v (t - (a : ℝ) / D)) / (D : ℝ) = if D ∣ h then v t else 0 := by
    have hEven (x : ℝ) : v (-x) = v x := by simp only [v, mul_neg, Real.cos_neg]
    have hSwap (a : ℕ) : v (t - (a : ℝ) / D) = v (-t + (a : ℝ) / D) := by
      rw [← hEven (t - (a : ℝ) / D), neg_sub, sub_eq_add_neg, add_comm]
    simp_rw [hSwap]
    change shiftMean D (fun x => Real.cos (2 * Real.pi * ((h : ℝ) * x))) (-t) = _
    rw [shiftMean_cos_mode hD h]
    simp only [v, mul_neg, Real.cos_neg]
  have hIntegral :
      (∫ t in (0 : ℝ)..1, shiftMean D f t * v t) =
        ∫ t in (0 : ℝ)..1, f t * (if D ∣ h then v t else 0) := by
    calc
      _ = (∑ a ∈ range D, ∫ t in (0 : ℝ)..1, A a t) / (D : ℝ) := by
        rw [← intervalIntegral.integral_finsetSum (fun a _ => hIntA a), ← intervalIntegral.integral_div]
        apply intervalIntegral.integral_congr
        intro t _
        simp only [shiftMean, div_mul_eq_mul_div, sum_mul, A]
      _ = (∑ a ∈ range D, ∫ t in (0 : ℝ)..1, B a t) / (D : ℝ) := by
        simp_rw [hTranslate]
      _ = _ := by
        rw [← intervalIntegral.integral_finsetSum (fun a _ => hIntB a), ← intervalIntegral.integral_div]
        apply intervalIntegral.integral_congr
        intro t _
        simp only [B, ← mul_sum, mul_div_assoc, hBackward]
  by_cases hh : D ∣ h <;>
    simpa only [v, hh, ite_true, ite_false, mul_zero, intervalIntegral.integral_zero] using hIntegral

/-- The bounded real density whose cosine coefficients give the weights of the two bands. -/
noncomputable def twoBandSignedDensity (j k : ℕ) (E T : Set ℝ) (t : ℝ) : ℝ :=
  (periodicUnitMask E t - shiftMean (2 ^ (j + 1)) (periodicUnitMask E) t) +
    (shiftMean (2 ^ (j + 1)) (periodicUnitMask T) t -
      shiftMean (2 ^ (k + 1)) (periodicUnitMask T) t)

theorem twoBandSignedDensity_abs_le (j k : ℕ) (E T : Set ℝ) (t : ℝ) :
    |twoBandSignedDensity j k E T t| ≤ 2 := by
  have hPos (a : ℕ) : 0 < (2 : ℕ) ^ (a + 1) := by positivity
  have h₁ := periodicUnitMask_bounds E t
  have h₂ := shiftMean_unit_bounds (hPos j) (periodicUnitMask_bounds E) t
  have h₃ := shiftMean_unit_bounds (hPos j) (periodicUnitMask_bounds T) t
  have h₄ := shiftMean_unit_bounds (hPos k) (periodicUnitMask_bounds T) t
  unfold twoBandSignedDensity
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.2, h₃.1, h₄.2],
    by linarith only [h₁.2, h₂.1, h₃.2, h₄.1]⟩

private theorem measurable_shiftMean {f : ℝ → ℝ} (hf : Measurable f) (D : ℕ) :
    Measurable (shiftMean D f) := by
  unfold shiftMean
  fun_prop

theorem twoBandSignedDensity_memLp (j k : ℕ) {E T : Set ℝ}
    (hE : MeasurableSet E) (hT : MeasurableSet T) :
    MemLp (twoBandSignedDensity j k E T) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hEm := periodicUnitMask_measurable hE
  have hTm := periodicUnitMask_measurable hT
  have hm : Measurable (twoBandSignedDensity j k E T) :=
    (hEm.sub (measurable_shiftMean hEm _)).add
      ((measurable_shiftMean hTm _).sub (measurable_shiftMean hTm _))
  exact MemLp.of_bound hm.aestronglyMeasurable 2
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using twoBandSignedDensity_abs_le j k E T t)

private theorem integral_periodicUnitMask_mul_cos {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Ioc (0 : ℝ) 1) (h : ℕ) :
    (∫ t in (0 : ℝ)..1, periodicUnitMask E t * Real.cos (2 * Real.pi * ((h : ℝ) * t))) =
      (maskFourierCoeff E (h : ℤ)).re := by
  calc
    _ = ∫ t in Set.Ioc (0 : ℝ) 1, E.indicator (fun x => Real.cos (2 * Real.pi * ((h : ℝ) * x))) t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      change periodicUnitMask E t * Real.cos (2 * Real.pi * ((h : ℝ) * t)) = _
      unfold periodicUnitMask
      rw [AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using ht)]
      by_cases he : t ∈ E <;> simp [he]
    _ = _ := by
      rw [setIntegral_indicator hE, Set.inter_eq_right.mpr hEI,
        maskFourierCoeff_re_eq_integral_cos (hEI.trans Set.Ioc_subset_Icc_self), Int.cast_natCast]

theorem twoBandSignedKernel_eq_density (n j k h : ℕ) {E T : Set ℝ}
    (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hEI : E ⊆ Set.Ioc (0 : ℝ) 1) (hTI : T ⊆ Set.Ioc (0 : ℝ) 1)
    (hjk : j ≤ k) (hh : 1 ≤ h) (hhn : h ≤ n) :
    twoBandSignedKernel n j k E T (h : ℤ) =
      2 * (∫ t in (0 : ℝ)..1, twoBandSignedDensity j k E T t * Real.cos (2 * Real.pi * ((h : ℝ) * t))) := by
  let v (t : ℝ) := Real.cos (2 * Real.pi * ((h : ℝ) * t))
  let d := (2 : ℕ) ^ (j + 1)
  let D := (2 : ℕ) ^ (k + 1)
  let e := periodicUnitMask E
  let u := periodicUnitMask T
  have hd : 0 < d := by dsimp only [d]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hv : Continuous v := by unfold v; fun_prop
  have hBound {f : ℝ → ℝ} (hf : Measurable f) (hfB : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
      IntervalIntegrable (fun t => f t * v t) volume 0 1 := by
    apply bounded_intervalIntegrable (hf.mul hv.measurable) 1
    intro t
    change ‖f t * v t‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfB t).1]
    exact mul_le_one₀ (hfB t).2 (abs_nonneg _) (Real.abs_cos_le_one _)
  have hEm := periodicUnitMask_measurable hE
  have hTm := periodicUnitMask_measurable hT
  have hIe := hBound hEm (periodicUnitMask_bounds E)
  have hIj := hBound (measurable_shiftMean hEm d) (shiftMean_unit_bounds hd (periodicUnitMask_bounds E))
  have hIjT := hBound (measurable_shiftMean hTm d) (shiftMean_unit_bounds hd (periodicUnitMask_bounds T))
  have hIkT := hBound (measurable_shiftMean hTm D) (shiftMean_unit_bounds hD (periodicUnitMask_bounds T))
  have hFourier (B : Set ℝ) (hB : MeasurableSet B) (hBI : B ⊆ Set.Ioc (0 : ℝ) 1)
      (m : ℕ) (hm : 0 < m) :
      (∫ t in (0 : ℝ)..1, shiftMean m (periodicUnitMask B) t * v t) =
        if m ∣ h then (maskFourierCoeff B (h : ℤ)).re else 0 := by
    rw [integral_shiftMean_mul_cos hm (periodicUnitMask_measurable hB) (periodicUnitMask_periodic B)
      (periodicUnitMask_bounds B) h, integral_periodicUnitMask_mul_cos hB hBI h]
  have hCombo :
      (∫ t in (0 : ℝ)..1, twoBandSignedDensity j k E T t * v t) =
        (maskFourierCoeff E (h : ℤ)).re - (if d ∣ h then (maskFourierCoeff E (h : ℤ)).re else 0) +
          ((if d ∣ h then (maskFourierCoeff T (h : ℤ)).re else 0) -
            (if D ∣ h then (maskFourierCoeff T (h : ℤ)).re else 0)) := by
    change (∫ t in (0 : ℝ)..1, ((e t - shiftMean d e t) + (shiftMean d u t - shiftMean D u t)) * v t) = _
    simp only [add_mul, sub_mul]
    rw [intervalIntegral.integral_add (hIe.sub hIj) (hIjT.sub hIkT),
      intervalIntegral.integral_sub hIe hIj, intervalIntegral.integral_sub hIjT hIkT,
      integral_periodicUnitMask_mul_cos hE hEI h, hFourier E hE hEI d hd,
      hFourier T hT hTI d hd, hFourier T hT hTI D hD]
  have hA : (h : ℤ) ∈ frozenPrimeCrossFrequencies n j ↔ ¬ d ∣ h := by
    simp [frozenPrimeCrossFrequencies, d, hh, hhn]
  have hB : (h : ℤ) ∈ intermediatePrimeDifferences n j k ↔ d ∣ h ∧ ¬ D ∣ h := by
    simp [mem_intermediatePrimeDifferences, d, D, hh, hhn]
  change _ = 2 * (∫ t in (0 : ℝ)..1, twoBandSignedDensity j k E T t * v t)
  rw [hCombo]
  by_cases hJ : d ∣ h
  · by_cases hK : D ∣ h <;> simp [twoBandSignedKernel, hA, hB, hJ, hK]
  · have hK : ¬ D ∣ h := fun hk => hJ ((pow_dvd_pow 2 (Nat.add_le_add_right hjk 1)).trans hk)
    simp [twoBandSignedKernel, hA, hB, hJ, hK]

noncomputable def frozenWideShellSignedDensity (n : ℕ) : ℝ → ℝ :=
  twoBandSignedDensity (shallowPacketDepth n) (length n)
    (frozenIntermediateEarlyMask n \ frozenWideShell n) (frozenIntermediateLateMask n)

theorem frozenWideShellSignedDensity_memLp (n : ℕ) :
    MemLp (frozenWideShellSignedDensity n) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  twoBandSignedDensity_memLp _ _
    ((frozenIntermediateEarlyMask_measurable n).diff (measurable_frozenWideShell n))
    (frozenIntermediateLateMask_measurable n)

theorem frozenWideShellKernel_eq_density (n h : ℕ) (hj : shallowPacketDepth n ≤ length n)
    (hh : 1 ≤ h) (hhn : h ≤ n) :
    frozenWideShellKernel n (h : ℤ) =
      2 * (∫ t in (0 : ℝ)..1, frozenWideShellSignedDensity n t * Real.cos (2 * Real.pi * ((h : ℝ) * t))) :=
  twoBandSignedKernel_eq_density _ _ _ _
    ((frozenIntermediateEarlyMask_measurable n).diff (measurable_frozenWideShell n))
    (frozenIntermediateLateMask_measurable n) (frozenWideShellEarly_ioc n) (frozenWideShellLate_ioc n) hj hh hhn

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenWideShellFourierSum_eq_kernel
#print axioms Goldbach.PrivateResearch.frozenWideShellKernel_sum_sq_le
#print axioms Goldbach.PrivateResearch.eventually_frozenWideShell_model_error_le
#print axioms Goldbach.PrivateResearch.frozenWideShellKernel_eq_density
