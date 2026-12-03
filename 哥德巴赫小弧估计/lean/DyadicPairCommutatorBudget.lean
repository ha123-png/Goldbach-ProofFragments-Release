import LocalWeightCommutator

open Filter Finset
open scoped Topology

namespace Goldbach.PrivateResearch

private theorem triangularLagWeight_variation_le {r : ℕ} (hr : 0 < r) (I : Finset ℤ) :
    (∑ h ∈ I, |triangularLagWeight r (h + 1) - triangularLagWeight r h|) ≤ 2 := by
  have hCast : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hEq (h : ℤ) : triangularLagWeight r h = (r : ℝ) * centeredFejerPowerCoeff r 1 h := by
    rw [centeredFejerPowerCoeff_one, centeredFejerBaseCoeff_eq_triangle, triangularLagWeight]
    field_simp
  simp only [hEq, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ (r : ℝ) from Nat.cast_nonneg r), ← mul_sum]
  calc
    _ ≤ (r : ℝ) * (2 / (r : ℝ)) := mul_le_mul_of_nonneg_left
      (centeredFejerPowerCoeff_totalVariation_le hr 0 I) (Nat.cast_nonneg r)
    _ = 2 := by field_simp

private theorem plateauLagWeight_variation_le {r : ℕ} (hr : 0 < r) (I : Finset ℤ) :
    (∑ h ∈ I, |plateauLagWeight r (h + 1) - plateauLagWeight r h|) ≤ 6 := by
  let X (h : ℤ) := triangularLagWeight (2 * r) (h + 1) - triangularLagWeight (2 * r) h
  let Y (h : ℤ) := triangularLagWeight r (h + 1) - triangularLagWeight r h
  have hPoint (h : ℤ) : |plateauLagWeight r (h + 1) - plateauLagWeight r h| ≤
      2 * |X h| + |Y h| := by
    have he : plateauLagWeight r (h + 1) - plateauLagWeight r h = 2 * X h + -Y h := by
      dsimp only [plateauLagWeight, X, Y]
      ring
    rw [he]
    simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg] using
      abs_add_le (2 * X h) (-Y h)
  calc
    _ ≤ ∑ h ∈ I, (2 * |X h| + |Y h|) := sum_le_sum (fun h _ => hPoint h)
    _ = 2 * (∑ h ∈ I, |X h|) + ∑ h ∈ I, |Y h| := by rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * (2 : ℝ) + 2 := add_le_add
      (mul_le_mul_of_nonneg_left (triangularLagWeight_variation_le (by omega : 0 < 2*r) I) (by norm_num))
      (triangularLagWeight_variation_le hr I)
    _ = _ := by norm_num

/-- The even lag lattice uses index u for the physical lag 2u. -/
noncomputable def dyadicPairLagWeight (n : ℕ) (u : ℤ) : ℝ :=
  centeredFejerPowerCoeff (packetFejerMesh n) 64 (2 * u) *
    (1 - plateauLagWeight (packetBandRadius n / 2) (2 * u))

theorem dyadicPairLagWeight_variation_le (n : ℕ) (hr : 0 < packetBandRadius n / 2)
    (I : Finset ℤ) :
    (∑ u ∈ I, |dyadicPairLagWeight n (u + 1) - dyadicPairLagWeight n u|) ≤
      16 / (packetFejerMesh n : ℝ) := by
  let M := packetFejerMesh n
  let r := packetBandRadius n / 2
  let g := centeredFejerPowerCoeff M 64
  let b (h : ℤ) := 1 - plateauLagWeight r h
  let A (h : ℤ) := g h * b h
  let D (h : ℤ) := |A (h + 1) - A h|
  have hM : 0 < M := packetFejerMesh_pos n
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hTV (S : Finset ℤ) : (∑ h ∈ S, D h) ≤ 8 / (M : ℝ) := by
    have hPoint (h : ℤ) : D h ≤ |g (h + 1) - g h| +
        (1 / (M : ℝ)) * |plateauLagWeight r (h + 1) - plateauLagWeight r h| := by
      have he : A (h + 1) - A h =
          b (h + 1) * (g (h + 1) - g h) +
          g h * (-(plateauLagWeight r (h + 1) - plateauLagWeight r h)) := by
        dsimp only [A, b]
        ring
      have hb := plateauWeight_between_zero_one hr (h + 1)
      change |A (h + 1) - A h| ≤ _
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hb.2),
        abs_of_nonneg (centeredFejerPowerCoeff_nonneg M 64 h)]
      change b (h+1) * |g (h+1)-g h| + g h * |plateauLagWeight r (h+1)-plateauLagWeight r h| ≤ _
      have hg : g h ≤ 1 / (M : ℝ) := centeredFejerPowerCoeff_le_inv hM 63 h
      exact add_le_add
        (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hb.1))
        (mul_le_mul_of_nonneg_right hg (abs_nonneg _))
    calc
      _ ≤ ∑ h ∈ S, (|g (h + 1) - g h| +
          (1 / (M : ℝ)) * |plateauLagWeight r (h + 1) - plateauLagWeight r h|) :=
        sum_le_sum (fun h _ => hPoint h)
      _ = (∑ h ∈ S, |g (h + 1) - g h|) +
          (1 / (M : ℝ)) * ∑ h ∈ S, |plateauLagWeight r (h + 1) - plateauLagWeight r h| := by
        rw [sum_add_distrib, mul_sum]
      _ ≤ 2 / (M : ℝ) + (1 / (M : ℝ)) * 6 :=
        add_le_add (centeredFejerPowerCoeff_totalVariation_le hM 63 S)
          (mul_le_mul_of_nonneg_left (plateauLagWeight_variation_le hr S) (by positivity))
      _ = _ := by field_simp; ring
  have hEven : (∑ u ∈ I, D (2 * u)) ≤ 8 / (M : ℝ) := by
    have h := hTV (I.image (fun u => 2 * u))
    have hInj (a : ℤ) (_ : a ∈ I) (b : ℤ) (_ : b ∈ I)
        (hab : 2 * a = 2 * b) : a = b := by omega
    rw [sum_image hInj] at h
    exact h
  have hOdd : (∑ u ∈ I, D (2 * u + 1)) ≤ 8 / (M : ℝ) := by
    have h := hTV (I.image (fun u => 2 * u + 1))
    have hInj (a : ℤ) (_ : a ∈ I) (b : ℤ) (_ : b ∈ I)
        (hab : 2 * a + 1 = 2 * b + 1) : a = b := by omega
    rw [sum_image hInj] at h
    exact h
  calc
    _ ≤ ∑ u ∈ I, (D (2 * u + 1) + D (2 * u)) := by
      apply sum_le_sum
      intro u _
      change |A (2 * (u + 1)) - A (2 * u)| ≤ _
      rw [show 2 * (u + 1) = 2 * u + 1 + 1 by ring]
      exact abs_sub_le (A (2 * u + 1 + 1)) (A (2 * u + 1)) (A (2 * u))
    _ = _ := sum_add_distrib
    _ ≤ 8 / (M : ℝ) + 8 / (M : ℝ) := add_le_add hOdd hEven
    _ = _ := by dsimp only [M]; ring

/-- The input is the actual dyadic slice error. No assumption about being in
the original band is needed for an individual admissible shift. -/
theorem eventually_dyadicPairDeviation_le_on_extended_shifts :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (h : ℤ),
      h ≠ 0 → (h.natAbs : ℝ) ≤ (n : ℝ)^(13/25 : ℝ) →
      ‖rectangularDyadicPrimePairDeviation n h k‖ ≤ 3 * n * (1 + Real.log n)^2 := by
  obtain ⟨C, _, hTail⟩ := norm_smallDenominatorMangoldtCorrelation_infinite_sub_at_n_le
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 23/50)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow] with n hn hC k h hh hWidth
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hTiny : C * (n : ℝ)^(-(23/50) : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hn0 _)).mpr hC
  let L := 1 + Real.log n
  have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hModel : ‖infiniteMangoldtCorrelation h‖ ≤ 2 * L^2 := calc
    _ ≤ ‖infiniteMangoldtCorrelation h - smallDenominatorMangoldtCorrelation n h‖ +
        ‖smallDenominatorMangoldtCorrelation n h‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (infiniteMangoldtCorrelation h - smallDenominatorMangoldtCorrelation n h)
        (smallDenominatorMangoldtCorrelation n h)
    _ ≤ 1 + L^2 := add_le_add ((hTail n h hn hh hWidth).trans hTiny)
      ((norm_smallDenominatorMangoldtCorrelation_le_centerMass n h).trans
        (smallDenominatorMangoldtCenterMass_le_log_sq n))
    _ ≤ _ := by dsimp only [L]; nlinarith only [hLog, sq_nonneg (Real.log (n : ℝ))]
  have hhN : h.natAbs ≤ n := Nat.cast_le.mp (hWidth.trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (13/25 : ℝ) ≤ 1)))
  let S := ∑ j ∈ range k, rectangularDyadicSliceShift n h.natAbs j
  have hS0 : 0 ≤ S := by
    unfold S rectangularDyadicSliceShift rectangularMangoldtIntervalShift
    exact sum_nonneg (fun j _ => sum_nonneg (fun _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg))
  have hS : S ≤ (n : ℝ) * L^2 := by
    have hPlain := rectangularMangoldtShift_prefix_le (X := n) le_rfl hhN
    rw [rectangularMangoldtShift_eq_dyadic_prefix_add_slices n h.natAbs k] at hPlain
    have hLog2 : Real.log (2 * (n : ℝ)) ≤ L := by
      rw [Real.log_mul (by norm_num) hn0.ne']
      have hs := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
      dsimp only [L]
      linarith
    have hTwoN : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    exact (le_add_of_nonneg_left (rectangularMangoldtShift_nonneg _ _)).trans
      (hPlain.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTwoN hLog2 2) (Nat.cast_nonneg n)))
  have hCut0 : 0 ≤ rectangularDyadicPoint n k := by unfold rectangularDyadicPoint; positivity
  have hCutN : rectangularDyadicPoint n k ≤ n := by
    simpa only [rectangularDyadicPoint, pow_zero, div_one] using rectangularDyadicPoint_antitone n (Nat.zero_le k)
  unfold rectangularDyadicPrimePairDeviation rectangularDyadicSlicePrimePairDeviation
  rw [sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    sum_rectangularDyadicSlice_starts]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hS0, abs_of_nonneg (sub_nonneg.mpr hCutN)]
  have hM := mul_le_mul (sub_le_self (n : ℝ) hCut0) hModel (norm_nonneg _) (Nat.cast_nonneg n)
  change S + _ ≤ _
  exact (add_le_add hS hM).trans_eq (by dsimp only [L]; ring)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.dyadicPairLagWeight_variation_le
#print axioms Goldbach.PrivateResearch.eventually_dyadicPairDeviation_le_on_extended_shifts
