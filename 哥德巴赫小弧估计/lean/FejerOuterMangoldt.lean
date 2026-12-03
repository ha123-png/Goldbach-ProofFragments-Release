import FejerOuterShell
import FejerMangoldtShifts

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem vonMangoldt_le_log_of_le {n k : ℕ} (hk : k ≤ n) :
    ArithmeticFunction.vonMangoldt k ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · simpa only [ArithmeticFunction.map_zero] using Real.log_natCast_nonneg n
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr hkPos) (Nat.cast_le.mpr hk))

/-- A direct bound on the finite correlation, including either sign of the lag. -/
theorem norm_mangoldtShift_le_log_square (n : ℕ) (h : ℤ) :
    ‖(mangoldtShift n h : ℂ)‖ ≤ ((n : ℝ) + 1) * (Real.log (n : ℝ))^2 := by
  have hAbs : mangoldtShift n |h| = mangoldtShift n h := by
    by_cases hPos : 0 ≤ h
    · rw [abs_of_nonneg hPos]
    · rw [abs_of_nonpos (by omega : h ≤ 0), mangoldtShift_neg]
  rw [← hAbs, ← Int.natCast_natAbs, mangoldtShift_nat]
  let A := (range (n + 1)).filter (fun l => l + h.natAbs ≤ n)
  have hNonneg : 0 ≤ ∑ l ∈ A,
      ArithmeticFunction.vonMangoldt (l+h.natAbs) * ArithmeticFunction.vonMangoldt l := by
    exact sum_nonneg (fun l _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg)
  rw [Complex.norm_of_nonneg hNonneg]
  calc
    _ ≤ ∑ _l ∈ A, (Real.log (n : ℝ))^2 := by
      apply sum_le_sum
      intro l hl
      have hlh := (mem_filter.mp hl).2
      rw [pow_two]
      exact mul_le_mul (vonMangoldt_le_log_of_le hlh) (vonMangoldt_le_log_of_le (by omega))
        ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)
    _ ≤ ∑ _l ∈ range (n+1), (Real.log (n : ℝ))^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]

private theorem eventually_norm_mangoldtShift_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℤ, ‖(mangoldtShift n h : ℂ)‖ ≤ 2*(n:ℝ)^(1+δ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_logScale_le_rpow
    (ε := δ/2) (a := 1) (by positivity) (by norm_num)] with n hn hLog h
  let x : ℝ := n
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hLogLe : Real.log x ≤ x^(δ/2) := by
    change 1 + Real.log x ≤ 1 * x^(δ/2) at hLog
    linarith
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  calc
    _ ≤ (x+1)*(Real.log x)^2 := norm_mangoldtShift_le_log_square n h
    _ ≤ (2*x)*(x^(δ/2))^2 := mul_le_mul (by linarith)
      (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hLogLe 2) (sq_nonneg _) (by positivity)
    _ = 2*(x^(1:ℝ)*x^((δ/2)*(2:ℕ))) := by
      rw [Real.rpow_one, Real.rpow_mul_natCast hx.le, mul_assoc]
    _ = 2*x^(1+δ) := by rw [← Real.rpow_add hx]; congr 2; push_cast; ring

/-- Omitting the outermost power-width frequency strips changes the
actual weighted Mangoldt energy by at most any positive logarithmic budget. -/
theorem eventually_integral_fejerPow64_mangoldt_eq_inner_pair_add_small
    {β ε : ℝ} (hβ : 0 ≤ β) (hWide : 128*β < 6477/100) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ),
      let M := packetFejerMesh n
      let B : ℤ := 64*((M:ℤ)-1)
      let w := shiftedFejerPowerSum M J 64
      let T := Icc (-B) B \ fejerPow64OuterShell M (packetFejerOuterDepth n β)
      J ⊆ range M →
      |(∫ t in (0:ℝ)..1, w t *
        ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2) -
        (∑ h ∈ T, intervalWeightFourierMoment w h * (mangoldtShift n h:ℂ)).re| ≤
          ε*(n:ℝ)/(1+Real.log n)^2 := by
  let δ := (6477/100 - 128*β)/2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hγ : 128*β+(1+δ)-6477/100 < 1 := by dsimp only [δ]; linarith
  filter_upwards [eventually_norm_mangoldtShift_le_rpow hδ,
    eventually_packet_fejerPow64_outer_shell_le (K := 2) (γ := 1+δ)
      (by norm_num) hβ hγ hε] with n hShift hPay J M B w T hJ
  let H := fejerPow64OuterShell M (packetFejerOuterDepth n β)
  let f (h : ℤ) : ℂ := intervalWeightFourierMoment w h * (mangoldtShift n h:ℂ)
  have hSub : H ⊆ Icc (-B) B := filter_subset _ _
  have hSplit : (∑ h ∈ Icc (-B) B, f h) = (∑ h ∈ T, f h) + ∑ h ∈ H, f h :=
    (sum_sdiff hSub).symm
  rw [integral_fejerPow64_mangoldt_eq_shift_pair]
  change |(∑ h ∈ Icc (-B) B, f h).re - (∑ h ∈ T, f h).re| ≤ _
  rw [hSplit, Complex.add_re, add_sub_cancel_left]
  exact ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _)).trans
    (hPay J H (fun h => (mangoldtShift n h : ℂ)) hJ Subset.rfl (fun h _ => hShift h))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_integral_fejerPow64_mangoldt_eq_inner_pair_add_small
