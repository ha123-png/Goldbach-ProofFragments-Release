import LimitingPrimePairCriterion
import FejerMangoldtCenterMass
import RectangularMangoldtShift
import FejerCountPerturbation

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- The usual sharp prefix correlation uses k≤n with k+h unrestricted
at the upper endpoint. Its main term has length n. -/
noncomputable def rectangularPrimePairDeviation (n : ℕ) (h : ℤ) : ℂ :=
  (rectangularMangoldtShift n h.natAbs:ℂ) - (n:ℂ)*infiniteMangoldtCorrelation h

noncomputable def rectangularWeightedPrimePairError (n : ℕ) (J : Finset ℕ) : ℝ :=
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  ∑ h ∈ mediumEvenPrimeShifts n, (1-plateauLagWeight (packetBandRadius n/2) h) *
    (intervalWeightFourierMoment w h * rectangularPrimePairDeviation n h).re

theorem oddPrimeLogShift_natAbs_eq (n : ℕ) (h : ℤ) :
    oddPrimeLogShift n (h.natAbs:ℤ) = oddPrimeLogShift n h := by
  have habs : (h.natAbs:ℤ) = |h| := by simp
  rw [habs]
  by_cases hh : 0 ≤ h
  · rw [abs_of_nonneg hh]
  · rw [abs_of_neg (lt_of_not_ge hh),oddPrimeLogShift_neg]

theorem eventually_rectangular_pair_correction_le :
    ∀ᶠ n : ℕ in atTop, ∀ h ∈ mediumEvenPrimeShifts n,
      ‖((oddPrimeLogShift n h:ℂ) - ((n:ℂ)-(↑|h|:ℂ))*infiniteMangoldtCorrelation h) -
        rectangularPrimePairDeviation n h‖ ≤ 9*(n:ℝ)^(27/50:ℝ) := by
  obtain ⟨C,hC,hTail⟩ := norm_smallDenominatorMangoldtCorrelation_infinite_sub_at_n_le
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<23/50)).comp hNat).eventually_ge_atTop C
  filter_upwards [eventually_mediumEvenPrimeShifts_range,eventually_ge_atTop (1:ℕ),hGrow,
    eventually_logScale_le_rpow (ε := 1/100) (a := 1) (by norm_num) (by norm_num)] with
      n hRange hn hg hLog h hh
  let x : ℝ := n
  let L : ℝ := 1+Real.log n
  let v := h.natAbs
  let Z := infiniteMangoldtCorrelation h
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx := zero_lt_one.trans_le hx1
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  obtain ⟨_,hlo,hv⟩ := hRange h hh
  have hvx : (v:ℝ) ≤ x^(13/25:ℝ) := hv
  have hvn : v ≤ n := by
    have ha := hvx.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (13/25:ℝ)≤1))
    simpa only [x,Real.rpow_one,Nat.cast_le] using ha
  have hne : h ≠ 0 := by
    intro he
    have hpos : 0 < (n:ℝ)^(23/100:ℝ)/3 := by positivity
    rw [he,Int.natAbs_zero,Nat.cast_zero] at hlo
    exact (hpos.trans hlo).false
  have hTiny : C*x^(-(23/50):ℝ) ≤ 1 := by
    rw [Real.rpow_neg hx.le,← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hx _)).mpr hg
  have hModel : ‖Z‖ ≤ 2*L^2 := calc
    _ ≤ ‖Z-smallDenominatorMangoldtCorrelation n h‖+‖smallDenominatorMangoldtCorrelation n h‖ :=
      by simpa only [sub_add_cancel] using
        norm_add_le (Z-smallDenominatorMangoldtCorrelation n h) (smallDenominatorMangoldtCorrelation n h)
    _ ≤ 1+(1+Real.log n)^2 := add_le_add ((hTail n h hn hne hv).trans hTiny)
      ((norm_smallDenominatorMangoldtCorrelation_le_centerMass n h).trans (smallDenominatorMangoldtCenterMass_le_log_sq n))
    _ ≤ _ := by change 1+L^2≤2*L^2; nlinarith only [hL,sq_nonneg (L-1)]
  have hlog2 : Real.log (2*x) ≤ L := by
    rw [Real.log_mul (by norm_num) hx.ne']
    have hTwo : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    exact add_le_add hTwo le_rfl
  have h2pos : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith only [hx1])
  have hSqrt : Real.sqrt (n:ℝ) ≤ x^(13/25:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hCount := abs_oddPrimeLogShift_sub_rectangularMangoldtShift_le hn hvn
  rw [oddPrimeLogShift_natAbs_eq n h] at hCount
  have hCounts : |oddPrimeLogShift n h - rectangularMangoldtShift n v| ≤ 7*x^(13/25:ℝ)*L^2 :=
    hCount.trans (mul_le_mul (by linarith only [hSqrt,hvx]) (pow_le_pow_left₀ h2pos hlog2 2)
      (sq_nonneg _) (by positivity))
  have hZabs : ‖(↑|h|:ℂ)‖ = (v:ℝ) := by
    rw [Complex.norm_intCast]
    simp only [v,Nat.cast_natAbs,Int.cast_abs,abs_abs]
  have hLs : L^2 ≤ x^(1/50:ℝ) := calc
    _ ≤ (x^(1/100:ℝ))^2 :=
      pow_le_pow_left₀ (zero_le_one.trans hL) (by simpa only [one_mul] using hLog) _
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have heq : ((oddPrimeLogShift n h:ℂ)-((n:ℂ)-(↑|h|:ℂ))*Z)-rectangularPrimePairDeviation n h =
      ((oddPrimeLogShift n h - rectangularMangoldtShift n v:ℝ):ℂ)+(↑|h|:ℂ)*Z := by
    dsimp only [rectangularPrimePairDeviation,Z,v]
    push_cast
    ring
  rw [heq]
  apply (norm_add_le ..).trans
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,hZabs]
  calc
    _ ≤ 7*x^(13/25:ℝ)*L^2+x^(13/25:ℝ)*(2*L^2) :=
      add_le_add hCounts (mul_le_mul hvx hModel (norm_nonneg _) (by positivity))
    _ = 9*x^(13/25:ℝ)*L^2 := by ring
    _ ≤ 9*x^(13/25:ℝ)*x^(1/50:ℝ) := mul_le_mul_of_nonneg_left hLs (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hx]; norm_num [x]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_rectangular_pair_correction_le
