import LogCutoffPeakMass
import CenteredFejerCoefficients
import NearRootFejerSeparation
import FejerPowerLeakage
import DyadicDivisibleShiftBudget

open Filter Finset MeasureTheory OAI.Problem337

namespace Goldbach.PrivateResearch

noncomputable def lagSmoothingWidth (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (101/200 : ℝ)⌋₊ + 1

/-- Fourier transform of the true, tapered lag deviations at one grid center. -/
noncomputable def dyadicLagRow (n k j : ℕ) : ℂ :=
  let M := packetFejerMesh n
  ∑ h ∈ mediumEvenPrimeShifts n,
    ((1 - plateauLagWeight (packetBandRadius n / 2) h : ℝ) : ℂ) *
    (centeredFejerPowerCoeff M 64 h : ℂ) * rectangularDyadicPrimePairDeviation n h k *
    integerFourierPhase h ((j : ℝ) / M)

theorem rectangularDyadicWeightedPrimePairError_eq_gridRows (n k : ℕ) (J : Finset ℕ) :
    rectangularDyadicWeightedPrimePairError n J k = ∑ j ∈ J, (dyadicLagRow n k j).re := by
  unfold rectangularDyadicWeightedPrimePairError dyadicLagRow
  simp only [intervalWeightFourierMoment_shiftedFejerPower_eq_coeff, Complex.re_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro h _
  rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  ring

theorem norm_dyadicLagRow_le {n k : ℕ} (j : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (hr : 0 < packetBandRadius n / 2)
    (hE : ∀ h ∈ mediumEvenPrimeShifts n, ‖rectangularDyadicPrimePairDeviation n h k‖ ≤ K) :
    ‖dyadicLagRow n k j‖ ≤ K := by
  let M := packetFejerMesh n
  let B : ℤ := 64 * ((M : ℤ) - 1)
  let S := mediumEvenPrimeShifts n
  have hSub : S ⊆ Icc (-B) B := fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  have hMass : ∑ h ∈ S, centeredFejerPowerCoeff M 64 h ≤ 1 := by
    apply (sum_le_sum_of_subset_of_nonneg hSub (fun i _ _ => centeredFejerPowerCoeff_nonneg M 64 i)).trans
    exact (centeredFejerPowerCoeff_sum (packetFejerMesh_pos n) 64).le
  unfold dyadicLagRow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ S, centeredFejerPowerCoeff M 64 h * K := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hp,hp'⟩ := plateauWeight_between_zero_one hr h
      have hg := centeredFejerPowerCoeff_nonneg M 64 h
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp'),
        abs_of_nonneg (centeredFejerPowerCoeff_nonneg (packetFejerMesh n) 64 h), integerFourierPhase,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hg (sub_le_self _ hp)) (norm_nonneg _)).trans
      exact mul_le_mul_of_nonneg_left (hE _ hh) hg
    _ = (∑ h ∈ S, centeredFejerPowerCoeff M 64 h) * K := (sum_mul ..).symm
    _ ≤ K := (mul_le_mul_of_nonneg_right hMass hK).trans_eq (one_mul _)

/-- The width is strictly smaller in order than the mesh. On every center selected
by the actual near-root peaks the 256-fold triangular mean is power-saving. -/
theorem eventually_selected_grid_lag_smoothing :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ) (J : Finset ℕ), HasNearRootResidualPeaks n y D →
      (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
        |x - ((j : ℝ)/(packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1/(packetFejerMesh n : ℝ)) →
      ∀ j ∈ J, normalizedFejer (lagSmoothingWidth n) (0 - (j : ℝ)/packetFejerMesh n) ^ 256 ≤
        (n : ℝ)^(-2 : ℝ) := by
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 14/25)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((2:ℝ)^512)
  filter_upwards [eventually_nearRoot_fejer_grid_separation, eventually_ge_atTop (1:ℕ), hGrow]
    with n hSep hn hG y D J hPeak hBack j hj
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 := zero_lt_one.trans_le hn1
  have hs := Real.sqrt_pos.mpr hn0
  let t : ℝ := 0 - (j : ℝ)/packetFejerMesh n
  let d : ℝ := 1 / (4 * Real.sqrt n)
  let T := lagSmoothingWidth n
  have hgeom := hSep D J (fun x hx => by
    obtain ⟨a,q,hq,hlo,hhi,hc,hd,_⟩ := hPeak x hx
    exact ⟨a,q,hq,hlo,hhi,hc,hd⟩) hBack 1 0 0 (by decide)
      (by simpa only [Nat.cast_one] using Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/500))
      (by simp) j hj (round t)
  have hDist : d ≤ RealPhase.integerDistance t := by
    simpa [RealPhase.integerDistance, d, t, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hgeom
  have hT : 0 < T := Nat.zero_lt_succ _
  have hTR : (n : ℝ)^(101/200:ℝ) ≤ T := by
    simpa [T,lagSmoothingWidth] using (Nat.lt_floor_add_one ((n:ℝ)^(101/200:ℝ))).le
  have hbase : 1/(2*(T:ℝ)*d) ≤ 2 * (n:ℝ)^(-(1/200):ℝ) := calc
    _ = 2 * Real.sqrt n / T := by dsimp [d]; field_simp; ring
    _ ≤ 2 * Real.sqrt n / (n:ℝ)^(101/200:ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hTR
    _ = _ := by rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hn0]; norm_num
  have hbound := normalizedFejer_le_of_integerDistance hT (show 0 < d by dsimp [d]; positivity) hDist
  change normalizedFejer T t ^ 256 ≤ _
  calc
    _ ≤ ((2 * (n:ℝ)^(-(1/200):ℝ))^2)^256 :=
      pow_le_pow_left₀ (normalizedFejer_nonneg _ _) (hbound.trans (pow_le_pow_left₀ (by positivity) hbase 2)) _
    _ = (2:ℝ)^512 * (n:ℝ)^(-(64/25):ℝ) := by
      rw [← pow_mul, mul_pow, ← Real.rpow_mul_natCast hn0.le]
      norm_num
    _ ≤ (n:ℝ)^(14/25:ℝ) * (n:ℝ)^(-(64/25):ℝ) := mul_le_mul_of_nonneg_right hG (by positivity)
    _ = _ := by rw [← Real.rpow_add hn0]; norm_num

/-- The lossless side of the split. It pairs the actual lag series with its
difference from a compactly supported triangular average in the lag variable. -/
noncomputable def highPassDyadicPairError (n k : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, (1 - normalizedFejer (lagSmoothingWidth n)
    (0 - (j : ℝ) / packetFejerMesh n) ^ 256) * (dyadicLagRow n k j).re

theorem eventually_abs_dyadicPairError_sub_grid_filter_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (k : ℕ) (c : ℕ → ℝ), J ⊆ range (packetFejerMesh n) →
      (∀ j ∈ J, 0 ≤ c j ∧ c j ≤ (n:ℝ)^(-2:ℝ)) →
      |rectangularDyadicWeightedPrimePairError n J k - ∑ j ∈ J, (1-c j) * (dyadicLagRow n k j).re| ≤
        ε * n / (1 + Real.log n)^2 := by
  filter_upwards [eventually_dyadic_prime_pair_deviation_bound,
    eventually_packetBand_halfRadius_scale, eventually_packetFejerMesh_scale,
    eventually_logScale_le_rpow (ε:=1/4) (a:=1) (by norm_num) (by norm_num),
    eventually_const_rpow_le_log_budget (K:=6) (β:=1/2) (by norm_num) (by norm_num) hε,
    eventually_ge_atTop (1:ℕ)] with n hE hrad hMesh hLog hPay hn
  intro J k c hJ hc
  let L := 1 + Real.log (n : ℝ)
  let row (j : ℕ) := (dyadicLagRow n k j).re
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 := zero_lt_one.trans_le hn1
  have hdiff : rectangularDyadicWeightedPrimePairError n J k - (∑ j ∈ J, (1-c j) * row j) =
      ∑ j ∈ J, c j * row j := by
    rw [rectangularDyadicWeightedPrimePairError_eq_gridRows, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    change row j - (1 - c j) * row j = c j * row j
    ring
  have hCard : (J.card : ℝ) ≤ 2 * n := calc
    _ ≤ (packetFejerMesh n : ℝ) := Nat.cast_le.mpr ((card_le_card hJ).trans_eq (card_range _))
    _ ≤ 2 * (n:ℝ)^(51/100:ℝ) := hMesh.2.2
    _ ≤ 2*n := by
      simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (51/100:ℝ) ≤ 1)) (by norm_num : (0:ℝ) ≤ 2)
  have hLs : L^2 ≤ (n:ℝ)^(1/2:ℝ) := calc
    _ ≤ ((n:ℝ)^(1/4:ℝ))^2 := pow_le_pow_left₀ (by dsimp [L]; positivity) (by simpa [L] using hLog) 2
    _ = _ := by rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  have hcost (j : ℕ) (hj : j ∈ J) : |c j * row j| ≤ (n:ℝ)^(-2:ℝ) * (3 * n * L^2) := by
    rw [abs_mul, abs_of_nonneg (hc j hj).1]
    apply mul_le_mul (hc j hj).2 _ (abs_nonneg _) (by positivity)
    exact (Complex.abs_re_le_norm _).trans (norm_dyadicLagRow_le j (by positivity) hrad.1 (hE k))
  rw [hdiff]
  calc
    _ ≤ ∑ j ∈ J, |c j * row j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, ((n:ℝ)^(-2:ℝ) * (3*n*L^2)) := sum_le_sum hcost
    _ = (J.card:ℝ) * ((n:ℝ)^(-2:ℝ) * (3*n*L^2)) := by simp
    _ ≤ (2*n) * ((n:ℝ)^(-2:ℝ) * (3*n*L^2)) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = 6 * L^2 := by rw [Real.rpow_neg hn0.le, Real.rpow_two]; field_simp; ring
    _ ≤ 6 * (n:ℝ)^(1/2:ℝ) := by gcongr
    _ ≤ _ := hPay

theorem eventually_abs_grid_smooth_dyadicPairError_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ) (J : Finset ℕ) (k : ℕ),
      HasNearRootResidualPeaks n y D → J ⊆ range (packetFejerMesh n) →
      (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
        |x - ((j:ℝ)/packetFejerMesh n + (z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) →
      |rectangularDyadicWeightedPrimePairError n J k - highPassDyadicPairError n k J| ≤
        ε * n / (1 + Real.log n)^2 := by
  filter_upwards [eventually_abs_dyadicPairError_sub_grid_filter_le hε,
    eventually_selected_grid_lag_smoothing] with n hCost hSmooth y D J k hP hJ hBack
  exact hCost J k _ hJ (fun j hj => ⟨pow_nonneg (normalizedFejer_nonneg ..) _,
    hSmooth y D J hP hBack j hj⟩)

theorem eventually_highPass_dyadicPairError_controls_peak_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
          |x - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ)) ∧
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2 * (n : ℝ)^(-(3 / 25) : ℝ) ∧
        (1 / 4 : ℝ)^64 * (y * volume.real D) ≤
          512 * (ε * n / (1 + Real.log n)^2 + highPassDyadicPairError n (logCutoffDyadicDepth n) J) := by
  filter_upwards [eventually_logCutoff_dyadicPrimePairError_controls_peak_mass (half_pos hε),
    eventually_abs_grid_smooth_dyadicPairError_le (half_pos hε)] with n hPeak hError y D hy hD hW hP
  obtain ⟨J,hJ,hBack,hMean,h⟩ := hPeak y D hy hD hW hP
  refine ⟨J,hJ,hBack,hMean,h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  have he := (abs_le.mp (hError y D J (logCutoffDyadicDepth n) hP hJ hBack)).2
  linarith only [he, show ε*n/(1+Real.log n)^2 = 2*((ε/2)*n/(1+Real.log n)^2) by ring]

/-- The physical multiplier is exactly a finite average of translated phases.
The signs are fixed by the positive testing convention in the original sum. -/
theorem one_sub_smoother_mul_phase {T : ℕ} (hT : 0 < T) (p : ℕ) (h : ℤ) (x : ℝ) :
    let B : ℤ := (p : ℤ) * ((T : ℤ) - 1)
    ((1 - normalizedFejer T (0-x)^p : ℝ) : ℂ) * integerFourierPhase h x =
      ∑ u ∈ Icc (-B) B, (centeredFejerPowerCoeff T p u : ℂ) *
        (integerFourierPhase h x - integerFourierPhase (h+u) x) := by
  intro B
  let a (u : ℤ) : ℂ := centeredFejerPowerCoeff T p u
  have hBand : HasIntegerFourierBand (fun t => ((normalizedFejer T t^p : ℝ) : ℂ)) B := by
    have he : (fun t => ((normalizedFejer T t^p : ℝ) : ℂ)) =
        ((fun t : ℝ => (normalizedFejer T (t-0) : ℂ))^p) := by
      funext t
      rw [Pi.pow_apply, sub_zero, Complex.ofReal_pow]
    rw [he]
    exact (normalizedFejer_translate_hasFourierBand T 0).pow p
  have hOne : ∑ u ∈ Icc (-B) B, a u = 1 := by
    simpa only [a, ← Complex.ofReal_sum, Complex.ofReal_one] using
      congrArg Complex.ofReal (centeredFejerPowerCoeff_sum hT p)
  have hInv := intervalWeightFourierMoment_inversion hBand (0-x)
  have hNeg (u : ℤ) : integerFourierPhase (-u) (0-x) = integerFourierPhase u x := by
    unfold integerFourierPhase
    congr 1
    push_cast
    ring
  have hFour : ∑ u ∈ Icc (-B) B, a u * integerFourierPhase u x =
      ((normalizedFejer T (0-x)^p : ℝ) : ℂ) := by
    simpa only [a, ← centeredFejerPowerCoeff_eq_moment, hNeg] using hInv
  have hAdd (u : ℤ) : integerFourierPhase (h+u) x = integerFourierPhase u x * integerFourierPhase h x := by
    unfold integerFourierPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change _ = ∑ u ∈ Icc (-B) B, a u * _
  simp only [hAdd, mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, hOne, hFour,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem lag_smoothing_support_bound (n : ℕ) :
    ((256 * (lagSmoothingWidth n - 1) : ℕ) : ℝ) ≤ 256 * (n:ℝ)^(101/200:ℝ) := by
  simp only [lagSmoothingWidth, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)

#print axioms one_sub_smoother_mul_phase

#print axioms eventually_highPass_dyadicPairError_controls_peak_mass

end Goldbach.PrivateResearch


