import BeaumontWiderWindowScale
import DyadicOrbitErrorScale
import GuardedLateDirichletPrefix
import SmallDeterminantCover
import UnconditionalSmallDenominatorTail

open Filter Finset MeasureTheory
open scoped Topology

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

/-- The endpoint allowed by the short-interval estimate at modulus cutoff Q. -/
noncomputable def wideSmallRationalRadius (n Q : ℕ) : ℝ :=
  1 / (12 * (Q : ℝ)^2 * (n : ℝ)^(4/9 : ℝ))

/-- Uniform for the actual spectrum in the registered Beaumont module. -/
theorem eventually_wideSmallRational_error (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ (Real.log (n : ℝ))^K →
      totalSpectrumError n Q (wideSmallRationalRadius n Q) ≤ n / (Real.log (n : ℝ))^4 := by
  obtain ⟨C, _, T, hError⟩ := BeaumontSmallModuliPolylog.totalError_small (2*K) (3*K+6)
  filter_upwards [RationalModel.eventually_beaumont_wider_window K C T] with n hw
  intro Q hQ hLogQ
  obtain ⟨hn, hh, hhn, hQn, hTh, hCube, hScale, hLog, _, hWidth, hL,
    hEnd, hBulk, hDiag, _, hRadius⟩ := hw Q hQ hLogQ
  exact hError n Q (RationalModel.widerWindow n Q) (wideSmallRationalRadius n Q)
    hn hh hhn hQn hTh hCube hScale hLog (by unfold wideSmallRationalRadius; positivity)
    ((mul_le_mul_of_nonneg_left hRadius (by positivity)).trans hWidth) hL hEnd hBulk hDiag

/-- The entire small-rational shell, at every genuine spectral height, is
    negligible uniformly in the cutoff and the admissible outer height H.
    The shell theorem is from UnconditionalSmallDenominatorTransport. -/
theorem eventually_wideSmallRational_shell (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ Q H : ℕ,
      1 ≤ Q → B ≤ (Q : ℝ) → (Q : ℝ) ≤ (Real.log (n : ℝ))^K →
      Q^2 ≤ H → (H : ℝ)/n ≤ wideSmallRationalRadius n Q →
      (∫ t in smallDenominatorTail n Q H (Q^2), ‖frozenCubePrimeLogSeries n t‖^2) ≤
        ε*(n : ℝ) := by
  obtain ⟨D, _, hD⟩ := sum_totientRatio_le_linear
  let e := ε/3
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨4*D/e, ?_⟩
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLogLarge := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop (max 1 (8/e))
  have hSlow := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ)<2/3)).bound
    (show 0 < e / 16 by positivity)
  filter_upwards [eventually_wideSmallRational_error K, eventually_ge_atTop (2 : ℕ),
    hLogLarge, hc.eventually hSlow] with n hError hn hL hSlow
  intro Q H hQ hQB hQL hWH hWidth
  let L := Real.log (n : ℝ)
  let u := (n : ℝ)^(1/3 : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hQL1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
  have hQp : (0 : ℝ) < Q := zero_lt_one.trans_le hQL1
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hU : 1 ≤ u := Real.one_le_rpow hn1 (by norm_num)
  have hWide0 : 0 ≤ wideSmallRationalRadius n Q := by unfold wideSmallRationalRadius; positivity
  have hWideHalf : wideSmallRationalRadius n Q ≤ 1/2 := by
    unfold wideSmallRationalRadius
    have hN := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 4/9)
    have hQ2 : (1 : ℝ) ≤ (Q : ℝ)^2 := one_le_pow₀ hQL1
    have hDen : (2 : ℝ) ≤ 12 * (Q : ℝ)^2 * (n : ℝ)^(4/9 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 12*1*1).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hQ2 (by norm_num)) hN zero_le_one (by positivity))
    exact one_div_le_one_div_of_le (by norm_num) hDen
  have hShell := shell_energy_le_common_residual (by omega : 0 < n) hQ
    (Nat.le_self_pow (by decide : 2 ≠ 0) Q) hWH (le_refl Q) hWide0 hWideHalf hWidth (hD Q)
  have hV : 8 * totalSpectrumError n Q (wideSmallRationalRadius n Q) ≤ e * n := by
    apply (mul_le_mul_of_nonneg_left (hError Q hQ hQL) (by norm_num : (0 : ℝ) ≤ 8)).trans
    change 8 * (n / L^4) ≤ e * n
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hLp 4)).mpr
    have hL4 : L ≤ L^4 := by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by decide : 1 ≤ 4)
    have hz : 8/e ≤ L^4 := ((le_max_right _ _).trans hL).trans hL4
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hz) hn0.le]
  have hM : 4*D*n*Q/((Q^2 : ℕ) : ℝ) ≤ e*n := by
    have hModelEq : 4*D*n*(Q : ℝ)/(Q : ℝ)^2 = 4*D*n/Q := by
      field_simp [hQp.ne']
    rw [Nat.cast_pow, hModelEq]
    apply (div_le_iff₀ hQp).mpr
    have hScale := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hQB) hn0.le
    nlinarith only [hScale]
  have hSl : L^2 ≤ (e/16)*(n : ℝ)^(2/3 : ℝ) := by
    simpa only [Real.rpow_two, Function.comp_apply, Real.norm_of_nonneg (sq_nonneg L),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), L] using hSlow
  have hP : 2*(u+1)*(1+L)^2 ≤ e*n := by
    have hFirst : 2*(u+1) ≤ 4*u := by linarith
    have hSecond : (1+L)^2 ≤ 4*L^2 := by
      calc
        _ ≤ (2*L)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hL1]) 2
        _ = _ := by ring
    calc
      _ ≤ (4*u)*(4*L^2) := mul_le_mul hFirst hSecond (sq_nonneg _) (by positivity)
      _ = 16*u*L^2 := by ring
      _ ≤ 16*u*((e/16)*(n : ℝ)^(2/3 : ℝ)) := mul_le_mul_of_nonneg_left hSl (by positivity)
      _ = e * (u*(n : ℝ)^(2/3 : ℝ)) := by ring
      _ = e*n := by dsimp [u]; rw [← Real.rpow_add hn0]; norm_num
  dsimp only [e, u, L] at hV hM hP
  linarith only [hShell, hV, hM, hP]


noncomputable def frozenWideShell (n : ℕ) : Set ℝ :=
  let Q := frozenQ n
  let D := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  let H := 3 * D * (n.sqrt + 1) + 3 * Q
  smallDenominatorTail n Q H (Q ^ 2)

theorem measurable_frozenWideShell (n : ℕ) : MeasurableSet (frozenWideShell n) := by
  dsimp only [frozenWideShell, smallDenominatorTail]
  exact measurableSet_Icc.inter
    ((GoldbachGRHArcs.measurable_cap _ _ _).diff (GoldbachGRHArcs.measurable_cap _ _ _))

/-- The widened frozen shell has sublinear energy at every spectral height. -/
theorem eventually_frozenWideShell_energy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ t in frozenWideShell n,
      ‖frozenCubePrimeLogSeries n t‖^2) ≤ ε*(n : ℝ) := by
  obtain ⟨B, hBudget⟩ := eventually_wideSmallRational_shell 5 hε
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hQbig := (hc.comp frozenQ_tendsto_atTop).eventually_ge_atTop B
  have hLg := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop 256
  have hSlow := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) (by norm_num : (0 : ℝ) < 1/1000)).bound
    zero_lt_one
  filter_upwards [hBudget, hQbig, frozenQ_tendsto_atTop.eventually_ge_atTop 1,
    eventually_smallDeterminant_height_fits_beaumont, hLg, hc.eventually hSlow,
    eventually_ge_atTop (2 : ℕ)] with n hBudget hQB hQ hHeight hLg hSlow hn
  let L := Real.log (n : ℝ)
  let Q := frozenQ n
  let D := ⌊(n : ℝ)^(1/20 : ℝ)⌋₊
  let H := 3*D*(n.sqrt+1)+3*Q
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hL : (256 : ℝ) ≤ L := hLg
  have hL0 : 0 ≤ L := by linarith
  have hQW : (Q : ℝ) ≤ frozenOrbitHeight n := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) Q)
  have hQL : (Q : ℝ) ≤ L^5 := by
    calc
      _ ≤ (frozenOrbitHeight n : ℝ) := hQW
      _ ≤ 16*(1+L)^4 := frozenOrbitHeight_le n hn
      _ ≤ 16*(2*L)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hL]) 4) (by norm_num)
      _ = 256*L^4 := by ring
      _ ≤ L*L^4 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L^5 := by ring
  have hLp : L^5 ≤ (n : ℝ)^(1/1000 : ℝ) := by
    simpa only [Real.rpow_ofNat, Function.comp_apply, Real.norm_of_nonneg (pow_nonneg hL0 5),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_mul, L] using hSlow
  have hDp : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1/20))
  have hp := hHeight Q D hQ hDp (hQL.trans hLp) (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  exact hBudget Q H hQ hQB hQL hp.1 hp.2

/-- The part of the unit interval outside the frozen cap that has a nearby
    large-denominator center with a small determinant against a small rational. -/
noncomputable def frozenSmallDeterminantArcs (n : ℕ) : Set ℝ :=
  (Set.Icc 0 1 \ GoldbachGRHArcs.cap n ((frozenQ n)^2) ((frozenQ n)^2)) ∩
    {t | ∃ q a s b : ℕ, Real.sqrt (n : ℝ)/3 ≤ (q : ℝ) ∧
      1 ≤ s ∧ s ≤ frozenQ n ∧ b ≤ s ∧ b.Coprime s ∧
      |t - (a : ℝ)/q| ≤ 1/((q : ℝ)*Real.sqrt n) ∧
      |(s : ℝ)*a - (b : ℝ)*q| ≤ (⌊(n : ℝ)^(1/20 : ℝ)⌋₊ : ℕ)}

theorem eventually_frozenSmallDeterminantArcs_energy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ t in frozenSmallDeterminantArcs n,
      ‖frozenCubePrimeLogSeries n t‖^2) ≤ ε*(n : ℝ) := by
  filter_upwards [eventually_frozenWideShell_energy hε, eventually_ge_atTop (1 : ℕ)] with n hBudget hn
  have hSub : frozenSmallDeterminantArcs n ⊆ frozenWideShell n := by
    rintro t ⟨⟨ht,hOut⟩,q,a,s,b,hq,hs,hsQ,hbS,hcop,hArc,hDet⟩
    exact mem_smallDenominatorTail_of_nearRoot_determinant_le hn hq
      hs hsQ hbS hcop ht hArc hDet hOut
  have hCont : Continuous (fun t => ‖frozenCubePrimeLogSeries n t‖ ^ 2) := by
    unfold frozenCubePrimeLogSeries fullPrimeLogSeries cubePrefixPrimeLogSeries primeSeriesPhase
    fun_prop
  exact (setIntegral_mono_set (hCont.integrableOn_Icc.mono_set
    (show frozenWideShell n ⊆ Set.Icc 0 1 from Set.inter_subset_left))
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hSub)).trans hBudget

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_wideSmallRational_error
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_wideSmallRational_shell
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_frozenWideShell_energy
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_frozenSmallDeterminantArcs_energy
