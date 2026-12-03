import PacketLagResidue
import LagResiduePolynomial
import OddPrimeDiagonalBudget

open Filter Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet length)

/-- A sum over ordered pairs. Both signs of the integer difference are retained. -/
noncomputable def primePairLagClass (S : Finset ℕ) (q : ℕ) (r : ℤ) (t : ℝ) : ℂ :=
  ∑ p ∈ S, ∑ l ∈ S.filter (fun (l : ℕ) => Int.ModEq (q:ℤ) ((p:ℤ)-(l:ℤ)) r),
    ((Real.log (p:ℝ):ℂ) * (Real.log (l:ℝ):ℂ)) * integerFourierPhase ((p:ℤ)-(l:ℤ)) t

theorem primePairLagClass_continuous (S : Finset ℕ) (q : ℕ) (r : ℤ) :
    Continuous (primePairLagClass S q r) := by
  unfold primePairLagClass integerFourierPhase
  fun_prop

/-- The Fejer-weighted norm of a whole congruence class costs at most the
translated-grid density times the diagonal prime energy. -/
theorem weighted_primePairLagClass_le {q : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (r : ℤ) {w : ℝ → ℝ} (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    {δ : ℝ} (hAvg : ∀ α : ℝ, (∑ a ∈ range q, w ((α+(a:ℝ))/q))/(q:ℝ) ≤ δ) :
    (∫ t in (0:ℝ)..1, w t * ‖primePairLagClass S q r t‖) ≤
      δ * ∑ p ∈ S, (Real.log (p:ℝ))^2 := by
  let c (p : ℕ) := (Real.log (p:ℝ):ℂ)
  let V (t : ℝ) := ‖residualPolynomial S c t‖^2
  have hc : Continuous V := by dsimp only [V]; simp_rw [residualPolynomial_eq_sum]; fun_prop
  have hp : Function.Periodic V 1 := by
    have h := periodic_residualPolynomial_dvd S c (show 0 < 1 by decide) (fun k _ => one_dvd k)
    simp only [Nat.cast_one,div_one] at h
    intro t
    dsimp only [V]
    rw [h]
  have hclass (t : ℝ) : ‖primePairLagClass S q r t‖ = lagCharacterNorm q r V t := by
    have h := residualPolynomial_lag_character_eq_pair_sum hq r S c t
    simp only [c, Complex.conj_ofReal] at h
    change ‖_‖ = _
    rw [show primePairLagClass S q r t = _ from h.symm, norm_div]
    simp only [lagCharacterNorm, V, c, Complex.norm_natCast]
  have hI : (∫ t in (0:ℝ)..1, V t) = ∑ p ∈ S, (Real.log (p:ℝ))^2 := by
    change (∫ t in (0:ℝ)..1, ‖residualPolynomial S c t‖^2) = _
    simp_rw [residualPolynomial_eq_sum]
    rw [finite_polynomial_parseval]
    simp only [c, Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [hclass]
  exact (weighted_lag_character_integral_le hq hc hp (fun t => sq_nonneg _) hw hw0 hAvg r).trans_eq
    (congrArg (δ * ·) hI)

theorem eventually_fejer_primePairLagClass_le :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J S : Finset ℕ), J ⊆ range M → S ⊆ oddPrimeIndices n →
        (∀ t ∈ H, (m:ℝ)/2 < packet m t) →
        (∀ j ∈ J, ∃ t ∈ H, ∃ z : ℤ, |t-((j:ℝ)/M+(z:ℝ))| ≤ 1/(M:ℝ)) →
        ∀ q : ℕ, (n:ℝ)^(13/50:ℝ) ≤ q → (q:ℝ) ≤ (n:ℝ)^(19/40:ℝ) →
          ∀ r : ℤ, (∫ t in (0:ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖primePairLagClass S q r t‖) ≤
            (n:ℝ)^(-(1/80000):ℝ) * (((n:ℝ)+1) * (Real.log n)^2) := by
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_cofactor_fejer_grid_average_le]
    with n hn hgrid
  intro M m H J S hJ hS hHalf hClose q hl hu r
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn0 _).trans_le hl)
  have h := weighted_primePairLagClass_le hq S r (fejer_weight_continuous M J)
    (fun t => (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).1)
    (hgrid H J hJ hHalf hClose q hl hu)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn0.le _)
  exact (sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => sq_nonneg _)).trans
    ((oddPrimeLogShift_zero n).symm.le.trans (oddPrimeLogShift_zero_le n))

/-- The signed dyadic error after dropping the indicated prime-pair classes.
Canonical representatives in R give disjoint classes. -/
theorem eventually_dyadic_error_le_after_lag_deletion {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      let k := logCutoffDyadicDepth n
      let X := rectangularDyadicCutoff n k
      let S := (oddPrimeIndices n).filter (X < ·)
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M → D ⊆ halfPacketWindow (length n) →
      (∀ x ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n / (1+Real.log n)^8 ≤ (q:ℝ) ∧
        (q:ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |x-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n)) →
      (∀ j ∈ J, ∃ t ∈ D, ∃ z : ℤ, |t-((j:ℝ)/M+(z:ℝ))| ≤ 1/(M:ℝ)) →
      (∫ t in (0:ℝ)..1, w t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      ∀ q : ℕ, (n:ℝ)^(13/50:ℝ) ≤ q → (q:ℝ) ≤ (n:ℝ)^(19/40:ℝ) →
      ∀ R : Finset ℕ,
        rectangularDyadicWeightedPrimePairError n J k ≤
          (∫ t in (0:ℝ)..1, w t * (‖lateOddPrimeLogSeries n X t‖^2 -
            ∑ r ∈ R, (primePairLagClass S q (r:ℤ) t).re)) +
          (R.card:ℝ) * ((n:ℝ)^(-(1/80000):ℝ) * (((n:ℝ)+1)*(Real.log n)^2)) +
          ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_dyadicPrimePairError_le_lateOddPrimeEnergy hε,
    eventually_fejer_primePairLagClass_le] with n hOld hClass
  intro D J M k X S w hJ hWin hNear hBack hMean q hl hu R
  let V (t : ℝ) := ‖lateOddPrimeLogSeries n X t‖^2
  let F (r : ℕ) (t : ℝ) := w t * (primePairLagClass S q (r:ℤ) t).re
  let C := (n:ℝ)^(-(1/80000):ℝ) * (((n:ℝ)+1)*(Real.log n)^2)
  have hw : Continuous w := fejer_weight_continuous _ _
  have hw0 (t : ℝ) : 0 ≤ w t := (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).1
  have hF (r : ℕ) : Continuous (F r) := hw.mul (Complex.continuous_re.comp (primePairLagClass_continuous ..))
  have hV : Continuous V := by
    dsimp only [V,lateOddPrimeLogSeries]
    simp_rw [residualPolynomial_eq_sum]
    fun_prop
  have hOne (r : ℕ) : (∫ t in (0:ℝ)..1, F r t) ≤ C := by
    have h := hClass D J S hJ (filter_subset ..) (fun t ht => (hWin ht).2) hBack q hl hu (r:ℤ)
    refine (intervalIntegral.integral_mono zero_le_one ((hF r).intervalIntegrable ..)
      ((hw.mul (primePairLagClass_continuous S q r).norm).intervalIntegrable ..)
      (fun t => mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hw0 t))).trans h
  have hTot : (∫ t in (0:ℝ)..1, ∑ r ∈ R, F r t) ≤ (R.card:ℝ)*C := by
    rw [intervalIntegral.integral_finsetSum (f:=F) (fun r _ => (hF r).intervalIntegrable ..)]
    exact (sum_le_sum (fun r (_ : r ∈ R) => hOne r)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hSum : Continuous (fun t => ∑ r ∈ R, F r t) := continuous_finsetSum _ (fun r _ => hF r)
  have hSplit (t : ℝ) : w t * (V t - ∑ r ∈ R, (primePairLagClass S q (r:ℤ) t).re) =
      w t*V t - ∑ r ∈ R, F r t := by rw [mul_sub,mul_sum]
  change rectangularDyadicWeightedPrimePairError n J k ≤
    (∫ t in (0:ℝ)..1, w t * (V t - ∑ r ∈ R, (primePairLagClass S q (r:ℤ) t).re)) + _ + _
  simp_rw [hSplit]
  rw [intervalIntegral.integral_sub (f:=fun t => w t * V t)
      (g:=fun t => ∑ r ∈ R, F r t) ((hw.mul hV).intervalIntegrable ..) (hSum.intervalIntegrable ..)]
  have h := hOld D J hJ hWin hNear hBack hMean
  change rectangularDyadicWeightedPrimePairError n J k ≤
    (∫ t in (0:ℝ)..1, w t * V t) + ε*n/(1+Real.log n)^2 at h
  linarith only [h, hTot]

private theorem eventually_sparse_lag_cost_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Finset ℕ, (R.card:ℝ) ≤ (n:ℝ)^(1/160000:ℝ) →
      (R.card:ℝ) * ((n:ℝ)^(-(1/80000):ℝ) * (((n:ℝ)+1)*(Real.log n)^2)) ≤
        ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_logScale_le_rpow (ε:=1/640000) (a:=1) (by norm_num) zero_lt_one,
    eventually_const_rpow_le_log_budget (K:=2) (β:=1-1/320000) (by norm_num) (by norm_num) hε]
    with n hn hL hPay
  intro R hR
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog : Real.log n ≤ (n:ℝ)^(1/640000:ℝ) := by linarith only [hL]
  have hlog2 := pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog 2
  rw [← Real.rpow_mul_natCast hx.le] at hlog2
  have hsum : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith only [hx1]
  calc
    _ ≤ (n:ℝ)^(1/160000:ℝ) * ((n:ℝ)^(-(1/80000):ℝ) *
          ((2*n) * (n:ℝ)^((1/640000:ℝ)*(2:ℕ)))) :=
      mul_le_mul hR (mul_le_mul_of_nonneg_left (mul_le_mul hsum hlog2 (sq_nonneg _) (by positivity))
        (Real.rpow_nonneg hx.le _)) (by positivity) (by positivity)
    _ = 2 * (n:ℝ)^(1-1/320000:ℝ) := by
      calc
        _ = 2 * ((n:ℝ)^(1/160000:ℝ) * (n:ℝ)^(-(1/80000):ℝ) *
             (n:ℝ)^((1/640000:ℝ)*(2:ℕ)) * (n:ℝ)^((1:ℝ))) := by rw [Real.rpow_one]; ring
        _ = _ := by
          repeat rw [← Real.rpow_add hx]
          norm_num
    _ ≤ _ := hPay

/-- After all selected congruence classes are removed, the only unevaluated
integral is the signed contribution of the complementary genuine prime pairs. -/
theorem eventually_dyadic_error_le_complementary_prime_pairs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ) (J : Finset ℕ),
      let M := packetFejerMesh n
      let k := logCutoffDyadicDepth n
      let X := rectangularDyadicCutoff n k
      let S := (oddPrimeIndices n).filter (X < ·)
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M → D ⊆ halfPacketWindow (length n) →
      (∀ x ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n / (1+Real.log n)^8 ≤ (q:ℝ) ∧
        (q:ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |x-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n)) →
      (∀ j ∈ J, ∃ t ∈ D, ∃ z : ℤ, |t-((j:ℝ)/M+(z:ℝ))| ≤ 1/(M:ℝ)) →
      (∫ t in (0:ℝ)..1, w t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      ∀ q : ℕ, (n:ℝ)^(13/50:ℝ) ≤ q → (q:ℝ) ≤ (n:ℝ)^(19/40:ℝ) →
      ∀ R : Finset ℕ, R ⊆ range q → (R.card:ℝ) ≤ (n:ℝ)^(1/160000:ℝ) →
        rectangularDyadicWeightedPrimePairError n J k ≤
          (∫ t in (0:ℝ)..1, w t * (∑ p ∈ S, ∑ l ∈ S.filter (fun l : ℕ =>
              ¬ ∃ r ∈ R, Int.ModEq (q:ℤ) ((p:ℤ)-(l:ℤ)) (r:ℤ)),
              ((Real.log (p:ℝ):ℂ) * (Real.log (l:ℝ):ℂ)) *
                integerFourierPhase ((p:ℤ)-(l:ℤ)) t).re) + ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_sparse_lag_cost_le (half_pos hε),
    eventually_dyadic_error_le_after_lag_deletion (half_pos hε)] with n hn hCost hDel
  intro D J M k X S w hJ hWin hNear hBack hMean q hl hu R hR hSize
  have hq : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).trans_le hl)
  have h := hDel D J hJ hWin hNear hBack hMean q hl hu R
  have hI (t : ℝ) := lateOddPrimeLogSeries_energy_sub_lag_characters_eq_pair_sum hq R hR n X t
  simp_rw [lateOddPrimeLogSeries_lag_character_eq_pair_sum hq] at hI
  change ∀ t : ℝ, ‖lateOddPrimeLogSeries n X t‖^2 - ∑ r ∈ R, (primePairLagClass S q (r:ℤ) t).re =
    (∑ p ∈ S, ∑ l ∈ S.filter (fun l : ℕ => ¬ ∃ r ∈ R, Int.ModEq (q:ℤ) ((p:ℤ)-(l:ℤ)) (r:ℤ)),
       ((Real.log (p:ℝ):ℂ)*(Real.log (l:ℝ):ℂ))*integerFourierPhase ((p:ℤ)-(l:ℤ)) t).re at hI
  change rectangularDyadicWeightedPrimePairError n J k ≤
    (∫ t in (0:ℝ)..1, w t * (‖lateOddPrimeLogSeries n X t‖^2 -
      ∑ r ∈ R, (primePairLagClass S q (r:ℤ) t).re)) + _ + _ at h
  simp_rw [hI] at h
  have hpay := hCost R hSize
  refine h.trans ((add_le_add (add_le_add (le_refl _) hpay) (le_refl _)).trans_eq ?_)
  rw [add_assoc]
  congr 1
  ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.weighted_primePairLagClass_le
#print axioms Goldbach.PrivateResearch.eventually_fejer_primePairLagClass_le
#print axioms Goldbach.PrivateResearch.eventually_dyadic_error_le_after_lag_deletion
#print axioms Goldbach.PrivateResearch.eventually_dyadic_error_le_complementary_prime_pairs
