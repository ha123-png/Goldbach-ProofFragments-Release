import FrozenGeometricFejerGuard
import GuardedModelCircleTail
import FejerSpectrumCover
import FrozenGeometricModelSpectrum
import FejerMangoldtCenterMass

open Filter Finset MeasureTheory OAI.Problem337
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch.FrozenFarey

/-- Each fixed rational row has sublinear weighted energy, even pointwise,
on the entire circle when multiplied by the finite mesh majorant. -/
theorem eventually_geometricFejer_flatRow_le (S : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ, J ⊆ range (packetFejerMesh n) →
      (∀ j ∈ J, ∃ x ∈ frozenTrimmedGeometricTest n, ∃ z : ℤ,
        |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) →
      ∀ s b : ℕ, 1≤s → s≤S → b≤s → b.Coprime s → ∀ B : ℕ, B≤n+1 → ∀ t : ℝ,
        shiftedFejerPowerSum (packetFejerMesh n) J 64 t * flatIntervalEnergy B (t-(b:ℝ)/s) ≤ ε*n := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hG := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/25)).comp hc).eventually_lt_const hε
  filter_upwards [eventually_geometricFejer_rational_leakage S,eventually_ge_atTop (1:ℕ),
    hc.eventually_ge_atTop (4/ε),hG] with n hL hn hN hR
  intro J hJ hBack s b hs hsS hb hcop B hB t
  let M := packetFejerMesh n
  let w := shiftedFejerPowerSum M J 64 t
  let u := t-(b:ℝ)/s
  let d := (n:ℝ)^(-(23/50):ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ)≤n := Nat.one_le_cast.mpr hn
  have hw0 : 0≤w := (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).1
  have hw1 : w≤1 := (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).2.trans
    (normalizedFejer_grid_partial_nonneg_le_one (packetFejerMesh_pos n) J hJ t).2
  have hSum := RealPhase.norm_sum_phase_le_envelope u B
  change w*flatIntervalEnergy B u ≤ _
  by_cases ht : RealPhase.integerDistance u ≤ d
  · have hw := hL J hJ hBack s b hs hsS hb hcop t ht
    have he : RealPhase.envelope B u ≤ (B:ℝ) := by
      unfold RealPhase.envelope
      split_ifs <;> first | exact le_rfl | exact min_le_left _ _
    have hr : flatIntervalEnergy B u ≤ (2*(n:ℝ))^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (hSum.trans he).trans ?_
      have hB' : (B:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hB
      linarith only [hB',hn1]
    calc
      _ ≤ (n:ℝ)^(-3:ℝ)*(2*(n:ℝ))^2 := mul_le_mul hw hr (sq_nonneg _) (Real.rpow_nonneg hn0.le _)
      _ = 4/(n:ℝ) := by norm_num [Real.rpow_neg hn0.le,Real.rpow_ofNat]; field_simp; ring
      _ ≤ 4 := (div_le_self (by norm_num) hn1)
      _ ≤ ε*n := by linarith only [(div_le_iff₀ hε).mp hN]
  · have ht' : d ≤ RealPhase.integerDistance u := (lt_of_not_ge ht).le
    rw [RealPhase.envelope,ite_eq_right (hd.trans_le ht').ne'] at hSum
    have hInv : 1/(2*RealPhase.integerDistance u) ≤ (n:ℝ)^(23/50:ℝ) := by
      calc
        _ ≤ 1/d := one_div_le_one_div_of_le hd (by linarith only [ht',hd])
        _ = _ := by dsimp only [d]; rw [Real.rpow_neg hn0.le,one_div,inv_inv]
    have hr : flatIntervalEnergy B u ≤ ((n:ℝ)^(23/50:ℝ))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hSum.trans ((min_le_right _ _).trans hInv)) 2
    calc
      _ ≤ flatIntervalEnergy B u := mul_le_of_le_one_left (sq_nonneg _) hw1
      _ ≤ ((n:ℝ)^(23/50:ℝ))^2 := hr
      _ = (n:ℝ)^(-(2/25):ℝ)*n := by
        rw [← Real.rpow_mul_natCast hn0.le,
          show (23/50:ℝ)*(2:ℕ) = -(2/25)+1 by norm_num,Real.rpow_add hn0,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hR) hn0.le

/-- Uniform pointwise estimate for the complete set of bounded denominators. -/
theorem eventually_geometricFejer_smallModel_le (S : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ, J ⊆ range (packetFejerMesh n) →
      (∀ j ∈ J, ∃ x ∈ frozenTrimmedGeometricTest n, ∃ z : ℤ,
        |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) →
      ∀ B : ℕ, B≤n+1 → ∀ t : ℝ,
        shiftedFejerPowerSum (packetFejerMesh n) J 64 t * truncatedPairModelEnergy B S t ≤ ε*n := by
  let A := ((S:ℝ)+1)^2
  have hA : 0<A := by dsimp [A]; positivity
  filter_upwards [eventually_geometricFejer_flatRow_le S (div_pos hε hA)] with n h
  intro J hJ hBack B hB t
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64 t
  have hw : 0 ≤ w := (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).1
  let v := (ε/A)*(n:ℝ)
  have hv : 0≤v := mul_nonneg (div_nonneg hε.le hA.le) (Nat.cast_nonneg _)
  change w*truncatedPairModelEnergy B S t ≤ _
  unfold truncatedPairModelEnergy
  rw [mul_sum]
  calc
    _ ≤ ∑ _s ∈ Icc 1 S, (S:ℝ)*v := by
      apply sum_le_sum
      intro s hs
      obtain ⟨h1,hS⟩ := mem_Icc.mp hs
      have hφ : (1:ℝ) ≤ s.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<s)
      have hμ : |(μ s:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
      have hCoef : ((μ s:ℝ)/(s.totient:ℝ))^2 ≤ 1 := by
        rw [← sq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.totient)]
        simpa only [one_pow] using pow_le_pow_left₀ (by positivity)
          ((div_le_one (zero_lt_one.trans_le hφ)).mpr (hμ.trans hφ)) 2
      rw [mul_left_comm,mul_sum]
      refine (mul_le_of_le_one_left (sum_nonneg (fun _ _ => mul_nonneg hw (sq_nonneg _))) hCoef).trans ?_
      calc
        _ ≤ ∑ _b ∈ reducedNumerators s, v := by
          apply sum_le_sum
          intro b hb
          exact h J hJ hBack s b h1 hS (mem_range.mp (mem_filter.mp hb).1).le (mem_filter.mp hb).2 B hB t
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul,reducedNumerators_card]; exact mul_le_mul_of_nonneg_right
                      (Nat.cast_le.mpr ((Nat.totient_le _).trans hS)) hv
    _ = (S:ℝ)^2*v := by simp [Nat.card_Icc]; ring
    _ ≤ A*v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2) hv
    _ = _ := by dsimp [v]; field_simp

/-- Orthogonality leaves precisely the zero lag on the full circle. -/
theorem fullCirclePairModel_eq_diagonal {n B : ℕ} (hB : B≤n+1) (J : ℕ) :
    (∫ t in (0:ℝ)..1, truncatedPairModelEnergy B J t) = truncatedPairModelDiagonal B J := by
  let E := Set.Ioc (0:ℝ) 1
  have hLag (h : ℕ) (hh : h ∈ Icc 1 n) : (maskFourierCoeff E (h:ℤ)).re = 0 := by
    have hn : (h:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ((mem_Icc.mp hh).1 : 0<h)
    have hn' : -(h:ℤ) ≠ 0 := neg_ne_zero.mpr hn
    rw [maskFourierCoeff,show (∫ t in E, integerFourierPhase (-(h:ℤ)) t) =
      ∫ t in (0:ℝ)..1, integerFourierPhase (-(h:ℤ)) t from
      (intervalIntegral.integral_of_le zero_le_one).symm,intervalIntegral_integerFourierPhase,if_neg hn']
    rfl
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [truncatedPairModelEnergy_setIntegral_eq_positive_differences hB J E Set.Ioc_subset_Icc_self]
  have hz : (∑ h ∈ Icc 1 n, ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h J*
      (maskFourierCoeff E (h:ℤ)).re) = 0 :=
    sum_eq_zero fun h hh => by rw [hLag h hh,mul_zero]
  rw [hz]
  simp [E,Real.volume_real_Ioc_of_le zero_le_one]

theorem fullCirclePairModel_diagonal_mass (B J : ℕ) :
    truncatedPairModelDiagonal B J = (B:ℝ)*smallDenominatorMangoldtCenterMass J := by
  rw [smallDenominatorMangoldtCenterMass_eq,mul_sum]
  apply sum_congr rfl
  intro q hq
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  have hp : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  field_simp
  ring

theorem eventually_fullCirclePairModel_sparse_leakage {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, B≤n+1 →
      (n:ℝ)^(-(1/10):ℝ)*(∫ t in (0:ℝ)..1, truncatedPairModelEnergy B n t) ≤ ε*n := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hG := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/25)).comp hc).eventually_lt_const (half_pos hε)
  filter_upwards [eventually_smallDenominatorMangoldtCenterMass_le_rpow 1 (by norm_num : (0:ℝ)<1/50),
    hG,eventually_ge_atTop (1:ℕ)] with n hM hN hn
  intro B hB
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ)≤n := Nat.one_le_cast.mpr hn
  have hB' : (B:ℝ) ≤ 2*n := by
    have h : (B:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hB
    linarith only [h,hn1]
  rw [fullCirclePairModel_eq_diagonal hB,fullCirclePairModel_diagonal_mass]
  calc
    _ ≤ (n:ℝ)^(-(1/10):ℝ)*((2*(n:ℝ))*(n:ℝ)^(1/50:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn0.le _)
      refine (mul_le_mul_of_nonneg_left (hM n (by rw [Real.rpow_one])) (Nat.cast_nonneg B)).trans ?_
      exact mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg hn0.le _)
    _ = ((n:ℝ)^(-(1/10):ℝ)*(n:ℝ)^(1/50:ℝ))*(2*n) := by ring
    _ = (n:ℝ)^(-(2/25):ℝ)*(2*n) := by rw [← Real.rpow_add hn0]; norm_num
    _ ≤ (ε/2)*(2*n) := mul_le_mul_of_nonneg_right (le_of_lt hN) (by positivity)
    _ = _ := by ring

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_geometricFejer_smallModel_le
