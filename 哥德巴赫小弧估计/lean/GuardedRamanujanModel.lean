import SharpGuardedHigherPeakTarget
import LongConductorExceptionalEnergy

open Filter Finset OAI.Problem337
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch.FrozenFarey

open GoldbachBeaumontParameters UnconditionalSmallDenominatorTail

/-- The model uses an interval of exactly B integer coefficients. Moving
the interval changes the Fourier phase but preserves its squared modulus. -/
noncomputable def flatIntervalEnergy (B : ℕ) (t : ℝ) : ℝ :=
  ‖∑ k ∈ range B, RealPhase.phase ((k:ℝ)*t)‖^2

noncomputable def truncatedPairModelEnergy (B J : ℕ) (t : ℝ) : ℝ :=
  ∑ s ∈ Icc 1 J, ((μ s : ℝ)/(s.totient:ℝ))^2 *
    ∑ b ∈ reducedNumerators s, flatIntervalEnergy B (t-(b:ℝ)/s)

/-- The guard controls circular distance as well as ordinary absolute
distance, because both representatives of the denominator-one point occur. -/
theorem sharpGuard_circle_separation {n q a s b : ℕ} (ha : a ∈ sharpGuardedNumerators n q)
    (hs : 1 ≤ s) (hQ : s ≤ denominatorCutoff n) (hM : s ≤ n.sqrt) (hb : b ≤ s)
    (hc : b.Coprime s) :
    exactDirichletRadius n.sqrt s/2 ≤ RealPhase.integerDistance ((a:ℝ)/q-(b:ℝ)/s) := by
  classical
  let x := (a:ℝ)/q
  let y := (b:ℝ)/s
  let M := n.sqrt
  let δ := exactDirichletRadius M s/2
  have hTest := (mem_filter.mp ha).2
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have haq : a < q := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : x ≤ 1 := (div_le_one hq0).mpr (Nat.cast_le.mpr haq.le)
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hy1 : y ≤ 1 := (div_le_one hs0).mpr (Nat.cast_le.mpr hb)
  have hleft := hTest.2 1 0 le_rfl (hs.trans hQ) (hs.trans hM) (by decide) (by decide)
  have hright := hTest.2 1 1 le_rfl (hs.trans hQ) (hs.trans hM) le_rfl (by decide)
  change _ < |x-(0:ℝ)/1| at hleft
  change _ < |x-(1:ℝ)/1| at hright
  simp only [zero_div,sub_zero,abs_of_nonneg hx0] at hleft
  simp only [div_one,abs_of_nonpos (sub_nonpos.mpr hx1),neg_sub] at hright
  have hδ : δ ≤ exactDirichletRadius M 1/2 := by
    dsimp [δ,exactDirichletRadius]; gcongr <;> exact_mod_cast hs
  have hxy : δ ≤ |x-y| := (hTest.2 s b hs hQ hM hb hc).le
  let z := round (x-y)
  change δ ≤ |x-y-(z:ℝ)|
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hzR : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    exact le_trans (by linarith only [hδ,hleft,hy1,hzR] : δ ≤ x-y-(z:ℝ)) (le_abs_self _)
  · simpa only [hz,Int.cast_zero,sub_zero] using hxy
  · have hzR : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    exact le_trans (by linarith only [hδ,hright,hy0,hzR] : δ ≤ -(x-y-(z:ℝ))) (neg_le_abs _)

theorem flatIntervalEnergy_le_of_sharpGuard {n q a s b : ℕ} (ha : a ∈ sharpGuardedNumerators n q)
    (hs : 1 ≤ s) (hQ : s ≤ denominatorCutoff n) (hM : s ≤ n.sqrt) (hb : b ≤ s)
    (hc : b.Coprime s) (B : ℕ) :
    flatIntervalEnergy B ((a:ℝ)/q-(b:ℝ)/s) ≤ (((n.sqrt:ℝ)+1)*(s:ℝ))^2 := by
  let u := (a:ℝ)/q-(b:ℝ)/s
  let δ := exactDirichletRadius n.sqrt s/2
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ : 0 < δ := by dsimp only [δ,exactDirichletRadius]; positivity
  have hDist : δ ≤ RealPhase.integerDistance u := sharpGuard_circle_separation ha hs hQ hM hb hc
  have h := RealPhase.norm_sum_phase_le_envelope u B
  rw [RealPhase.envelope,ite_eq_right (hδ.trans_le hDist).ne'] at h
  have hSum := h.trans ((min_le_right _ _).trans
    (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2*δ) (by linarith only [hDist])))
  have hEq : 1/(2*δ) = ((n.sqrt:ℝ)+1)*(s:ℝ) := by
    dsimp only [δ,exactDirichletRadius]; field_simp
  exact pow_le_pow_left₀ (norm_nonneg _) (hSum.trans_eq hEq) 2

/-- A uniform finite pointwise bound for the positive Ramanujan model.
The estimate here uses only that the Mobius weights have modulus at most
one. Its polynomial cost in J suffices for every polylogarithmic cutoff. -/
theorem truncatedPairModelEnergy_le_guarded {n q a J : ℕ} (ha : a ∈ sharpGuardedNumerators n q)
    (hQ : J ≤ denominatorCutoff n) (hM : J ≤ n.sqrt) (B : ℕ) :
    truncatedPairModelEnergy B J ((a:ℝ)/q) ≤ ((n.sqrt:ℝ)+1)^2*(J:ℝ)^4 := by
  let M := (n.sqrt:ℝ)+1
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have oneRow (s : ℕ) (hs : s ∈ Icc 1 J) :
      ((μ s:ℝ)/(s.totient:ℝ))^2*
        ∑ b ∈ reducedNumerators s, flatIntervalEnergy B ((a:ℝ)/q-(b:ℝ)/s) ≤ M^2*(J:ℝ)^3 := by
    obtain ⟨h1,hJ⟩ := mem_Icc.mp hs
    have hφ : (1:ℝ) ≤ s.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<s)
    have hμ : |(μ s : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
    have hCoef : ((μ s:ℝ)/(s.totient:ℝ))^2 ≤ 1 := by
      rw [← sq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.totient)]
      simpa only [one_pow] using pow_le_pow_left₀ (by positivity)
        ((div_le_one (zero_lt_one.trans_le hφ)).mpr (hμ.trans hφ)) 2
    calc
      _ ≤ ∑ b ∈ reducedNumerators s, flatIntervalEnergy B ((a:ℝ)/q-(b:ℝ)/s) :=
        mul_le_of_le_one_left (sum_nonneg (fun _ _ => sq_nonneg _)) hCoef
      _ ≤ ∑ _b ∈ reducedNumerators s, (M*(J:ℝ))^2 := by
        apply sum_le_sum
        intro b hb
        apply (flatIntervalEnergy_le_of_sharpGuard ha h1 (hJ.trans hQ) (hJ.trans hM)
          (mem_range.mp (mem_filter.mp hb).1).le (mem_filter.mp hb).2 B).trans
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ) hM0) 2
      _ ≤ (J:ℝ)*(M*(J:ℝ))^2 := by
        rw [sum_const,nsmul_eq_mul,reducedNumerators_card]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.totient_le _).trans hJ)) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ _s ∈ Icc 1 J, M^2*(J:ℝ)^3 := sum_le_sum oneRow
    _ = _ := by simp [Nat.card_Icc,M]; ring

/-- The entire selected contribution of the positive model is sublinear,
uniformly in the interval length and every guarded subfamily. -/
theorem eventually_selected_truncatedPairModelEnergy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : ℕ → Finset ℕ) (B J : ℕ),
      (∀ q ∈ longDenominators n, A q ⊆ sharpGuardedNumerators n q) →
      J ≤ denominatorCutoff n → J ≤ n.sqrt →
      (J:ℝ)^4 ≤ (n:ℝ)^sharpHalfPacketExponent →
      (∑ q ∈ longDenominators n, staticDirichletWidth n q *
        ∑ a ∈ A q, truncatedPairModelEnergy B J ((a:ℝ)/q)) ≤ ε*(n:ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_selectedCenters_total_width_sharp (show 0 < ε/4 by positivity)] with n hn hw
  intro A B J hA hQ hM hJ
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hs : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hS : ((n.sqrt:ℝ)+1)^2 ≤ 4*n := by nlinarith only [hs,hnR,sq_nonneg ((n.sqrt:ℝ)-1)]
  let H := 4*(n:ℝ)*(n:ℝ)^sharpHalfPacketExponent
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  calc
    _ ≤ ∑ q ∈ longDenominators n, staticDirichletWidth n q *
        ∑ _a ∈ selectedNumerators n q, H := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (by unfold staticDirichletWidth; positivity)
      refine (sum_le_sum (fun a ha => (truncatedPairModelEnergy_le_guarded (hA q hq ha)
        hQ hM B).trans (mul_le_mul hS hJ (by positivity) (by positivity)))).trans ?_
      exact sum_le_sum_of_subset_of_nonneg ((hA q hq).trans (filter_subset _ _))
        (fun _ _ _ => hH)
    _ = (∑ z ∈ selectedCenters n, staticDirichletWidth n z.1)*H := by
      rw [selectedCenters_sum]
      simp_rw [sum_mul,mul_sum]
    _ ≤ (ε/4*(n:ℝ)^(-sharpHalfPacketExponent))*H := mul_le_mul_of_nonneg_right hw hH
    _ = _ := by
      have hInv : (n:ℝ)^(-sharpHalfPacketExponent)*(n:ℝ)^sharpHalfPacketExponent = 1 := by
        rw [← Real.rpow_add hn0,neg_add_cancel,Real.rpow_zero]
      dsimp only [H]
      calc
        _ = ε*n*((n:ℝ)^(-sharpHalfPacketExponent)*(n:ℝ)^sharpHalfPacketExponent) := by ring
        _ = _ := by rw [hInv,mul_one]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.sharpGuard_circle_separation
#print axioms Goldbach.PrivateResearch.FrozenFarey.flatIntervalEnergy_le_of_sharpGuard
#print axioms Goldbach.PrivateResearch.FrozenFarey.truncatedPairModelEnergy_le_guarded
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_selected_truncatedPairModelEnergy_le
