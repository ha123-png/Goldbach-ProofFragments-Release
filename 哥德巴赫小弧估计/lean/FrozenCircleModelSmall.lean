import GuardedRamanujanModel
import UnconditionalSmallDenominatorTail

open Filter Finset OAI.Problem337
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The elementary center-separation argument from 
    GuardedRamanujanModel, now for every real point outside a continuous cap. -/
theorem circleModel_flat_le_exterior {n Q H s b : ℕ} {x : ℝ} (hn : 1 ≤ n)
    (hH : n.sqrt+1 ≤ H) (hx : x ∈ Set.Icc 0 1) (hout : x ∉ GoldbachGRHArcs.cap n Q H)
    (hs : 1 ≤ s) (hsQ : s ≤ Q) (hb : b ≤ s) (hc : b.Coprime s) (B : ℕ) :
    flatIntervalEnergy B (x-(b:ℝ)/s) ≤ (((n.sqrt:ℝ)+1)*(s:ℝ))^2 := by
  let M : ℝ := (n.sqrt:ℝ)+1
  let y : ℝ := (b:ℝ)/s
  let δ := 1/(M*(s:ℝ))
  have hM : 0 < M := by dsimp [M]; positivity
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs1 : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hs0 : (0:ℝ) < s := zero_lt_one.trans_le hs1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hHM : M ≤ (H:ℝ) := by dsimp only [M]; exact_mod_cast hH
  have hNs : (n:ℝ) ≤ M*M := by
    dsimp only [M]
    have h := Nat.lt_succ_sqrt' n
    rw [← pow_two]
    exact_mod_cast h.le
  have hN : (n:ℝ) ≤ (H:ℝ)*M :=
    hNs.trans (mul_le_mul_of_nonneg_right hHM hM.le)
  have hWidth : δ ≤ (H:ℝ)/((s:ℝ)*n) := by
    apply (div_le_div_iff₀ (mul_pos hM hs0) (mul_pos hs0 hn0)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hN hs0.le]
  have hReject (r a : ℕ) (hr : 1 ≤ r) (hrQ : r ≤ Q) (ha : a ≤ r) (hC : a.Coprime r) :
      (H:ℝ)/((r:ℝ)*n) < |x-(a:ℝ)/r| := lt_of_not_ge fun hw =>
    hout ⟨r,a,hr,hrQ,ha,hC,hw⟩
  have hxy : δ ≤ |x-y| := hWidth.trans (hReject s b hs hsQ hb hc).le
  have hBase : δ ≤ (H:ℝ)/n := hWidth.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg H)
    hn0 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hn0.le))
  have hL := hReject 1 0 le_rfl (hs.trans hsQ) (by decide) (by decide)
  have hR := hReject 1 1 le_rfl (hs.trans hsQ) le_rfl (by decide)
  simp only [Nat.cast_zero,Nat.cast_one,zero_div,one_mul,sub_zero,abs_of_nonneg hx.1] at hL
  simp only [Nat.cast_one,div_one,one_mul,abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub] at hR
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := (div_le_one hs0).mpr (Nat.cast_le.mpr hb)
  have hDist : δ ≤ RealPhase.integerDistance (x-y) := by
    let z := round (x-y)
    change δ ≤ |x-y-(z:ℝ)|
    rcases lt_trichotomy z 0 with hz | hz | hz
    · have hzR : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      exact (by linarith only [hBase,hL,hy1,hzR] : δ ≤ x-y-(z:ℝ)).trans (le_abs_self _)
    · simpa only [hz,Int.cast_zero,sub_zero] using hxy
    · have hzR : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
      exact le_trans (by linarith only [hBase,hR,hy0,hzR] : δ ≤ -(x-y-(z:ℝ))) (neg_le_abs _)
  have ht := RealPhase.norm_sum_phase_le_envelope (x-y) B
  rw [RealPhase.envelope,ite_eq_right (hδ.trans_le hDist).ne'] at ht
  have hB := ht.trans ((min_le_right _ _).trans
    (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2*δ) (by linarith only [hDist])))
  have hInv : 1/(2*δ) ≤ M*(s:ℝ) := by
    dsimp only [δ]
    field_simp [hM.ne',hs0.ne']
    nlinarith only [mul_pos hM hs0]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB.trans hInv) 2

/-- Pointwise bound for all small model denominators on the continuous exterior. -/
theorem circleModel_trunc_le_exterior {n Q H J : ℕ} {x : ℝ} (hn : 1 ≤ n)
    (hH : n.sqrt+1 ≤ H) (hx : x ∈ Set.Icc 0 1) (hout : x ∉ GoldbachGRHArcs.cap n Q H)
    (hJ : J ≤ Q) (B : ℕ) :
    truncatedPairModelEnergy B J x ≤ (((n.sqrt:ℝ)+1)^2)*(J:ℝ)^4 := by
  let M := (n.sqrt:ℝ)+1
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have oneRow (s : ℕ) (hs : s ∈ Icc 1 J) :
      ((μ s:ℝ)/(s.totient:ℝ))^2*
        ∑ b ∈ reducedNumerators s, flatIntervalEnergy B (x-(b:ℝ)/s) ≤ M^2*(J:ℝ)^3 := by
    obtain ⟨h1,hSJ⟩ := mem_Icc.mp hs
    have hφ : (1:ℝ) ≤ s.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<s)
    have hμ : |(μ s:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
    have hCoef : ((μ s:ℝ)/(s.totient:ℝ))^2 ≤ 1 := by
      rw [← sq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.totient)]
      simpa only [one_pow] using pow_le_pow_left₀ (by positivity)
        ((div_le_one (zero_lt_one.trans_le hφ)).mpr (hμ.trans hφ)) 2
    calc
      _ ≤ ∑ b ∈ reducedNumerators s, flatIntervalEnergy B (x-(b:ℝ)/s) :=
        mul_le_of_le_one_left (sum_nonneg (fun _ _ => sq_nonneg _)) hCoef
      _ ≤ ∑ _b ∈ reducedNumerators s, (M*(J:ℝ))^2 := by
        apply sum_le_sum
        intro b hb
        exact (circleModel_flat_le_exterior hn hH hx hout h1 (hSJ.trans hJ)
          (mem_range.mp (mem_filter.mp hb).1).le (mem_filter.mp hb).2 B).trans
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hSJ) hM0) 2)
      _ ≤ (J:ℝ)*(M*(J:ℝ))^2 := by
        rw [sum_const,nsmul_eq_mul,reducedNumerators_card]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.totient_le _).trans hSJ)) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ _s ∈ Icc 1 J, M^2*(J:ℝ)^3 := sum_le_sum oneRow
    _ = _ := by simp [Nat.card_Icc,M]; ring

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.circleModel_flat_le_exterior
#print axioms Goldbach.PrivateResearch.FrozenFarey.circleModel_trunc_le_exterior
