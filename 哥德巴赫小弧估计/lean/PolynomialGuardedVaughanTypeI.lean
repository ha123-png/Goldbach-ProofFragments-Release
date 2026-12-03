import FrozenFareyTarget
import WideApproximation
import VaughanTypeIOriginalSections

open Finset OAI.Problem337
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The exact Dirichlet denominator bound uses M+1, which is important
when the dual scale n/R is rounded down. -/
theorem reduced_approximant_of_polynomial_exclusion {n R : ℕ} (hR : 0 < R)
    (hRn : R ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hout : t ∉ exclusion n R R) :
    ∃ a q : ℕ, R < q ∧ q ≤ n/R ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
  let M := n/R
  have hM : 0 < M := Nat.div_pos hRn hR
  obtain ⟨q,a,hq,hqM,ha,hcop,he⟩ := reduced_dirichlet_on_unit hM ht
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hRR : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr (hR.trans_le hRn)
  have hProd : (n:ℝ) ≤ ((M:ℝ)+1)*R := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_self (n/R))).le
  have hClose : |t-(a:ℝ)/q| ≤ (R:ℝ)/(q*n) := by
    refine he.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    calc
      1*((q:ℝ)*n) ≤ q*(((M:ℝ)+1)*R) := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_left hProd hqR.le)
      _ = _ := by ring
  have hqHi : R < q := by
    by_contra! hSmall
    exact hout ⟨q,a,hq,hSmall,ha,hcop,hClose⟩
  refine ⟨a,q,hqHi,hqM,hcop,he.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ hqR.le
  exact (Nat.cast_le.mpr hqM).trans (by linarith)

private theorem common_typeI_cost {n R q : ℕ} (hR : 0 < R) (hRq : R < q)
    (hq : q ≤ n/R) {N : ℕ} (hN : N ≤ n) (A : ℕ) :
    RealTypeI.hyperbolicCost N (min A N) q ≤
      8*((A:ℝ)+2*((n:ℝ)/R))*(1+Real.log (2*(n:ℝ))) := by
  have hq0 : 0 < q := hR.trans hRq
  have hqn : q ≤ n := hq.trans (Nat.div_le_self _ _)
  have hn : 1 ≤ n := hq0.trans_le hqn
  have hn1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hRR : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr hq0
  have h1 : (q:ℝ) ≤ (n:ℝ)/R := (Nat.cast_le.mpr hq).trans Nat.cast_div_le
  have h2 : (N:ℝ)/q ≤ (n:ℝ)/R :=
    div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) hRR (Nat.cast_le.mpr hRq.le)
  have hmin : (↑(min A N):ℝ) ≤ A := Nat.cast_le.mpr (min_le_left ..)
  have hmn : (↑(min A N):ℝ) ≤ n := Nat.cast_le.mpr ((min_le_right ..).trans hN)
  have hL : 0 ≤ 1+Real.log (2*(n:ℝ)) := by
    have := Real.log_nonneg (by linarith only [hn1] : (1:ℝ) ≤ 2*n)
    linarith
  have hLogQ : 1+Real.log (2*(q:ℝ)) ≤ 1+Real.log (2*(n:ℝ)) :=
    add_le_add le_rfl (Real.log_le_log (by positivity) (by gcongr))
  have hLogM : 1+Real.log ((↑(min A N):ℝ)+1) ≤ 1+Real.log (2*(n:ℝ)) :=
    add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith only [hmn,hn1]))
  unfold RealTypeI.hyperbolicCost
  calc
    _ ≤ 8*((↑(min A N):ℝ)+q)*(1+Real.log (2*(n:ℝ))) +
        (4*(N:ℝ)/q)*(1+Real.log (2*(n:ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hLogQ (by positivity))
        (mul_le_mul_of_nonneg_left hLogM (by positivity))
    _ = (8*((↑(min A N):ℝ)+q)+4*((N:ℝ)/q))*(1+Real.log (2*(n:ℝ))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hL
      have hn0 : 0 ≤ (n:ℝ)/R := by positivity
      linarith only [h1,h2,hmin,hn0]

/-- Both true Vaughan Type I prefixes, uniformly down to N=0. The
hyperbolic lengths permit UV to exceed the guard R. -/
theorem guarded_vaughan_typeI_prefix_bounds {n R : ℕ} (hR : 0 < R) (hRn : R ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hout : t ∉ exclusion n R R)
    {N : ℕ} (hN : N ≤ n) (U V : ℕ) :
    let F := fun j : ℕ => RealPhase.phase (t*j)
    let L := 1+Real.log (2*(n:ℝ))
    ‖Vaughan.weightedSum (Ioc 0 N) F
        (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤
        16*L^2*((U:ℝ)+2*((n:ℝ)/R)) ∧
      ‖Vaughan.weightedSum (Ioc 0 N) F (Vaughan.typeICoefficient U V * ζ)‖ ≤
        8*L^2*((U:ℝ)*V+2*((n:ℝ)/R)) := by
  obtain ⟨a,q,hRq,hq,hcop,he⟩ := reduced_approximant_of_polynomial_exclusion hR hRn ht hout
  have hq0 := hR.trans hRq
  have hcopI : IsCoprime (a:ℤ) (q:ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have heI : |t-((a:ℤ):ℝ)/q| ≤ 1/(q:ℝ)^2 := by simpa using he
  have hn1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (hR.trans_le hRn)
  let L := 1+Real.log (2*(n:ℝ))
  have hLog : Real.log (N:ℝ) ≤ L := by
    have hNN : (N:ℝ) ≤ n := Nat.cast_le.mpr hN
    have hZ : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith only [hn1])
    by_cases hN0 : N=0
    · simp only [hN0,Nat.cast_zero,Real.log_zero,L]
      linarith only [hZ]
    · have he := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0) : 0 < (N:ℝ))
          (show (N:ℝ) ≤ 2*n by linarith only [hNN,hn1])
      dsimp only [L]
      linarith only [he]
  have hL : 0 ≤ L := (Real.log_natCast_nonneg N).trans hLog
  have hBase (A : ℕ) := common_typeI_cost hR hRq hq hN A
  constructor
  · refine (VaughanHyperbolic.first_typeI_real_phase_bound t a q hq0 hcopI heI N U).trans ?_
    calc
      _ ≤ 2*Real.log (N:ℝ)*(8*((U:ℝ)+2*((n:ℝ)/R))*L) :=
        mul_le_mul_of_nonneg_left (hBase U) (by positivity)
      _ ≤ 2*L*(8*((U:ℝ)+2*((n:ℝ)/R))*L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by norm_num)) (by positivity)
      _ = _ := by ring
  · refine (VaughanHyperbolic.second_typeI_real_phase_bound t a q hq0 hcopI heI N U V).trans ?_
    calc
      _ ≤ Real.log (N:ℝ)*(8*((↑(U*V):ℝ)+2*((n:ℝ)/R))*L) :=
        mul_le_mul_of_nonneg_left (hBase (U*V)) (Real.log_natCast_nonneg N)
      _ ≤ L*(8*((↑(U*V):ℝ)+2*((n:ℝ)/R))*L) := mul_le_mul_of_nonneg_right hLog (by positivity)
      _ = _ := by push_cast; ring

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.reduced_approximant_of_polynomial_exclusion
#print axioms Goldbach.PrivateResearch.FrozenFarey.guarded_vaughan_typeI_prefix_bounds
