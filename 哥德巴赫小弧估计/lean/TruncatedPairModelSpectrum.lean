import GuardedRamanujanModel
import PrimeDifferenceRamanujanTail
import TightGuardedDifferences
import CenteredFejerCoefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

open Finset OAI.Problem337
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Goldbach.PrivateResearch.FrozenFarey

private theorem conjugate_phase (h : ℤ) (t : ℝ) :
    conj (integerFourierPhase h t) = integerFourierPhase (-h) t := by
  rw [integerFourierPhase,integerFourierPhase,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

/-- The positive-lag Fourier expansion of an unnormalized interval square.
The coefficient at either sign of h equals the exact overlap length. -/
theorem flatIntervalEnergy_eq_positive_spectrum {B n : ℕ} (hB : B ≤ n+1) (t : ℝ) :
    flatIntervalEnergy B t = (B:ℝ) + 2*∑ h ∈ Icc 1 n,
      ((B-h:ℕ):ℝ)*(integerFourierPhase h t).re := by
  classical
  by_cases h0 : B=0
  · simp [h0,flatIntervalEnergy]
  let f (h : ℤ) := (fejerPairCount B h:ℝ)*(integerFourierPhase h t).re
  have heven : f.Even := by
    intro h
    simp only [f,fejerPairCount_eq_toNat,abs_neg,← conjugate_phase,Complex.conj_re]
  have hcast : (B:ℂ)≠0 := Nat.cast_ne_zero.mpr h0
  have hflat : flatIntervalEnergy B t = ∑ h ∈ fejerModes B, f h := by
    have he := normalizedFejer_coe_eq_fourier_sum B t
    have hh := congrArg (fun z : ℂ => z*(B:ℂ)^2) he
    rw [sum_mul] at hh
    have hL : (normalizedFejer B t : ℂ)*(B:ℂ)^2 = (flatIntervalEnergy B t:ℂ) := by
      simp only [normalizedFejer,flatIntervalEnergy,Complex.ofReal_pow,Complex.ofReal_div,
        Complex.ofReal_natCast,div_pow]
      field_simp
      simp only [mul_comm t]
    rw [hL] at hh
    have hr := congrArg Complex.re hh
    rw [Complex.ofReal_re,Complex.re_sum] at hr
    refine hr.trans (sum_congr rfl ?_)
    intro h _
    rw [show ((fejerPairCount B h:ℂ)/(B:ℂ)^2*integerFourierPhase h t)*(B:ℂ)^2 =
      (fejerPairCount B h:ℂ)*integerFourierPhase h t by field_simp]
    simp [f,Complex.mul_re]
  have hsubset : fejerModes B ⊆ Icc (-(n:ℤ)) n := by
    intro x hx
    simp only [fejerModes,mem_Icc] at hx ⊢
    omega
  have hext : (∑ h ∈ fejerModes B, f h) = ∑ h ∈ Icc (-(n:ℤ)) n, f h := by
    apply sum_subset hsubset
    intro h _ hnot
    have hfar : (B:ℤ) ≤ |h| := by
      by_contra! h'
      apply hnot
      simp only [fejerModes,mem_Icc]
      have := abs_lt.mp h'
      omega
    simp [f,fejerPairCount_eq_toNat,Int.toNat_of_nonpos (sub_nonpos.mpr hfar)]
  have hnval (h : ℕ) : f h = ((B-h:ℕ):ℝ)*(integerFourierPhase h t).re := by
    have hc : fejerPairCount B (h:ℤ) = B-h := by
      rw [fejerPairCount_eq_toNat,abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    simp only [f,hc]
  have hz : f 0 = B := by
    simpa [integerFourierPhase] using hnval 0
  have hsplit : range (n+1) = insert 0 (Icc 1 n) := by
    ext h
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [hflat,hext,sum_Icc_of_even_eq_range heven,hsplit,
    sum_insert (by simp),Nat.cast_zero,hz]
  simp only [hnval,nsmul_eq_mul]
  push_cast
  ring

private theorem phase_shift_conj (h : ℕ) (t u : ℝ) :
    integerFourierPhase h (t-u) = integerFourierPhase h t * conj (integerFourierPhase h u) := by
  rw [conjugate_phase]
  unfold integerFourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sum_unit_phase (s h : ℕ) :
    (∑ b ∈ reducedNumerators s, integerFourierPhase h ((b:ℝ)/s)) =
      primeDifferenceRamanujanSum s h := by
  unfold primeDifferenceRamanujanSum reducedNumerators
  apply sum_congr rfl
  intro b _
  unfold integerFourierPhase
  congr 1
  push_cast
  ring

private theorem model_cos_row (s h : ℕ) (t : ℝ) :
    ((μ s:ℝ)/(s.totient:ℝ))^2*
      ∑ b ∈ reducedNumerators s, (integerFourierPhase h (t-(b:ℝ)/s)).re =
    primeDifferenceRamanujanCoeff h s*(integerFourierPhase h t).re := by
  rw [← Complex.re_sum]
  simp_rw [phase_shift_conj]
  rw [← mul_sum,← map_sum,sum_unit_phase,primeDifferenceRamanujanCoeff_eq_weighted_sum]
  by_cases hs : Squarefree s
  · rw [primeDifferenceRamanujanSum_eq_of_squarefree hs]
    simp only [Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
      Complex.natCast_re,Complex.natCast_im,Complex.conj_re,Complex.conj_im]
    ring
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

noncomputable def truncatedPairModelDiagonal (B J : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 J, ((μ s:ℝ)/(s.totient:ℝ))^2*((s.totient:ℝ)*B)

/-- The positive periodic model has the finite singular-series coefficients
at every positive lag, with the same interval conventions as the true pairs. -/
theorem truncatedPairModelEnergy_eq_positive_spectrum {B n : ℕ} (hB : B ≤ n+1)
    (J : ℕ) (t : ℝ) :
    truncatedPairModelEnergy B J t = truncatedPairModelDiagonal B J +
      2*∑ h ∈ Icc 1 n, ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h J*
        (integerFourierPhase h t).re := by
  classical
  let N (h : ℕ) := ((B-h:ℕ):ℝ)
  let c (s : ℕ) := ((μ s:ℝ)/(s.totient:ℝ))^2
  let e (s b h : ℕ) := (integerFourierPhase h (t-(b:ℝ)/s)).re
  have hRow (s : ℕ) :
      c s*(∑ b ∈ reducedNumerators s, flatIntervalEnergy B (t-(b:ℝ)/s)) =
        c s*((s.totient:ℝ)*B) + 2*∑ h ∈ Icc 1 n,
          N h*(primeDifferenceRamanujanCoeff h s*(integerFourierPhase h t).re) := by
    simp_rw [flatIntervalEnergy_eq_positive_spectrum hB]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,reducedNumerators_card,← mul_sum,mul_add]
    apply congrArg (fun x : ℝ => c s*((s.totient:ℝ)*B)+x)
    change c s*(2*∑ b ∈ reducedNumerators s, ∑ h ∈ Icc 1 n, N h*e s b h) = _
    rw [sum_comm,mul_left_comm (c s) 2]
    apply congrArg (2 * ·)
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    rw [← mul_sum,mul_left_comm (c s) (N h)]
    exact congrArg (N h * ·) (model_cos_row s h t)
  change (∑ s ∈ Icc 1 J, c s*(∑ b ∈ reducedNumerators s, flatIntervalEnergy B (t-(b:ℝ)/s))) = _
  simp_rw [hRow]
  rw [sum_add_distrib,← mul_sum]
  apply congrArg (fun x : ℝ => truncatedPairModelDiagonal B J+x)
  apply congrArg (2 * ·)
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← mul_sum,← sum_mul,← primeDifferenceSingularSeriesCut_eq_sum_Icc]
  ring

private theorem phase_rational_eq_std {q : ℕ} [NeZero q] (a h : ℕ) :
    integerFourierPhase h ((a:ℝ)/q) = ZMod.stdAddChar ((a:ZMod q)*(h:ZMod q)) := by
  have hc := ZMod.stdAddChar_coe (N:=q) ((a:ℤ)*h)
  push_cast at hc
  rw [hc]
  unfold integerFourierPhase
  congr 1
  push_cast
  ring

private theorem tight_row_truncatedPairModelEnergy_eq {n q B : ℕ} [NeZero q]
    (hB : B ≤ n+1) (J : ℕ) (A : Finset ℕ) (hA : A ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, staticLongHighConductorWeight
      ((tightConductorRowCutoff (conductorLogScale n) q)^2) q A a *
      truncatedPairModelEnergy B J ((a:ℝ)/q)) =
      2 * ∑ h ∈ Icc 1 n, ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h J*
        tightDifferenceRow n q A h := by
  let W := staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2) q A
  let c (h : ℕ) := ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h J
  have hz : ∑ a ∈ reducedNumerators q, W a = 0 :=
    staticLongHighConductorWeight_sum (NeZero.pos q) hA
  have hRow (h : ℕ) :
      (∑ a ∈ reducedNumerators q, W a*(integerFourierPhase h ((a:ℝ)/q)).re) =
        tightDifferenceRow n q A h := by
    unfold tightDifferenceRow
    rw [dite_eq_right (NeZero.ne q)]
    simp only [signedPrimitiveLag,Complex.re_sum,Complex.re_ofReal_mul,phase_rational_eq_std,
      Int.cast_natCast,W]
  calc
    _ = ∑ a ∈ reducedNumerators q, (W a * truncatedPairModelDiagonal B J +
        2*∑ h ∈ Icc 1 n, c h * (W a*(integerFourierPhase h ((a:ℝ)/q)).re)) := by
      apply sum_congr rfl
      intro a _
      rw [truncatedPairModelEnergy_eq_positive_spectrum hB]
      change W a * (_ + 2*∑ h ∈ Icc 1 n, c h * _) = _
      rw [mul_add,mul_left_comm (W a) 2, mul_sum]
      congr 2
      apply sum_congr rfl
      intro h _
      ring
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,hz,zero_mul,zero_add,← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [← mul_sum,hRow]

/-- The projected positive model and the truncated singular-series pairing
are exactly the same number on the actual guarded rows. -/
theorem tight_model_center_sum_eq_positive_differences {n B : ℕ} (hB : B ≤ n+1)
    (J : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q) :
    (∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
      ∑ a ∈ reducedNumerators q, staticLongHighConductorWeight
        ((tightConductorRowCutoff (conductorLogScale n) q)^2) q (A q) a *
        truncatedPairModelEnergy B J ((a:ℝ)/q)) =
      ∑ h ∈ Icc 1 n, ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h J*
        tightDifferenceKernel n A h := by
  calc
    _ = ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        (2*∑ h ∈ Icc 1 n, ((B-h:ℕ):ℝ)*primeDifferenceSingularSeriesCut h J*
          tightDifferenceRow n q (A q) h) := by
      apply sum_congr rfl
      intro q hq
      let : NeZero q := ⟨((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1).ne'⟩
      rw [tight_row_truncatedPairModelEnergy_eq hB J (A q) (hA q hq)]
    _ = _ := by
      simp only [tightDifferenceKernel,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro q _
      ring

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.flatIntervalEnergy_eq_positive_spectrum
#print axioms Goldbach.PrivateResearch.FrozenFarey.truncatedPairModelEnergy_eq_positive_spectrum
#print axioms Goldbach.PrivateResearch.FrozenFarey.tight_model_center_sum_eq_positive_differences
