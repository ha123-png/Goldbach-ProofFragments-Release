import SlidingFejerLagWindow

open Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

/-- The triangle includes endpoint windows. Its scalar part is fixed by the
measured total weight, and its excess is exactly a sum of squares. -/
theorem triangularMass_sub_measured_eq {n R : ℕ} (hR : 0 < R) (f : ℕ → ℝ) :
    let S := ∑ k ∈ range (n+1), f k
    let U := (R:ℝ)*S/((n:ℝ)+R)
    triangularGramSum n R (fun k l => f k*f l) - (R:ℝ)*S^2/((n:ℝ)+R) =
      (∑ b ∈ slidingWindowStarts n R, ((∑ k ∈ slidingWindowIndices n R b, f k)-U)^2)/(R:ℝ) := by
  let B := slidingWindowStarts n R
  let F (b : ℤ) := ∑ k ∈ slidingWindowIndices n R b, f k
  let S := ∑ k ∈ range (n+1), f k
  let U := (R:ℝ)*S/((n:ℝ)+R)
  have hcnt : B.card = n+R := by rw [show B=Icc (1-(R:ℤ)) n by rfl,Int.card_Icc]; omega
  have hcntR : (B.card:ℝ) = (n:ℝ)+R := by exact_mod_cast hcnt
  have hTot : ∑ b ∈ B, F b = (R:ℝ)*S := sum_slidingWindows_coeff_eq n R f
  have hGram : triangularGramSum n R (fun k l => f k*f l) = (∑ b ∈ B, F b^2)/(R:ℝ) := by
    rw [triangularGramSum_eq_window_average hR]
    apply congrArg (fun x : ℝ => x/(R:ℝ))
    apply sum_congr rfl
    intro b _
    dsimp only [F]
    rw [pow_two,sum_mul]
    simp_rw [mul_sum]
  have hCentered : (∑ b ∈ B, (F b-U)^2) = (∑ b ∈ B, F b^2) - 2*U*((R:ℝ)*S) + ((n:ℝ)+R)*U^2 := by
    simp_rw [show ∀ b, (F b-U)^2=F b^2-(2*U)*F b+U^2 from fun _ => by ring]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hTot,sum_const,nsmul_eq_mul,hcntR]
  change triangularGramSum n R (fun k l => f k*f l) - (R:ℝ)*S^2/((n:ℝ)+R) =
    (∑ b ∈ B,(F b-U)^2)/(R:ℝ)
  rw [hGram,hCentered]
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hN : 0 < (n:ℝ)+R := by positivity
  dsimp only [U]
  field_simp [hR'.ne',hN.ne']
  ring

theorem measured_mass_le_triangular {n R : ℕ} (hR : 0 < R) (f : ℕ → ℝ) :
    (R:ℝ)*(∑ k ∈ range (n+1), f k)^2/((n:ℝ)+R) ≤ triangularGramSum n R (fun k l => f k*f l) := by
  apply sub_nonneg.mp
  rw [triangularMass_sub_measured_eq hR f]
  positivity

/-- Each rational character of the true coefficient sequence has its
own measured reference. The difference is an exact window variance. -/
theorem triangularGram_sub_measured_spectrum_eq {n R : ℕ} (hR : 0 < R) (f : ℕ → ℂ) :
    let S := ∑ k ∈ range (n+1), f k
    let α := (R:ℝ)/((n:ℝ)+R)
    triangularGramSum n R (fun k l => (f k * conj (f l)).re) - α*‖S‖^2 =
      (∑ b ∈ slidingWindowStarts n R,
        ‖(∑ k ∈ slidingWindowIndices n R b, f k) - (α:ℂ)*S‖^2)/(R:ℝ) := by
  let xr := fun k => (f k).re
  let xi := fun k => (f k).im
  have hGram : triangularGramSum n R (fun k l => (f k * conj (f l)).re) =
      triangularGramSum n R (fun k l => xr k*xr l) +
      triangularGramSum n R (fun k l => xi k*xi l) := by
    simp only [triangularGramSum,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,
      sub_neg_eq_add,mul_add,sum_add_distrib,xr,xi]
  let α := (R:ℝ)/((n:ℝ)+R)
  have hScale (x : ℝ) : α*x = (R:ℝ)*x/((n:ℝ)+R) := by dsimp [α]; ring
  have hNorm (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  dsimp only
  change triangularGramSum n R (fun k l => (f k * conj (f l)).re) -
    α*‖∑ k ∈ range (n+1), f k‖^2 =
      (∑ b ∈ slidingWindowStarts n R,
        ‖(∑ k ∈ slidingWindowIndices n R b, f k) - (α:ℂ)*(∑ k ∈ range (n+1), f k)‖^2)/(R:ℝ)
  rw [hGram]
  simp only [hNorm,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
    Complex.re_sum,Complex.im_sum,sum_add_distrib,mul_add,add_div,hScale]
  have hRe := triangularMass_sub_measured_eq (n := n) hR xr
  have hIm := triangularMass_sub_measured_eq (n := n) hR xi
  dsimp only [xr,xi] at hRe hIm ⊢
  linarith only [hRe,hIm]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.triangularMass_sub_measured_eq
#print axioms Goldbach.PrivateResearch.measured_mass_le_triangular
#print axioms Goldbach.PrivateResearch.triangularGram_sub_measured_spectrum_eq
