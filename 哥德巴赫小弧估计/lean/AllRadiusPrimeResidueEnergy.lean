import ShortPrimeResidueArcEnergy
import SpectrumUnderGRH

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Residual mean square on a real half-width, including arcs shorter than
the reciprocal polynomial degree. The bound has no rounding or endpoint term. -/
theorem allRadius_prime_residue_energy (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q], 2 ≤ n → q ≤ n → ∀ r : ℝ,
      0 ≤ r → r ≤ 1/48 →
      (∑ a : ZMod q, ∫ β in (-r)..r,
        ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2) ≤
          C * r * (q:ℝ) * n * (1 + Real.log (n:ℝ))^4 := by
  let _ : Fact Goldbach.GRH := ⟨hGRH⟩
  obtain ⟨A,hA,hs⟩ := shortArc_prime_residue_energy hGRH
  obtain ⟨B,hB,hw⟩ := SpectrumUnderGRH.per_denominator_energy_l2
  refine ⟨max A (2*B),lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro n q _ hn hqn r hr hr48
  by_cases hthin : (n:ℝ)*r ≤ 1
  · exact (hs n q hn hqn r hr hthin).trans (by gcongr; exact le_max_left _ _)
  have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq₁ : (1:ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
  have hqp : 0 < (q:ℝ) := zero_lt_one.trans_le hq₁
  let m := r*(q:ℝ)*n
  have hm₁ : 1 ≤ m := calc
    _ ≤ (n:ℝ)*r := (lt_of_not_ge hthin).le
    _ ≤ ((n:ℝ)*r) * q := le_mul_of_one_le_right (mul_nonneg hnpos.le hr) hq₁
    _ = m := by dsimp only [m]; ring
  let H := ⌈m⌉₊
  let R := GoldbachGRHArcs.radius n H q
  have hDen : 0 < (q:ℝ)*n := mul_pos hqp hnpos
  have hR : r ≤ R := by
    apply (le_div_iff₀ hDen).mpr
    simpa only [H, m, mul_assoc] using (Nat.le_ceil m)
  have hH : (H:ℝ) ≤ 2*m :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hm₁)).le.trans (by linarith)
  have hR₂ : R ≤ 2*r := by
    apply (div_le_iff₀ hDen).mpr
    simpa only [m, mul_assoc] using hH
  have hrp : 0 < r := by by_contra! hh; have h := mul_nonpos_of_nonneg_of_nonpos hnpos.le hh; linarith
  have hRbig : 1 ≤ ((n+1:ℕ):ℝ)*R := by
    push_cast
    exact (lt_of_not_ge hthin).le.trans (mul_le_mul (by linarith) hR hr (by positivity))
  have hSpec := hw n q H hn hqn (hrp.trans_le hR) (hR₂.trans (by linarith only [hr48])) hRbig
  have hExtend (a : ZMod q) :
      (∫ β in (-r)..r, ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2) ≤
      ∫ β in (-R)..R, ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2 := by
    have hCont : Continuous (fun β => ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2) := by
      unfold GoldbachWindow.poly GoldbachFourthMoment.phase
      fun_prop
    exact intervalIntegral.integral_mono_interval (neg_le_neg hR) (neg_le_self hr) hR
      (Eventually.of_forall (fun _ => sq_nonneg _)) (hCont.intervalIntegrable _ _)
  calc
    _ ≤ _ := sum_le_sum (fun a _ => hExtend a)
    _ ≤ B * (H:ℝ) * (Real.log n)^4 := hSpec
    _ ≤ B * (2*m) * (1+Real.log n)^4 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hH hB.le)
        (pow_le_pow_left₀ (Real.log_natCast_nonneg n) (by linarith) 4)
        (by positivity) (mul_nonneg hB.le (by linarith only [hm₁]))
    _ = (2*B) * r * (q:ℝ) * n * (1+Real.log n)^4 := by dsimp only [m]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.allRadius_prime_residue_energy
