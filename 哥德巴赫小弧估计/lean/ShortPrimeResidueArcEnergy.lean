import Conjectures.Goldbach.FrontierGrhMediumZones
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Algebra.BigOperators.Module

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

open GoldbachFourthMoment (phase phase_add)

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private theorem phase_step_bound (k : ℕ) (β : ℝ) :
    ‖phase (((k + 1 : ℕ) : ℝ) * β) - phase ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  have hStep : (((k + 1 : ℕ) : ℝ) * β) = (k : ℝ) * β + β := by
    push_cast
    ring
  rw [hStep, phase_add, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  unfold phase
  rw [mul_comm _ Complex.I]
  calc
    _ ≤ ‖(2 * Real.pi * β : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)]

private theorem vector_phase_twist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : ℕ → E) (n : ℕ) (β : ℝ) {B : ℝ}
    (hPrefix : ∀ m ≤ n, ‖∑ k ∈ range (m + 1), w k‖ ≤ B) :
    ‖∑ k ∈ range (n + 1), phase ((k : ℝ) * β) • w k‖ ≤
      B * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
  let A (m : ℕ) : E := ∑ k ∈ range (m + 1), w k
  let g (k : ℕ) : ℂ := phase ((k : ℝ) * β)
  let V (k : ℕ) : E := (g (k + 1) - g k) • A k
  have hAbel : (∑ k ∈ range (n + 1), g k • w k) = g n • A n - ∑ k ∈ range n, V k := by
    simpa only [A, V, Nat.add_sub_cancel] using Finset.sum_range_by_parts g w (n + 1)
  change ‖∑ k ∈ range (n + 1), g k • w k‖ ≤ _
  rw [hAbel]
  calc
    _ ≤ ‖g n • A n‖ + ‖∑ k ∈ range n, V k‖ := norm_sub_le _ _
    _ ≤ ‖g n • A n‖ + ∑ k ∈ range n, ‖V k‖ := add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ B + ∑ _k ∈ range n, (2 * Real.pi * |β|) * B := by
      apply add_le_add
      · rw [norm_smul, show ‖g n‖ = 1 from phase_norm _, one_mul]
        exact hPrefix n le_rfl
      · apply sum_le_sum
        intro k hk
        rw [show ‖V k‖ = ‖g (k + 1) - g k‖ * ‖A k‖ from norm_smul _ _]
        exact mul_le_mul (phase_step_bound k β)
          (hPrefix k (Nat.le_of_lt (mem_range.mp hk))) (norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

private theorem piLp_sum_apply {ι : Type*} (w : ℕ → PiLp 2 (fun _ : ι => ℂ))
    (N : ℕ) (a : ι) : (∑ k ∈ range N, w k) a = ∑ k ∈ range N, w k a := by
  let e : PiLp 2 (fun _ : ι => ℂ) →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : ι => ℂ) a
  change e (∑ k ∈ range N, w k) = ∑ k ∈ range N, e (w k)
  exact map_sum e _ _

/-- A uniform mean square for the unmodulated initial intervals, from the same
twisted-prime estimate used in `GoldbachGRHAnalytic.per_denominator_energy`. -/
theorem shortArc_prime_prefix_square (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q], 2 ≤ n → q ≤ n → ∀ m ≤ n,
      (∑ a : ZMod q, ‖∑ k ∈ range (m + 1), GoldbachGRHAnalytic.errorCoeff a k‖ ^ 2) ≤
        C * (q : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hprime⟩ := GoldbachGRHPrimeError.twisted_prime_interval hGRH
  refine ⟨C ^ 2 + 1, by positivity, ?_⟩
  intro n q hq hn hqn m hm
  let L := 1 + Real.log (n : ℝ)
  let B := C * Real.sqrt (n : ℝ) * L ^ 2
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlog₀ := Real.log_nonneg hn₁
  have hlogq₀ := Real.log_nonneg hq₁
  have hlogq : Real.log (q : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (zero_lt_one.trans_le hq₁) (by exact_mod_cast hqn)
  have hL₁ : 1 ≤ L := by dsimp [L]; linarith
  have hlog_le : Real.log (n : ℝ) ≤ L := by dsimp [L]; linarith
  have hI : range (m + 1) = Icc 0 m := by
    ext k
    simp only [mem_range, mem_Icc, Nat.zero_le, true_and]
    omega
  rw [hI]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hwindow := GoldbachGRHWindow.sum_additive_window_error_sq_le (q := q)
    (Icc 0 m) GoldbachGRHWindow.primeLog B (Real.log (q : ℝ)) hB hlogq₀
    (fun χ => (hprime q χ n 0 m hn hqn hm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlog_le 2) (by positivity)))
    (GoldbachGRHWindow.primeLog_nonunit_mass_le (q := q) (Icc 0 m))
  have hBSq : B ^ 2 = C ^ 2 * (n : ℝ) * L ^ 4 := by
    dsimp only [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hQSq : (Real.log (q : ℝ)) ^ 2 ≤ (n : ℝ) * L ^ 4 := calc
    _ ≤ L ^ 2 := pow_le_pow_left₀ hlogq₀ (hlogq.trans hlog_le) _
    _ ≤ L ^ 4 := pow_le_pow_right₀ hL₁ (by decide)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hn₁ (pow_nonneg (zero_le_one.trans hL₁) 4)
  calc
    _ ≤ (q : ℝ) * (B ^ 2 + (Real.log (q : ℝ)) ^ 2) := hwindow
    _ ≤ (q : ℝ) * (C ^ 2 * (n : ℝ) * L ^ 4 + (n : ℝ) * L ^ 4) := by
      rw [hBSq]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hQSq _) (Nat.cast_nonneg q)
    _ = _ := by ring

/-- Abel summation in a finite Euclidean space converts prefix mean squares
to a pointwise mean square for the modulated additive residuals. -/
theorem shortArc_residue_pointwise_sq {q n : ℕ} [NeZero q] {U : ℝ} (hU : 0 ≤ U)
    (hPrefix : ∀ m ≤ n,
      (∑ a : ZMod q, ‖∑ k ∈ range (m + 1), GoldbachGRHAnalytic.errorCoeff a k‖ ^ 2) ≤ U)
    (β : ℝ) (hβ : (n : ℝ) * |β| ≤ 1) :
    (∑ a : ZMod q, ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
      U * (1 + 2 * Real.pi) ^ 2 := by
  let w (k : ℕ) : PiLp 2 (fun _ : ZMod q => ℂ) := WithLp.toLp 2 (fun a => GoldbachGRHAnalytic.errorCoeff a k)
  have hV (m : ℕ) (hm : m ≤ n) : ‖∑ k ∈ range (m + 1), w k‖ ≤ Real.sqrt U := by
    apply Real.le_sqrt_of_sq_le
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [piLp_sum_apply, w]
    exact hPrefix m hm
  have hNorm := vector_phase_twist_le w n β hV
  have hBound : ‖∑ k ∈ range (n + 1), phase ((k : ℝ) * β) • w k‖ ≤
      Real.sqrt U * (1 + 2 * Real.pi) := by
    apply hNorm.trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg U)
    have hn := mul_le_mul_of_nonneg_left hβ (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [show 2 * Real.pi * (n : ℝ) * |β| = (2 * Real.pi) * ((n : ℝ) * |β|) by ring, hn]
  have hPower := pow_le_pow_left₀ (norm_nonneg _) hBound 2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hU] at hPower
  simpa only [GoldbachWindow.poly, piLp_sum_apply, PiLp.smul_apply, w, PiLp.toLp_apply,
    smul_eq_mul, mul_comm (phase _)] using hPower

/-- The raw official residue estimate also holds for windows narrower than `1/n`.
The upper bound is linear in the arc radius. -/
theorem shortArc_prime_residue_energy (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q], 2 ≤ n → q ≤ n → ∀ r : ℝ,
      0 ≤ r → (n : ℝ) * r ≤ 1 →
      (∑ a : ZMod q, ∫ β in (-r)..r,
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
        C * r * (q : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hPrefix⟩ := shortArc_prime_prefix_square hGRH
  refine ⟨2 * (1 + 2 * Real.pi) ^ 2 * C, by positivity, ?_⟩
  intro n q hq hn hqn r hr hnr
  let U := C * (q : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4
  let f (a : ZMod q) (β : ℝ) :=
    ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hContinuous (a : ZMod q) : Continuous (f a) := by
    unfold f GoldbachWindow.poly GoldbachFourthMoment.phase
    fun_prop
  have hcont : Continuous (fun β => ∑ a : ZMod q, f a β) :=
    continuous_finsetSum _ fun a _ => hContinuous a
  have hPoint (β : ℝ) (hβ : β ∈ Set.Icc (-r) r) :
      (∑ a : ZMod q, f a β) ≤ U * (1 + 2 * Real.pi) ^ 2 := by
    have hAbs : |β| ≤ r := abs_le.mpr hβ
    apply shortArc_residue_pointwise_sq hU (hPrefix n q hn hqn) β
    exact (mul_le_mul_of_nonneg_left hAbs (Nat.cast_nonneg n)).trans hnr
  have hOrder : -r ≤ r := by linarith
  change (∑ a : ZMod q, ∫ β in (-r)..r, f a β) ≤ _
  rw [← intervalIntegral.integral_finsetSum (fun a _ => (hContinuous a).intervalIntegrable _ _)]
  calc
    _ ≤ ∫ _ in (-r)..r, U * (1 + 2 * Real.pi) ^ 2 :=
      intervalIntegral.integral_mono_on hOrder (hcont.intervalIntegrable _ _) intervalIntegrable_const hPoint
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [U]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shortArc_prime_residue_energy
