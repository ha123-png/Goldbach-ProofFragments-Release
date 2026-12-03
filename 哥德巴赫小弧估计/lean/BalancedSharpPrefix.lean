import Conjectures.Goldbach.MangoldtDenominatorDecay

open Finset AddCircle
open scoped BigOperators

namespace Goldbach.PrivateResearch

open MangoldtDecay GoldbachDensityCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem balanced_prefix_circle (hGRH : ∀ (Q : ℕ) [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N q : ℕ) (a : ℤ) (x : ℝ),
      256 ≤ N → 0 < q → Nat.Coprime a.natAbs q →
      |x - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2 →
      (N : ℝ)^(1 / 4 : ℝ) ≤ q → (q : ℝ) ≤ (N : ℝ)^(3 / 4 : ℝ) →
      ‖∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        (fourier (m : ℤ) (x : AddCircle (1 : ℝ)) : ℂ)‖ ≤
        K * (ell N)^2 * (N : ℝ)^(3 / 4 + η) := by
  obtain ⟨C, hC, hF⟩ := F_bound hGRH hη
  obtain ⟨T, hT, hTotient⟩ := GoldbachDensity.totient_ratio_bound hη
  refine ⟨4 * (C + 4 * 53 * T), by positivity, ?_⟩
  intro N q a x hN hq hCoprime hApprox hqLower hqUpper
  have hN1 : 1 ≤ N := by omega
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  let Y := (N : ℝ)^(3 / 4 : ℝ)
  have hY₀ : 0 ≤ Y := by positivity
  have hYN : Y ≤ (N : ℝ) := by
    unfold Y
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have hqN : q ≤ 2 * N := (Nat.cast_le.mp (hqUpper.trans hYN)).trans (by omega)
  have hYsqrt : Real.sqrt (N : ℝ) ≤ Y := by
    unfold Y
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
  have hYq : (N : ℝ) / q ≤ Y := by
    apply (div_le_iff₀ hqp).mpr
    calc
      (N : ℝ) = Y * (N : ℝ)^(1 / 4 : ℝ) := by
        unfold Y
        rw [← Real.rpow_add hNp]
        norm_num
      _ ≤ Y * q := mul_le_mul_of_nonneg_left hqLower hY₀
  have hEll : 1 ≤ ell N := ell_ge hN1
  have hEll₀ : 0 ≤ ell N := by linarith only [hEll]
  have hRows :=
    vino_ell hN1 hq hqN hCoprime hApprox
  let gSum := ∑ m ∈ Icc 1 N.sqrt, (1 / (m.totient : ℝ)) *
    ∑ b ∈ range m, g (1 / (N : ℝ)) ((x : AddCircle (1 : ℝ)) - pt m b)
  have hGS₀ : 0 ≤ gSum := by
    exact sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => (g_pos (by positivity) _).le)
  have hGS : gSum ≤ T * (N : ℝ)^η * (ell N * (53 * Y)) := by
    have hTerm : ∀ m ∈ Icc 1 N.sqrt, (1 / (m.totient : ℝ)) *
        (∑ b ∈ range m, g (1 / (N : ℝ)) ((x : AddCircle (1 : ℝ)) - pt m b)) ≤
        T * (N : ℝ)^η *
          (1 / ((m : ℝ) * (1 / (N : ℝ)) + ‖m • (x : AddCircle (1 : ℝ))‖) +
            7 * ell N) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
      have hmN : m ≤ N := hm2.trans (Nat.sqrt_le_self N)
      have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
      have hRow := row_sum m hm1 (x : AddCircle (1 : ℝ)) (δ := 1 / (N : ℝ))
        (by positivity)
      have hLocalEll : L (1 / (m : ℝ)) ≤ ell N :=
        L_ell (by positivity) (by rw [one_div_one_div]; linarith only [hmN', hNp])
      have hRatio : (m : ℝ) / (m.totient : ℝ) ≤ T * (N : ℝ)^η := by
        exact (hTotient m hm1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmN' hη.le) hT.le)
      have hNonneg :
          0 ≤ 1 / ((m : ℝ) * (1 / (N : ℝ)) + ‖m • (x : AddCircle (1 : ℝ))‖) +
            7 * ell N := by positivity
      calc
        _ ≤ (1 / (m.totient : ℝ)) *
            (m * (1 / ((m : ℝ) * (1 / (N : ℝ)) + ‖m • (x : AddCircle (1 : ℝ))‖) +
              7 * L (1 / (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left hRow (by positivity)
        _ ≤ (1 / (m.totient : ℝ)) *
            (m * (1 / ((m : ℝ) * (1 / (N : ℝ)) + ‖m • (x : AddCircle (1 : ℝ))‖) +
              7 * ell N)) := by gcongr
        _ = ((m : ℝ) / (m.totient : ℝ)) *
            (1 / ((m : ℝ) * (1 / (N : ℝ)) + ‖m • (x : AddCircle (1 : ℝ))‖) +
              7 * ell N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hRatio hNonneg
    refine (sum_le_sum hTerm).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have hVino : 16 * (q : ℝ) + 28 * Real.sqrt (N : ℝ) + 2 * ((N : ℝ) / q) ≤ 46 * Y := by
      change (q : ℝ) ≤ Y at hqUpper
      linarith only [hqUpper, hYsqrt, hYq]
    have hMain := hRows.trans (mul_le_mul_of_nonneg_left hVino hEll₀)
    have hCount : (N.sqrt : ℝ) ≤ Y :=
      Real.nat_sqrt_le_real_sqrt.trans hYsqrt
    have hRest := mul_le_mul_of_nonneg_right hCount
      (show 0 ≤ 7 * ell N from mul_nonneg (by norm_num) hEll₀)
    linarith only [hMain, hRest]
  have hSharp := S_bound (by omega : 0 < N) (x : AddCircle (1 : ℝ))
    (E := C * (N : ℝ)^(3 / 4 + η)) (hF N hN)
  refine hSharp.trans ?_
  have hL := L_ell (N := N) (δ := 1 / (N : ℝ)) (by positivity)
    (by rw [one_div_one_div]; linarith only [hNp])
  have hYexact : Y * (N : ℝ)^η = (N : ℝ)^(3 / 4 + η) := by
    unfold Y
    rw [← Real.rpow_add hNp]
  have hInner : C * (N : ℝ)^(3 / 4 + η) + 4 * gSum ≤
      ell N * ((C + 4 * 53 * T) * (N : ℝ)^(3 / 4 + η)) := by
    calc
      _ ≤ ell N * (C * (N : ℝ)^(3 / 4 + η)) +
          4 * (T * (N : ℝ)^η * (ell N * (53 * Y))) := by
        exact add_le_add (le_mul_of_one_le_left (by positivity) hEll)
          (mul_le_mul_of_nonneg_left hGS (by norm_num))
      _ = _ := by rw [← hYexact]; ring
  change 4 * L (1 / (N : ℝ)) * (C * (N : ℝ)^(3 / 4 + η) + 4 * gSum) ≤ _
  calc
    _ ≤ 4 * ell N * (ell N * ((C + 4 * 53 * T) * (N : ℝ)^(3 / 4 + η))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hInner
        (add_nonneg (by positivity) (mul_nonneg (by norm_num) hGS₀))
        (by positivity)
    _ = _ := by ring

/-- A reduced approximation of scale between the quarter and three-quarter powers
of the cutoff bounds the sharp von Mangoldt prefix by the three-quarter power. -/
theorem balanced_sharp_prefix {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N q : ℕ) (a : ℤ) (x : ℝ),
      N₀ ≤ N → 0 < q → Nat.Coprime a.natAbs q →
      |x - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2 →
      (N : ℝ)^(1 / 4 : ℝ) ≤ q → (q : ℝ) ≤ (N : ℝ)^(3 / 4 : ℝ) →
      ‖∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ≤
        (N : ℝ)^(3 / 4 + ε) := by
  let η := ε / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K, _, hBound⟩ := balanced_prefix_circle LFunction_eq_zero_re hη
  obtain ⟨M, hM⟩ := ell_small (K := K) hη
  refine ⟨max M 256, ?_⟩
  intro N q a x hN hq hCoprime hApprox hqLower hqUpper
  have hN256 : 256 ≤ N := (le_max_right M 256).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := hBound N q a x hN256 hq hCoprime hApprox hqLower hqUpper
  have hWeight := hM N ((le_max_left M 256).trans hN)
  have hEq :
      (∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) =
      (∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        (fourier (m : ℤ) (x : AddCircle (1 : ℝ)) : ℂ)) := by
    apply sum_congr rfl
    intro m _
    rw [fourier_coe_apply]
    congr 2
    push_cast <;> ring
  rw [hEq]
  calc
    _ ≤ K * (ell N)^2 * (N : ℝ)^(3 / 4 + η) := h
    _ ≤ (N : ℝ)^η * (N : ℝ)^(3 / 4 + η) :=
      mul_le_mul_of_nonneg_right hWeight (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hNp]
      congr 1
      unfold η
      ring

end Goldbach.PrivateResearch
