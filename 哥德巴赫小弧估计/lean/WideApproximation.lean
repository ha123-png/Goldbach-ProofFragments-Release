import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Goldbach.PrivateResearch

/-- Dirichlet approximation with a reduced numerator in the closed unit interval.
The endpoint argument follows `GoldbachResonantMajorArc.farModelArc_exists` in
`Conjectures.Cuts.Taske09c851025b79efb44eed763` (commit `2275855ea`). -/
theorem reduced_dirichlet_on_unit {M : ℕ} (hM : 0 < M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ M ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ 1 / (((M : ℝ) + 1) * q) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le t hM
  have hq : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Rat.cast_def] at hr
  have hClose : |t * r.den - r.num| < 1 := by
    have h := mul_le_mul_of_nonneg_right hr hq.le
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, sub_mul,
      div_mul_cancel₀ _ hq.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith only [hq, hMR, mul_pos hq hMR]
  obtain ⟨hl, hu⟩ := abs_lt.mp hClose
  have ht₀ : 0 ≤ t * r.den := mul_nonneg ht.1 hq.le
  have ht₁ : t * (r.den : ℝ) ≤ r.den := by
    simpa using mul_le_mul_of_nonneg_right ht.2 hq.le
  have hNum0 : (-1 : ℤ) < r.num := by exact_mod_cast (show (-1 : ℝ) < r.num by linarith)
  have hNum1 : r.num < (r.den : ℤ) + 1 := by
    exact_mod_cast (show (r.num : ℝ) < r.den + 1 by linarith)
  have hNumInt : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (by omega)
  have hNumReal : (r.num.natAbs : ℝ) = r.num := calc
    _ = ((r.num.natAbs : ℤ) : ℝ) := by simp
    _ = _ := congrArg (fun i : ℤ => (i : ℝ)) hNumInt
  have hNumLe : r.num.natAbs ≤ r.den := by
    exact_mod_cast (show (r.num.natAbs : ℤ) ≤ r.den by omega)
  exact ⟨r.den, r.num.natAbs, r.pos, hden, hNumLe, r.reduced, by simpa [hNumReal] using hr⟩

/-- Outside the arcs with denominator and radius parameter `W`, a Dirichlet
approximation with parameter `n / W` has a denominator strictly above `W`. -/
theorem reduced_dirichlet_outside_wide {n W : ℕ} (hW : 0 < W) (hWn : W ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hout : ∀ q a : ℕ, 0 < q → q ≤ W → a ≤ q → a.Coprime q →
      (W : ℝ) / ((q : ℝ) * n) < |t - (a : ℝ) / q|) :
    ∃ q a : ℕ, W < q ∧ q ≤ n / W ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  let M := n / W
  have hM : 0 < M := Nat.div_pos hWn hW
  obtain ⟨q, a, hq, hqM, ha, hcop, happ⟩ := reduced_dirichlet_on_unit hM ht
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (hW.trans_le hWn)
  have hquot : n < (M + 1) * W := by
    by_contra! h
    exact Nat.not_succ_le_self M ((Nat.le_div_iff_mul_le hW).mpr h)
  have hquotR : (n : ℝ) < ((M : ℝ) + 1) * W := by exact_mod_cast hquot
  have hwidth : 1 / (((M : ℝ) + 1) * q) < (W : ℝ) / ((q : ℝ) * n) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith only [mul_lt_mul_of_pos_right hquotR hqR]
  have hqW : W < q := by
    by_contra! hqW
    exact (not_lt_of_ge (happ.trans hwidth.le)) (hout q a hq hqW ha hcop)
  have hqMR : (q : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hqM.trans (Nat.le_succ M)
  refine ⟨q, a, hqW, hqM, ha, hcop, happ.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hqMR hqR.le

/-- The bounds use the wide exterior radius in the original statement.
The numerator and coprimality are in the form used by `MangoldtDecay.vino_ell`. -/
theorem wide_approximation {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hout : ∀ q a : ℕ, 0 < q → q ≤ ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ →
      a ≤ q → a.Coprime q →
      (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℕ) / ((q : ℝ) * n) < |t - (a : ℝ) / q|) :
    ∃ q : ℕ, ∃ a : ℤ, 0 < q ∧ q ≤ n ∧ (n : ℝ) ^ (2 / 5 : ℝ) < q ∧
      (q : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 5 : ℝ) ∧ Nat.Coprime a.natAbs q ∧
      |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  let W := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : 0 < (n : ℝ) ^ (2 / 5 : ℝ) := by positivity
  have hW : 0 < W := Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
  have hWn : W ≤ n := by
    refine Nat.floor_le_of_le ?_
    exact Real.rpow_le_self_of_one_le hnR (by norm_num)
  have hWplus : (n : ℝ) ^ (2 / 5 : ℝ) < (W : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨q, a, hqW, hqM, ha, hcop, happ⟩ := reduced_dirichlet_outside_wide hW hWn ht hout
  have hqlo : (n : ℝ) ^ (2 / 5 : ℝ) < q :=
    hWplus.trans_le (by exact_mod_cast (show W + 1 ≤ q from hqW))
  have hWone : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hWlower : (n : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * (W : ℝ) := by linarith
  have hqM' : (q : ℝ) ≤ (n : ℝ) / W := (Nat.cast_le.mpr hqM).trans (Nat.cast_div_le)
  have hnpos : (0 : ℝ) < n := by positivity
  have hratio : (n : ℝ) / (n : ℝ) ^ (2 / 5 : ℝ) = (n : ℝ) ^ (3 / 5 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (2 / 5 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hnpos]; norm_num
  have hqup : (q : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 5 : ℝ) := by
    calc
      (q : ℝ) ≤ (n : ℝ) / W := hqM'
      _ ≤ (n : ℝ) / ((n : ℝ) ^ (2 / 5 : ℝ) / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith only [hWlower]
      _ = 2 * (n : ℝ) ^ (3 / 5 : ℝ) := by
        rw [div_div_eq_mul_div, mul_comm (n : ℝ) 2, mul_div_assoc, hratio]
  exact ⟨q, (a : ℤ), hW.trans hqW, hqM.trans (Nat.div_le_self _ _), hqlo, hqup,
    by simpa using hcop, by simpa using happ⟩

/-- A weaker exponent window convenient for the Vinogradov kernel estimate. -/
theorem wide_approximation_quarter {n : ℕ} (hn : 256 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hout : ∀ q a : ℕ, 0 < q → q ≤ ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ →
      a ≤ q → a.Coprime q →
      (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℕ) / ((q : ℝ) * n) < |t - (a : ℝ) / q|) :
    ∃ q : ℕ, ∃ a : ℤ, 0 < q ∧ q ≤ n ∧ (n : ℝ) ^ (1 / 4 : ℝ) < q ∧
      (q : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) ∧ Nat.Coprime a.natAbs q ∧
      |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨q, a, hq, hqn, hqlo, hqup, hcop, happ⟩ := wide_approximation hn1 ht hout
  have htwo : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 20 : ℝ) := by
    calc
      2 = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (2 : ℝ) ^ ((8 : ℝ) * (3 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (256 : ℝ) ^ (3 / 20 : ℝ) := by
        have hcast : (8 : ℝ) = ((8 : ℕ) : ℝ) := by norm_num
        rw [Real.rpow_mul (by norm_num), hcast, Real.rpow_natCast]
        norm_num
      _ ≤ (n : ℝ) ^ (3 / 20 : ℝ) := Real.rpow_le_rpow (by norm_num) hn256 (by norm_num)
  refine ⟨q, a, hq, hqn, (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)).trans_lt hqlo,
    hqup.trans ?_, hcop, happ⟩
  calc
    _ ≤ (n : ℝ) ^ (3 / 20 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

end Goldbach.PrivateResearch
