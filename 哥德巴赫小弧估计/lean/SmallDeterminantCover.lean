import UnconditionalSmallDenominatorTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

open GoldbachGRHArcs

/-- The determinant between the two centers, together with the standard
arc radius, fits inside the small denominator outer arc of height `H`. -/
theorem mem_smallDenominatorTail_of_small_determinant
    {n Q H W q a s b : ℕ} {t : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hs : 1 ≤ s) (hsQ : s ≤ Q) (hb : b ≤ s) (hcop : b.Coprime s)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hArc : |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n))
    (hHeight : ((n : ℝ) * |(s : ℝ) * a - (b : ℝ) * q| + (s : ℝ) * Real.sqrt n) / q ≤ H)
    (hOut : t ∉ cap n W W) :
    t ∈ smallDenominatorTail n Q H W := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  let r : ℝ := Real.sqrt n
  have hr : 0 < r := Real.sqrt_pos.mpr hnR
  have hrSq : r * r = (n : ℝ) := Real.mul_self_sqrt hnR.le
  let d : ℝ := |(s : ℝ) * a - (b : ℝ) * q|
  have hCenter : (a : ℝ) / q - (b : ℝ) / s =
      ((s : ℝ) * a - (b : ℝ) * q) / ((s : ℝ) * q) := by
    field_simp [hsR.ne', hqR.ne']
  have hDist : |(a : ℝ) / q - (b : ℝ) / s| = d / ((s : ℝ) * q) := by
    rw [hCenter, abs_div, abs_of_pos (mul_pos hsR hqR)]
  have hScale : 1 / ((q : ℝ) * r) + d / ((s : ℝ) * q) =
      (((n : ℝ) * d + (s : ℝ) * r) / q) / ((s : ℝ) * n) := by
    rw [← hrSq]
    field_simp [hsR.ne', hqR.ne', hr.ne']
    ring
  have hNear : t ∈ arc n H (s, b) := by
    change |t - (b : ℝ) / s| ≤ (H : ℝ) / ((s : ℝ) * n)
    calc
      _ ≤ |t - (a : ℝ) / q| + |(a : ℝ) / q - (b : ℝ) / s| := abs_sub_le _ _ _
      _ ≤ 1 / ((q : ℝ) * r) + d / ((s : ℝ) * q) := add_le_add hArc hDist.le
      _ = (((n : ℝ) * d + (s : ℝ) * r) / q) / ((s : ℝ) * n) := hScale
      _ ≤ _ := div_le_div_of_nonneg_right hHeight (mul_nonneg hsR.le hnR.le)
  exact ⟨ht, mem_cap.mpr ⟨(s, b), mem_centers.mpr ⟨hs, hsQ, hb, hcop⟩, hNear⟩, hOut⟩

/-- One rounded height covers every near-root standard arc with the indicated
small denominator witness and determinant bound. -/
theorem mem_smallDenominatorTail_of_nearRoot_determinant_le
    {n Q W q a s b D : ℕ} {t : ℝ} (hn : 0 < n)
    (hq : Real.sqrt (n : ℝ) / 3 ≤ (q : ℝ)) (hs : 1 ≤ s) (hsQ : s ≤ Q)
    (hb : b ≤ s) (hcop : b.Coprime s) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hArc : |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n))
    (hDet : |(s : ℝ) * a - (b : ℝ) * q| ≤ (D : ℝ)) (hOut : t ∉ cap n W W) :
    t ∈ smallDenominatorTail n Q (3 * D * (n.sqrt + 1) + 3 * Q) W := by
  let r : ℝ := Real.sqrt n
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 < r := Real.sqrt_pos.mpr hnR
  have hThird : 0 < r / 3 := div_pos hr (by norm_num)
  have hqR : 0 < (q : ℝ) := hThird.trans_le hq
  have hrSq : r * r = (n : ℝ) := Real.mul_self_sqrt hnR.le
  have hrRound : r ≤ ((n.sqrt + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
  refine mem_smallDenominatorTail_of_small_determinant hn (Nat.cast_pos.mp hqR)
    hs hsQ hb hcop ht hArc ?_ hOut
  calc
    _ ≤ ((n : ℝ) * D + (s : ℝ) * r) / q := by
      exact div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hDet hnR.le) le_rfl) hqR.le
    _ ≤ ((n : ℝ) * D + (s : ℝ) * r) / (r / 3) :=
      div_le_div_of_nonneg_left (by positivity) hThird hq
    _ = 3 * (D : ℝ) * r + 3 * (s : ℝ) := by
      rw [← hrSq]
      field_simp [hr.ne'] <;> ring
    _ ≤ ((3 * D * (n.sqrt + 1) + 3 * Q : ℕ) : ℝ) := by
      push_cast
      have hRound : r ≤ (n.sqrt : ℝ) + 1 := by exact_mod_cast hrRound
      exact add_le_add (mul_le_mul_of_nonneg_left hRound (by positivity))
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsQ) (by norm_num))

/-- The rounded heights cover the inner radius and fit the widened Beaumont
radius uniformly over the indicated powers of the two cutoffs. -/
theorem eventually_smallDeterminant_height_fits_beaumont :
    ∀ᶠ n : ℕ in atTop, ∀ Q D : ℕ, 1 ≤ Q → 1 ≤ D →
      (Q : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) →
      (D : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) →
      let H := 3 * D * (n.sqrt + 1) + 3 * Q
      Q ^ 2 ≤ H ∧ (H : ℝ) / (n : ℝ) ≤ 1 / (12 * (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ)) := by
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 1125)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow.eventually_ge_atTop 108] with n hn hLarge
  change (108 : ℝ) ≤ (n : ℝ) ^ (4 / 1125 : ℝ) at hLarge
  intro Q D hQ₁ hD₁ hQ hD
  let H := 3 * D * (n.sqrt + 1) + 3 * Q
  let r : ℝ := Real.sqrt n
  let J : ℝ := 12 * (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ)
  change Q ^ 2 ≤ H ∧ (H : ℝ) / (n : ℝ) ≤ 1 / J
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hQ₀ : (0 : ℝ) < Q := zero_lt_one.trans_le (Nat.one_le_cast.mpr hQ₁)
  have hDR : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD₁
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : 1 ≤ r := by
    simpa only [r, Real.sqrt_one] using Real.sqrt_le_sqrt hn₁
  have hrLo : (n.sqrt : ℝ) ≤ r := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) hr₀).mp
    rw [show r ^ 2 = (n : ℝ) from Real.sq_sqrt hn₀.le]
    exact_mod_cast Nat.sqrt_le' n
  have hrHi : r ≤ ((n.sqrt + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
  have hrRound : ((n.sqrt + 1 : ℕ) : ℝ) ≤ 2 * r := by
    push_cast
    linarith only [hrLo, hr₁]
  have hQsq : (Q : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 500 : ℝ) := by
    calc
      _ ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
      _ = _ := by rw [pow_two, ← Real.rpow_add hn₀]; norm_num
  have hLower : (Q : ℝ) ^ 2 ≤ (H : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 500 : ℝ) := hQsq
      _ ≤ r := by
        change (n : ℝ) ^ (1 / 500 : ℝ) ≤ Real.sqrt n
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
      _ ≤ ((n.sqrt + 1 : ℕ) : ℝ) := hrHi
      _ ≤ (3 * (D : ℝ)) * ((n.sqrt + 1 : ℕ) : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hDR])
      _ ≤ (H : ℝ) := by
        dsimp only [H]
        push_cast
        exact le_add_of_nonneg_right (by positivity)
  have hQUpper : (Q : ℝ) ≤ (n : ℝ) ^ (11 / 20 : ℝ) :=
    hQ.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
  have hRadicalProduct : (n : ℝ) ^ (1 / 20 : ℝ) * r = (n : ℝ) ^ (11 / 20 : ℝ) := by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]
    norm_num
  have hUpper : (H : ℝ) ≤ 9 * (n : ℝ) ^ (11 / 20 : ℝ) := by
    calc
      (H : ℝ) = 3 * (D : ℝ) * ((n.sqrt + 1 : ℕ) : ℝ) + 3 * (Q : ℝ) := by
        simp only [H, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ 3 * (n : ℝ) ^ (1 / 20 : ℝ) * (2 * r) + 3 * (n : ℝ) ^ (11 / 20 : ℝ) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hrRound
          (Nat.cast_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hQUpper (by norm_num))
      _ = 6 * ((n : ℝ) ^ (1 / 20 : ℝ) * r) + 3 * (n : ℝ) ^ (11 / 20 : ℝ) := by ring
      _ = _ := by rw [hRadicalProduct]; ring
  have hPowerProduct : (n : ℝ) ^ (1 / 500 : ℝ) * (n : ℝ) ^ (4 / 9 : ℝ) *
      (n : ℝ) ^ (11 / 20 : ℝ) = (n : ℝ) ^ (1 - 4 / 1125 : ℝ) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    norm_num
  have hJ₀ : 0 < J := by
    dsimp only [J]
    exact mul_pos (mul_pos (by norm_num) (pow_pos hQ₀ 2)) (Real.rpow_pos_of_pos hn₀ _)
  have hProduct : J * (H : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ 12 * (n : ℝ) ^ (1 / 500 : ℝ) * (n : ℝ) ^ (4 / 9 : ℝ) *
          (9 * (n : ℝ) ^ (11 / 20 : ℝ)) := by
        dsimp only [J]
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQsq (by norm_num)) (by positivity)) hUpper
          (Nat.cast_nonneg _) (by positivity)
      _ = 108 * ((n : ℝ) ^ (1 / 500 : ℝ) * (n : ℝ) ^ (4 / 9 : ℝ) *
          (n : ℝ) ^ (11 / 20 : ℝ)) := by ring
      _ = 108 * (n : ℝ) ^ (1 - 4 / 1125 : ℝ) := by rw [hPowerProduct]
      _ ≤ (n : ℝ) ^ (4 / 1125 : ℝ) * (n : ℝ) ^ (1 - 4 / 1125 : ℝ) :=
        mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  refine ⟨by exact_mod_cast hLower, (div_le_div_iff₀ hn₀ hJ₀).mpr ?_⟩
  simpa only [one_mul, mul_comm (H : ℝ) J] using hProduct

end Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail

#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.mem_smallDenominatorTail_of_small_determinant
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.mem_smallDenominatorTail_of_nearRoot_determinant_le
#print axioms Goldbach.PrivateResearch.UnconditionalSmallDenominatorTail.eventually_smallDeterminant_height_fits_beaumont
