import GridLiEnvelope
import GridLiAffine

namespace MertensPiPsi

open Real

def gridLiAffineModel (a b A B h : ℕ) (s : ℚ) : ℚ × ℚ :=
  let invLog : ℚ := (gridLogScale : ℚ) / gridLogLower a
  ((gridLiUpper a : ℚ) - gridAllowanceLower a b + ((A : ℚ) - a) * invLog - s * A,
    (invLog - s) * ((B : ℚ) - A) / h)

def gridLiAffineCodes (a b A B h : ℕ) (s : ℚ) : ℤ × ℤ :=
  let model := gridLiAffineModel a b A B h s
  ceilAffine256 model.1 model.2

def gridLiAffineShiftedCodes (a b A B h : ℕ) (s error : ℚ) : ℤ × ℤ :=
  let model := gridLiAffineModel a b A B h s
  ceilAffine256 (model.1 + error) model.2

theorem gridLiAffineModel_bound (a b A B h i n : ℕ) (s : ℚ)
    (ha : gridLiStart ≤ a) (han : a ≤ n) (hnb : n ≤ b) (hb : b ≤ gridLiEnd)
    (hs : s * (gridLogLower a : ℚ) ≤ (gridLogScale : ℚ))
    (hchord : (n : ℝ) ≤ (A : ℝ) + (i : ℝ) * ((B : ℝ) - A) / h) :
    li standardOffset n - gridAllowance n / log n - (s : ℝ) * n ≤
      ((gridLiAffineModel a b A B h s).1 : ℝ) +
        (i : ℝ) * ((gridLiAffineModel a b A B h s).2 : ℝ) := by
  let L : ℝ := (gridLogLower a : ℝ) / gridLogScale
  let model := gridLiAffineModel a b A B h s
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ((by decide : 2 ≤ gridLiStart).trans ha)
  have hna : (a : ℝ) ≤ n := by exact_mod_cast han
  have hnbR : (n : ℝ) ≤ b := by exact_mod_cast hnb
  have hab := han.trans hnb
  have ha' := hab.trans hb
  have hlo := grid_log_bounds a ha ha'
  have hL : L ≤ log a := hlo.1
  have hL' : log (a : ℝ) - L ≤ 20e-9 := (sub_le_sub_right hlo.2.1 _).trans hlo.2.2
  have haR : (100000000000 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog : (25 : ℝ) ≤ log a := ((by norm_num : (25 : ℝ) ≤ 25.3284360229).trans grid_anchor_log.1).trans
    (log_le_log (by norm_num) haR)
  have hL0 : 0 < L := by linarith only [hlog, hL']
  have hQ : (0 : ℝ) < gridLogScale := by norm_num [gridLogScale]
  have hLEnc : 0 < (gridLogLower a : ℝ) := (div_pos_iff_of_pos_right hQ).mp hL0
  have hinv : (gridLogScale : ℝ) / gridLogLower a = 1 / L := by
    dsimp only [L]
    rw [div_div_eq_mul_div, one_mul]
  have hsR : (s : ℝ) ≤ 1 / L := by
    rw [← hinv]
    exact (le_div_iff₀ hLEnc).mpr (by exact_mod_cast hs)
  have hK := (grid_allowance_bounds a b ha hab hb).1
  have hapos : 0 ≤ gridAllowance a := by
    unfold gridAllowance
    linarith only [haR, sqrt_nonneg (a : ℝ)]
  have hnum : gridAllowance a ≤ gridAllowance n := by
    unfold gridAllowance
    have h1 := mul_le_mul_of_nonneg_left hna (by norm_num : (0 : ℝ) ≤ 2964e-9)
    have h2 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hna) (by norm_num : (0 : ℝ) ≤ 1.648)
    exact sub_le_sub_right (add_le_add h1 h2) _
  have hlogn : 0 < log (n : ℝ) := log_pos (by linarith only [ha2, hna])
  have hlogb := log_le_log (by linarith only [ha2, hna] : (0 : ℝ) < n) hnbR
  have hK' : (gridAllowanceLower a b : ℝ) ≤ gridAllowance n / log n :=
    hK.trans ((div_le_div_of_nonneg_left hapos hlogn hlogb).trans (div_le_div_of_nonneg_right hnum hlogn.le))
  have ht := li_allowance_affine ha2 hna hL0 hL (grid_li_bounds a ha ha').1 hK' hsR hchord
  have he : (model.1 : ℝ) + (i : ℝ) * (model.2 : ℝ) =
      (gridLiUpper a : ℝ) - gridAllowanceLower a b + ((A : ℝ) - a) / L - (s : ℝ) * A +
        (i : ℝ) * ((1 / L - (s : ℝ)) * ((B : ℝ) - A) / h) := by
    dsimp only [model, gridLiAffineModel]
    push_cast
    rw [show (1000000000000000 : ℝ) / gridLogLower a = 1 / L from hinv, mul_one_div]
  rw [← he] at ht
  exact ht

theorem gridLiAffine_bound (a b A B h i n : ℕ) (s : ℚ)
    (ha : gridLiStart ≤ a) (han : a ≤ n) (hnb : n ≤ b) (hb : b ≤ gridLiEnd)
    (hs : s * (gridLogLower a : ℚ) ≤ (gridLogScale : ℚ))
    (hchord : (n : ℝ) ≤ (A : ℝ) + (i : ℝ) * ((B : ℝ) - A) / h) :
    li standardOffset n - gridAllowance n / log n - (s : ℝ) * n ≤
      (((gridLiAffineCodes a b A B h s).1 : ℝ) +
        (i : ℝ) * ((gridLiAffineCodes a b A B h s).2 : ℝ)) / 256 :=
  (gridLiAffineModel_bound a b A B h i n s ha han hnb hb hs hchord).trans
    (ceilAffine256_bounds (gridLiAffineModel a b A B h s).1 (gridLiAffineModel a b A B h s).2 i).1

theorem gridLiAffineShifted_bound (a b A B h i n : ℕ) (s error : ℚ)
    (ha : gridLiStart ≤ a) (han : a ≤ n) (hnb : n ≤ b) (hb : b ≤ gridLiEnd)
    (hs : s * (gridLogLower a : ℚ) ≤ (gridLogScale : ℚ))
    (hchord : (n : ℝ) ≤ (A : ℝ) + (i : ℝ) * ((B : ℝ) - A) / h) :
    li standardOffset n - gridAllowance n / log n - (s : ℝ) * n + (error : ℝ) ≤
      (((gridLiAffineShiftedCodes a b A B h s error).1 : ℝ) +
        (i : ℝ) * ((gridLiAffineShiftedCodes a b A B h s error).2 : ℝ)) / 256 := by
  let model := gridLiAffineModel a b A B h s
  have ht := gridLiAffineModel_bound a b A B h i n s ha han hnb hb hs hchord
  have hc := (ceilAffine256_bounds (model.1 + error) model.2 i).1
  calc
    _ ≤ (model.1 : ℝ) + (i : ℝ) * (model.2 : ℝ) + (error : ℝ) := add_le_add ht le_rfl
    _ = (↑(model.1 + error) : ℝ) + (i : ℝ) * (model.2 : ℝ) := by push_cast; ring
    _ ≤ _ := hc

theorem highCountBound_of_gridLiAffineShifted (a b A B h i n : ℕ) (s error : ℚ) (residual : ℝ)
    (ha : gridLiStart ≤ a) (han : a ≤ n) (hnb : n ≤ b) (hb : b ≤ gridLiEnd)
    (hs : s * (gridLogLower a : ℚ) ≤ (gridLogScale : ℚ))
    (hchord : (n : ℝ) ≤ (A : ℝ) + (i : ℝ) * ((B : ℝ) - A) / h)
    (hπ : (s : ℝ) * n - (error : ℝ) + residual ≤ (Nat.primeCounting n : ℝ))
    (hcount : (((gridLiAffineShiftedCodes a b A B h s error).1 : ℝ) +
      (i : ℝ) * ((gridLiAffineShiftedCodes a b A B h s error).2 : ℝ)) ≤ 256 * residual) :
    -(2964e-9 * n + 1.648 * √(n : ℝ) - 28) ≤ discrepancy standardOffset n * log n := by
  have hres : (((gridLiAffineShiftedCodes a b A B h s error).1 : ℝ) +
      (i : ℝ) * ((gridLiAffineShiftedCodes a b A B h s error).2 : ℝ)) / 256 ≤ residual :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr (by simpa only [mul_comm] using hcount)
  have ht := (gridLiAffineShifted_bound a b A B h i n s error ha han hnb hb hs hchord).trans hres
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast ((by decide : 2 ≤ gridLiStart).trans (ha.trans han))
  have hlogn : 0 < log (n : ℝ) := log_pos (by linarith only [hn2])
  have hdiff : -gridAllowance n / log n ≤ (Nat.primeCounting n : ℝ) - li standardOffset n := by
    rw [neg_div]
    linarith only [ht, hπ]
  simpa only [gridAllowance, discrepancy, piCount, Nat.floor_natCast] using (div_le_iff₀ hlogn).mp hdiff

/-- A zero-based bucket uses its right edge in the affine threshold. The last bucket is
clipped to the high-range endpoint before computing the allowance. -/
theorem highCountBound_of_gridLiAffine_bucket
    (a A B h i n : ℕ) (x₀ R : ℝ) (s error : ℚ) (residual : ℝ)
    (ha : gridLiStart ≤ a) (han : a ≤ n) (hx₀ : 0 ≤ x₀) (hR : 1 ≤ R)
    (hA : x₀ ≤ A) (hB : x₀ * R ^ h ≤ B) (hi : i < h)
    (hupper : (n : ℝ) ≤ min (x₀ * R ^ (i + 1)) (gridLiEnd : ℝ))
    (hs : s * (gridLogLower a : ℚ) ≤ (gridLogScale : ℚ))
    (hπ : (s : ℝ) * n - (error : ℝ) + residual ≤ (Nat.primeCounting n : ℝ))
    (hcount : (((gridLiAffineShiftedCodes a (min B gridLiEnd) A B h s error).1 : ℝ) +
      ((i + 1 : ℕ) : ℝ) * ((gridLiAffineShiftedCodes a (min B gridLiEnd) A B h s error).2 : ℝ))
        ≤ 256 * residual) :
    -(2964e-9 * n + 1.648 * √(n : ℝ) - 28) ≤ discrepancy standardOffset n * log n := by
  have hi' : i + 1 ≤ h := hi
  have hright := hupper.trans (min_le_left _ _)
  have hcap := hupper.trans (min_le_right _ _)
  have hp : x₀ * R ^ (i + 1) ≤ x₀ * R ^ h :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hi') hx₀
  have hnB : n ≤ B := by exact_mod_cast hright.trans (hp.trans hB)
  have hnEnd : n ≤ gridLiEnd := by exact_mod_cast hcap
  have hpositive : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hh : 0 < h := Nat.zero_lt_of_lt hi
  have hchord := hright.trans (geometric_upper_chord hx₀ hpositive (i + 1) h hh hi' hA hB)
  exact highCountBound_of_gridLiAffineShifted a (min B gridLiEnd) A B h (i + 1) n s error
    residual ha han (le_min hnB hnEnd) (min_le_right _ _) hs hchord hπ hcount

theorem highCountBound_of_gridLiAffine (a b A B h i n : ℕ) (s : ℚ)
    (ha : gridLiStart ≤ a) (han : a ≤ n) (hnb : n ≤ b) (hb : b ≤ gridLiEnd)
    (hs : s * (gridLogLower a : ℚ) ≤ (gridLogScale : ℚ))
    (hchord : (n : ℝ) ≤ (A : ℝ) + (i : ℝ) * ((B : ℝ) - A) / h)
    (hcount : ((gridLiAffineCodes a b A B h s).1 : ℚ) +
      (i : ℚ) * ((gridLiAffineCodes a b A B h s).2 : ℚ) ≤
      256 * ((Nat.primeCounting n : ℚ) - s * (n : ℚ))) :
    -(2964e-9 * n + 1.648 * √(n : ℝ) - 28) ≤ discrepancy standardOffset n * log n := by
  have hc : (((gridLiAffineCodes a b A B h s).1 : ℝ) +
      (i : ℝ) * ((gridLiAffineCodes a b A B h s).2 : ℝ)) / 256 ≤
      (Nat.primeCounting n : ℝ) - (s : ℝ) * n := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    rw [mul_comm ((Nat.primeCounting n : ℝ) - (s : ℝ) * n) 256]
    exact_mod_cast hcount
  have ht := (gridLiAffine_bound a b A B h i n s ha han hnb hb hs hchord).trans hc
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast ((by decide : 2 ≤ gridLiStart).trans (ha.trans han))
  have hlogn : 0 < log (n : ℝ) := log_pos (by linarith only [hn2])
  have hdiff : -gridAllowance n / log n ≤ (Nat.primeCounting n : ℝ) - li standardOffset n := by
    rw [neg_div]
    linarith only [ht]
  simpa only [gridAllowance, discrepancy, piCount, Nat.floor_natCast] using (div_le_iff₀ hlogn).mp hdiff

theorem highCountBound_of_gridLiAffine_int (a b A B h i n : ℕ) (sn : ℤ) (sd : ℕ) (hsd : 0 < sd)
    (ha : gridLiStart ≤ a) (han : a ≤ n) (hnb : n ≤ b) (hb : b ≤ gridLiEnd)
    (hs : sn * (gridLogLower a : ℤ) ≤ (gridLogScale : ℤ) * sd)
    (hchord : (n : ℝ) ≤ (A : ℝ) + (i : ℝ) * ((B : ℝ) - A) / h)
    (hcount : (((gridLiAffineCodes a b A B h ((sn : ℚ) / sd)).1 : ℤ) +
        (i : ℤ) * (gridLiAffineCodes a b A B h ((sn : ℚ) / sd)).2) * sd ≤
      256 * ((Nat.primeCounting n : ℤ) * sd - sn * (n : ℤ))) :
    -(2964e-9 * n + 1.648 * √(n : ℝ) - 28) ≤ discrepancy standardOffset n * log n := by
  let s : ℚ := (sn : ℚ) / sd
  let codes := gridLiAffineCodes a b A B h s
  have hd : (0 : ℚ) < sd := by exact_mod_cast hsd
  have hsQ : s * (gridLogLower a : ℚ) ≤ (gridLogScale : ℚ) := by
    dsimp only [s]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).mpr (by exact_mod_cast hs)
  have hProd : ((Nat.primeCounting n : ℚ) - s * (n : ℚ)) * sd =
      (Nat.primeCounting n : ℚ) * sd - (sn : ℚ) * (n : ℚ) := by
    dsimp only [s]
    field_simp [hd.ne']
  have hQ : (codes.1 : ℚ) + (i : ℚ) * (codes.2 : ℚ) ≤
      256 * ((Nat.primeCounting n : ℚ) - s * (n : ℚ)) := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [mul_assoc (256 : ℚ) _ (sd : ℚ), hProd]
    dsimp only [codes, s]
    exact_mod_cast hcount
  exact highCountBound_of_gridLiAffine a b A B h i n s ha han hnb hb hsQ hchord hQ

private abbrev testSlope : ℚ := 48 * 337605982925523258 / (210 * 2 ^ (64 : ℕ))
private abbrev testError : ℚ := 117501 / 35

theorem gridMacro_first :
    gridLiAffineShiftedCodes 110485487615 110512464901 110485487615 110512464901 1024 testSlope testError =
      (1041664806237, 237018) := by decide +kernel

theorem gridMacro_second :
    gridLiAffineShiftedCodes 717162635263 717337745151 717162635263 717337745151 1024 testSlope testError =
      (6224104084062, 1420524) := by decide +kernel

theorem gridMacro_aligned_first :
    gridLiAffineShiftedCodes 110466206143 110493178722 110466206144 110493178722 1024 testSlope testError =
      (1041491337561, 236978) := by decide +kernel

theorem gridMacro_aligned_second :
    gridLiAffineShiftedCodes 716996351905 717171421192 716996351906 717171421192 1024 testSlope testError =
      (6222722788585, 1420208) := by decide +kernel

end MertensPiPsi
