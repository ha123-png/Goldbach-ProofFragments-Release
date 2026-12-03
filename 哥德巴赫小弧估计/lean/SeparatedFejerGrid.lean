import DyadicReturnRemainder
import NearRootFejerSeparation
import BandDensityScale

open Filter

namespace Goldbach.PrivateResearch

/-- A test on the integer grid numerator, independent of the choice of a peak witness. -/
def SeparatedPacketGridPoint (n j : ℕ) : Prop :=
  ∀ d ∈ dyadicStepSet (dyadicStepLength n), ∀ b : ℤ,
    (packetFejerMesh n : ℝ) / (16 * (dyadicStepArcHeight n : ℝ)) <
      |(d : ℝ) * (j : ℝ) - (b : ℝ) * (packetFejerMesh n : ℝ)|

theorem eventually_dyadicStep_grid_resolution :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ dyadicStepSet (dyadicStepLength n),
      16 * (dyadicStepArcHeight n : ℝ) * d ≤ packetFejerMesh n := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_dyadicStep_window_bounds,
    eventually_logScale_le_rpow (ε := 1/1000) (a := 1/2) (by norm_num) (by norm_num)]
    with n hn hStep hLog d hd
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : (dyadicStepLength n : ℝ) ≤ 1 + Real.log n := by
    have h₁ := (packet_length_log_bounds hn).1
    have h₂ := Real.log_two_gt_d9
    change 2 * (dyadicStepLength n : ℝ) * Real.log 2 ≤ Real.log n at h₁
    nlinarith only [h₁, mul_nonneg (Nat.cast_nonneg (dyadicStepLength n))
      (show 0 ≤ Real.log 2 - 1/2 by linarith only [h₂])]
  have hH : (dyadicStepArcHeight n : ℝ) ≤ 2 * (dyadicStepLength n : ℝ)^10 := by
    exact_mod_cast (dyadicStepArcHeight_bounds n).2.2
  have hr := pow_le_pow_left₀ (Nat.cast_nonneg (dyadicStepLength n)) (hk.trans hLog) 10
  have h16 : 16 * (dyadicStepArcHeight n : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le] at hr
    norm_num at hr
    nlinarith only [hr,hH, Real.rpow_nonneg hx.le (1/100 : ℝ)]
  calc
    _ ≤ (n : ℝ)^(1/100 : ℝ) * Real.sqrt n :=
      mul_le_mul h16 (hStep d hd).1 (Nat.cast_nonneg d) (Real.rpow_nonneg hx.le _)
    _ = (n : ℝ)^(51/100 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
    _ ≤ _ := (rpow_lt_packetFejerMesh n).le

theorem eventually_grid_separated_of_nonreturn_witness :
    ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ) (t : ℝ) (z : ℤ),
      t ∉ dyadicReturnSet (dyadicStepLength n) (dyadicStepArcHeight n) →
      |t - ((j : ℝ) / (packetFejerMesh n : ℝ) + (z : ℝ))| ≤ 1 / (packetFejerMesh n : ℝ) →
      SeparatedPacketGridPoint n j := by
  filter_upwards [eventually_dyadicStep_grid_resolution] with n hRes j t z hut hNear d hd b
  let M : ℝ := packetFejerMesh n
  let H : ℝ := dyadicStepArcHeight n
  have hM : 0 < M := Nat.cast_pos.mpr (packetFejerMesh_pos n)
  have hH : 0 < H := Nat.cast_pos.mpr (dyadicStepArcHeight_bounds n).1
  have hDM : (d : ℝ) / M ≤ 1 / (16*H) := by
    apply (div_le_div_iff₀ hM (by positivity)).mpr
    linarith only [hRes d hd]
  have hOriginal : 1 / (8*H) < |(d : ℝ)*t - ((b + (d : ℤ)*z : ℤ) : ℝ)| := by
    exact lt_of_not_ge (fun h => hut (mem_dyadicReturnSet_iff.mpr ⟨d,hd,b+(d:ℤ)*z,h⟩))
  have hSmall : |(d:ℝ) * (t-((j:ℝ)/M+(z:ℝ)))| ≤ 1/(16*H) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa only [mul_one_div] using
      (mul_le_mul_of_nonneg_left hNear (Nat.cast_nonneg d)).trans (by
        change (d:ℝ) * (1/M) ≤ _
        simpa only [mul_one_div] using hDM)
  have hTri : |(d:ℝ)*t - ((b+(d:ℤ)*z : ℤ):ℝ)| ≤
      |(d:ℝ) * (t-((j:ℝ)/M+(z:ℝ)))| + |(d:ℝ)*((j:ℝ)/M)-(b:ℝ)| := by
    convert abs_add_le ((d:ℝ)*(t-((j:ℝ)/M+(z:ℝ)))) ((d:ℝ)*((j:ℝ)/M)-(b:ℝ)) using 2 <;>
      push_cast <;> ring
  have hRat : 1/(16*H) < |(d:ℝ)*((j:ℝ)/M)-(b:ℝ)| := by
    have he : 1/(8*H) = 1/(16*H) + 1/(16*H) := by field_simp; ring
    linarith only [hOriginal,hTri,hSmall,he]
  change M/(16*H) < |(d:ℝ)*(j:ℝ) - (b:ℝ)*M|
  have he : ((d:ℝ)*((j:ℝ)/M)-(b:ℝ))*M = (d:ℝ)*(j:ℝ) - (b:ℝ)*M := by field_simp
  rw [← he, abs_mul, abs_of_pos hM]
  simpa only [div_mul_eq_mul_div,one_mul] using (mul_lt_mul_of_pos_right hRat hM)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_grid_separated_of_nonreturn_witness
