import DyadicOrbitErrorScale

open Filter
namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

private theorem eventually_sqrt_log_power {C ε : ℝ} (_hC : 0 ≤ C) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * Real.sqrt n * (1 + Real.log n)^k ≤ ε * n := by
  filter_upwards [eventually_logScale_power_linear (C := C^2) (sq_nonneg _)
    (ε := ε^2) (sq_pos_of_pos hε) (2*k)] with n hn
  let L := 1 + Real.log (n:ℝ)
  have hL : 0 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hx : (C*L^k)^2 ≤ (ε*Real.sqrt n)^2 := calc
    _ = C^2*L^(2*k) := by rw [mul_pow, Nat.mul_comm 2 k, pow_mul]
    _ ≤ ε^2*(n:ℝ) := hn
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hx' : C*L^k ≤ ε*Real.sqrt n := le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) hx
  calc
    _ = (C*L^k)*Real.sqrt n := by ring
    _ ≤ (ε*Real.sqrt n)*Real.sqrt n := mul_le_mul_of_nonneg_right hx' (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- At the full dyadic packet depth the reduced denominators of swept arcs
have total modulus at most 2*M*W². This makes their integrated errors o(n). -/
theorem eventually_full_orbit_sparse_scale {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let W := (frozenOrbitHeight n : ℝ)
      let M := (2^(length n+1) : ℕ)
      let P := M*frozenOrbitHeight n
      2 ≤ n ∧ P ≤ n ∧ W/(n:ℝ) ≤ 1/48 ∧ (W/(n:ℝ))*(P:ℝ) < 1 ∧
      8*C*W*(1+Real.log n)^4*(M:ℝ)*W^2 ≤ ε*(n:ℝ) := by
  filter_upwards [eventually_ge_atTop (4:ℕ),
    eventually_sqrt_log_power (C := 32) (by norm_num) (ε := 1) (by norm_num) 4,
    eventually_sqrt_log_power (C := 512) (by norm_num) (ε := 1/2) (by norm_num) 8,
    eventually_sqrt_log_power (C := 65536*C) (by positivity) hε 16,
    eventually_logScale_power_linear (C := 16) (by norm_num) (ε := 1/48) (by norm_num) 4]
    with n hn hP hGap hCost hW
  let L := 1 + Real.log (n:ℝ)
  let W := (frozenOrbitHeight n : ℝ)
  let M := ((2^(length n+1) : ℕ) : ℝ)
  have hw : W ≤ 16*L^4 := frozenOrbitHeight_le n (by omega)
  have hw0 : 0 ≤ W := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hm : M ≤ 2*Real.sqrt n := by
    have h := Real.le_sqrt_of_sq_le (packet_length_bounds hn).1
    dsimp [M]
    push_cast
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hm0 : 0 ≤ M := Nat.cast_nonneg _
  have hpn : M*W ≤ n := calc
    _ ≤ (2*Real.sqrt n)*(16*L^4) := mul_le_mul hm hw hw0 (by positivity)
    _ = 32*Real.sqrt n*L^4 := by ring
    _ ≤ _ := by simpa only [one_mul] using hP
  have hprod : W*(M*W) ≤ (1/2:ℝ)*n := calc
    _ = M*W^2 := by ring
    _ ≤ (2*Real.sqrt n)*(16*L^4)^2 := mul_le_mul hm (pow_le_pow_left₀ hw0 hw 2) (sq_nonneg _) (by positivity)
    _ = 512*Real.sqrt n*L^8 := by ring
    _ ≤ _ := hGap
  have hsum : 8*C*W*L^4*M*W^2 ≤ ε*(n:ℝ) := calc
    _ = 8*C*L^4*(M*W^3) := by ring
    _ ≤ 8*C*L^4*((2*Real.sqrt n)*(16*L^4)^3) := by gcongr
    _ = 65536*C*Real.sqrt n*L^16 := by ring
    _ ≤ _ := hCost
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨by omega, ?_, (div_le_iff₀ hn0).mpr (hw.trans hW), ?_, hsum⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact hpn
  · rw [Nat.cast_mul,div_mul_eq_mul_div, div_lt_iff₀ hn0, one_mul]
    exact hprod.trans_lt (by linarith only [hn0])

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_full_orbit_sparse_scale
