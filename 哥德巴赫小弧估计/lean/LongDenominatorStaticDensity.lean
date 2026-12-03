import NearRootSharpPacket

open Filter Finset

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- The degree-`n` Dirichlet tail lies in the near-root grid range. -/
theorem eventually_long_denominator_near_root :
    ∀ᶠ n : ℕ in atTop,
      let Q := (Nat.log 2 (n+2))^2
      ∀ q : ℕ, n < q*Q^2 → (n:ℝ)^(49/100:ℝ) ≤ (q:ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hNat.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num))
  have hLarge := ((tendsto_rpow_atTop (show (0:ℝ)<11/100 by norm_num)).comp hNat).eventually_ge_atTop (1296:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hLog,hLarge] with n hn hLog hLarge
  let D := Nat.log 2 (n+2)
  change (1296:ℝ) ≤ (n:ℝ)^(11/100:ℝ) at hLarge
  intro Q q hq
  have hn₁ : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnR : (0:ℝ) < n := zero_lt_one.trans_le hn₁
  have hSlow : Real.log n ≤ (n:ℝ)^(1/10:ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.log_natCast_nonneg n),
      Real.norm_of_nonneg (by positivity : 0≤(n:ℝ)^(1/10:ℝ)),one_mul] using hLog
  have hPow : (2:ℝ)^D ≤ 3*(n:ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)).trans
      (show n+2 ≤ 3*n by omega)
  have hDlog := Real.log_le_log (by positivity) hPow
  rw [Real.log_pow,Real.log_mul (by norm_num) hnR.ne'] at hDlog
  have hlog3 : Real.log 3 ≤ 2 := by
    simpa only [show (3:ℝ)-1=2 by norm_num] using Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
  have hLog2 : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hD : (D:ℝ) ≤ 6*(n:ℝ)^(1/10:ℝ) := by
    linarith only [hSlow,hDlog,hlog3,mul_le_mul_of_nonneg_left hLog2 (Nat.cast_nonneg (α:=ℝ) D),
      Real.one_le_rpow hn₁ (show (0:ℝ)≤1/10 by norm_num)]
  have hSmall : (D:ℝ)^4 ≤ (n:ℝ)^(51/100:ℝ) := calc
    _ ≤ (6*(n:ℝ)^(1/10:ℝ))^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD 4
    _ = 1296*(n:ℝ)^(2/5:ℝ) := by
      rw [mul_pow,← Real.rpow_mul_natCast hnR.le]
      norm_num
    _ ≤ (n:ℝ)^(11/100:ℝ)*(n:ℝ)^(2/5:ℝ) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num
  change n < q*(D^2)^2 at hq
  have hq' : (n:ℝ) ≤ (q:ℝ)*((D:ℝ)^2)^2 := by exact_mod_cast hq.le
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hnR (51/100:ℝ))
  calc
    (n:ℝ)^(49/100:ℝ)*(n:ℝ)^(51/100:ℝ) = n := by rw [← Real.rpow_add hnR]; norm_num
    _ ≤ (q:ℝ)*((D:ℝ)^2)^2 := hq'
    _ ≤ (q:ℝ)*(n:ℝ)^(51/100:ℝ) :=
      mul_le_mul_of_nonneg_left (by rw [← pow_mul]; exact hSmall) (Nat.cast_nonneg _)

/-- A static half-high subset of reduced residues has power-saving density at
all long denominators, even if it is further restricted by an arc exclusion. -/
theorem eventually_long_denominator_static_primitive_density_le :
    ∀ᶠ n : ℕ in atTop,
      let Q := (Nat.log 2 (n+2))^2
      ∀ q : ℕ, n < q*Q^2 → q ≤ n →
      ∀ A : Finset ℕ, A ⊆ range q →
        (∀ a ∈ A, (length n:ℝ)/2-1 < packet (length n) ((a:ℝ)/q)) →
        (A.card:ℝ)/(q.totient:ℝ) ≤ (n:ℝ)^(-(7/100):ℝ) := by
  classical
  filter_upwards [eventually_long_denominator_near_root,eventually_near_root_primitive_density_sharp]
    with n hRange hDensity
  intro Q q hq hqn A hA hHigh
  let w (t : ℝ) : ℝ := if (length n:ℝ)/2-1 < packet (length n) t then 1 else 0
  have h0 (t : ℝ) : 0 ≤ w t := by dsimp [w]; split <;> norm_num
  have h1 (t : ℝ) : w t ≤ 1 := by dsimp [w]; split <;> norm_num
  have hLow (t : ℝ) (h : packet (length n) t ≤ (length n:ℝ)/2-2) : w t ≤ 0 := by
    have h' : ¬ (length n:ℝ)/2-1 < packet (length n) t := by linarith only [h]
    simp [w,h']
  have h := hDensity q (hRange q hq) hqn A hA 0 w h0 h1 hLow
  have hCard : (∑ a ∈ A, w ((a:ℝ)/q+0)) = (A.card:ℝ) := by
    simp_rw [add_zero]
    calc
      _ = ∑ _a ∈ A, (1:ℝ) := sum_congr rfl (fun a ha => ite_eq_left (hHigh a ha))
      _ = _ := by simp
  rw [hCard] at h
  exact h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_long_denominator_static_primitive_density_le
