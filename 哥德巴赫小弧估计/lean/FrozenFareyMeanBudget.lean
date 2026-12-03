import PrimitivePrimePairCancellation
import FrozenPrimitiveReference
import OddFactorPrimitiveDensity

open Finset Filter MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- Either the prefix estimate applies to the modulus, or one odd factor
allows a shifted block estimate down to logarithmic scale. -/
def packetDensityModulus (n q : ℕ) : Prop :=
  (n:ℝ)^(13/50:ℝ) ≤ q ∨ ∃ b d : ℕ, q = b*d ∧ 0 < b ∧ d.Coprime 2 ∧
    (1+Real.log n)^(1000:ℝ) ≤ (d:ℝ)

theorem frozenCubePrimeLogSeries_energy_chebyshev (n : ℕ) :
    (∫ t in Set.Ioc (0:ℝ) 1, ‖frozenCubePrimeLogSeries n t‖^2) ≤
      Real.log 4 * n * Real.log n := by
  have hsub : cubeRetainedPrimes n ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hr,hp',_⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hr),hp'⟩
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [frozenCubePrimeLogSeries_eq_retained, residualPolynomial_eq_sum]
  rw [finite_polynomial_parseval]
  calc
    _ ≤ ∑ p ∈ cubeRetainedPrimes n, Real.log p * Real.log n := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpn,hprime⟩ := Nat.mem_primesLE.mp (hsub hp)
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr hprime.pos) (Nat.cast_le.mpr hpn))
        (Real.log_natCast_nonneg p)
    _ = (∑ p ∈ cubeRetainedPrimes n, Real.log p) * Real.log n := (sum_mul ..).symm
    _ ≤ Chebyshev.theta n * Real.log n := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => Real.log_natCast_nonneg p)) (Real.log_natCast_nonneg n)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)) (Real.log_natCast_nonneg n)

theorem eventually_mixed_primitive_ratio_le :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ), (∀ t ∈ D, (length n:ℝ)/2 < packet (length n) t) →
      ∀ q : ℕ, q ≤ n → packetDensityModulus n q → ∀ β : ℝ,
        primitiveSelectionRatio D q β ≤ (1+48*Real.exp 1)/(1+Real.log n)^4 := by
  classical
  filter_upwards [eventually_primitiveSelectionRatio_le,eventually_large_odd_factor_primitive_density_le,
    eventually_logScale_le_rpow (ε:=1/400000) (a:=1) (by norm_num) (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hPow hOdd hLog hn
  intro D hHalf q hqn hMod β
  let L := 1+Real.log (n:ℝ)
  have hL : 0 < L := by dsimp only [L]; linarith only [Real.log_natCast_nonneg n]
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rcases hMod with hhi | ⟨b,d,rfl,hb,hd,hlarge⟩
  · have hLpow := pow_le_pow_left₀ hL.le (by simpa only [one_mul] using hLog :
        L ≤ (n:ℝ)^(1/400000:ℝ)) 4
    rw [← Real.rpow_mul_natCast hnR.le] at hLpow
    norm_num at hLpow
    apply (hPow D hHalf q hhi (Nat.cast_le.mpr hqn) β).trans
    change (n:ℝ)^(-(1/100000):ℝ) ≤ (1+48*Real.exp 1)/L^4
    rw [Real.rpow_neg hnR.le, inv_eq_one_div]
    apply (div_le_div_of_nonneg_left zero_le_one (pow_pos hL 4) hLpow).trans
    exact div_le_div_of_nonneg_right (by linarith only [Real.exp_pos 1]) (pow_nonneg hL.le 4)
  · let w := D.indicator (fun _ : ℝ => (1:ℝ))
    let A := (range (b*d)).filter (fun a : ℕ => a.Coprime (b*d) ∧ (a:ℝ)/(↑(b*d:ℕ):ℝ)+β ∈ D)
    have hcount : primitiveSelectionRatio D (b*d) β = (∑ a ∈ A, w ((a:ℝ)/(↑(b*d:ℕ):ℝ)+β)) /
        ((b*d).totient:ℝ) := by
      unfold primitiveSelectionRatio
      congr 1
      have hsum := sum_congr (s₁:=A) (s₂:=A) rfl (fun a ha =>
        Set.indicator_of_mem (mem_filter.mp ha).2.2 (fun _ : ℝ => (1:ℝ)))
      change (A.card:ℝ) = ∑ a ∈ A, w ((a:ℝ)/(↑(b*d:ℕ):ℝ)+β)
      simp only [w,hsum,sum_const,nsmul_eq_mul,mul_one]
    have hw0 : ∀ t, 0 ≤ w t := fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) t
    have hw1 (t : ℝ) : w t ≤ 1 := by by_cases ht : t ∈ D <;> simp [w,ht]
    have hlow (t : ℝ) (ht : packet (length n) t ≤ (length n:ℝ)/2-2) : w t ≤ 0 := by
      have hg : t ∉ D := fun htt => by have := hHalf t htt; linarith
      simp [w,hg]
    rw [hcount]
    exact (hOdd hb hd hqn hlarge A (filter_subset ..) w hw0 hw1 hlow β).trans
      (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hL.le 4))

theorem eventually_mixed_primitive_reference_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (2*((1+48*Real.exp 1)/(1+Real.log n)^4))*(Real.log 4*n*Real.log n) ≤
        ε*n/(1+Real.log n)^2 := by
  let C := 2*(1+48*Real.exp 1)*Real.log 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht : Tendsto (fun n : ℕ => 1+Real.log (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (C/ε)] with n hn
  let L := 1+Real.log (n:ℝ)
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hpay := (div_le_iff₀ hε).mp hn
  change (2*((1+48*Real.exp 1)/L^4))*(Real.log 4*n*Real.log n) ≤ ε*n/L^2
  have hlog : Real.log n ≤ L := by dsimp [L]; linarith
  have hnum := (mul_le_mul_of_nonneg_left hlog hC).trans
    (mul_le_mul_of_nonneg_right hpay hL.le)
  calc
    _ = ((n:ℝ)/L^4)*(C*Real.log n) := by dsimp only [C]; ring
    _ ≤ ((n:ℝ)/L^4)*(L*ε*L) := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by field_simp [hL.ne']

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenCubePrimeLogSeries_energy_chebyshev
#print axioms Goldbach.PrivateResearch.eventually_mixed_primitive_ratio_le
#print axioms Goldbach.PrivateResearch.eventually_mixed_primitive_reference_cost
