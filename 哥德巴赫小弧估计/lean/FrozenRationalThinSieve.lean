import NearRootThinSieve
import Conjectures.TwinPrimes.UnconditionalShort
import Mathlib.NumberTheory.Harmonic.Bounds

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open OAI.LargePrimeGaps (bvExp norm_bvExp bvExp_add rational_additive_large_sieve)

private theorem harmonic_cast_nonneg (k : ℕ) : 0 ≤ (harmonic k : ℝ) := by
  unfold harmonic
  push_cast
  positivity

private theorem rational_center_parts {q a : ℕ} (hq : 0 < q) (h : a.Coprime q) :
    ((a:ℚ)/q).num = a ∧ ((a:ℚ)/q).den = q := by
  have hq' : 0 < (q:ℤ) := Nat.cast_pos.mpr hq
  have h' : Nat.Coprime (a:ℤ).natAbs (q:ℤ).natAbs := by simpa using h
  exact ⟨by simpa using Rat.num_div_eq_of_coprime hq' h',
    by simpa using Rat.den_div_eq_of_coprime hq' h'⟩

/-- The frozen prime series, with arbitrary simultaneous phase shift, on a set of
distinct reduced rational centers of denominator at most `Y`. -/
theorem frozen_rational_prime_row_large_sieve (n Y : ℕ) (hY : 0 < Y)
    (G : Finset (ℕ×ℕ))
    (hG : ∀ z ∈ G, 0 < z.1 ∧ z.1 ≤ Y ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    (β : ℝ) :
    (∑ z ∈ G, ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2) ≤
      ((n:ℝ)+1+(Y:ℝ)^2*(harmonic (Y^2):ℝ))*
      (∑ k ∈ frozenRamanujanIndices n, (if k.Prime then Real.log (k:ℝ) else 0)^2) := by
  classical
  let r (z : ℕ×ℕ) : ℚ := (z.2:ℚ)/z.1
  let c (k : ℕ) : ℝ := if n < k^3 then (if k.Prime then Real.log (k:ℝ) else 0) else 0
  let C (k : Fin (n+1)) : ℂ := (c k : ℂ) * bvExp ((k:ℝ)*β)
  have hInj : Set.InjOn r ↑G := by
    intro x hx y hy he
    obtain ⟨hxN,hxD⟩ := rational_center_parts (hG x hx).1 (hG x hx).2.2.2
    obtain ⟨hyN,hyD⟩ := rational_center_parts (hG y hy).1 (hG y hy).2.2.2
    have hD : x.1 = y.1 := by simpa only [r,hxD,hyD] using congrArg Rat.den he
    have hN : (x.2:ℤ) = y.2 := by simpa only [r,hxN,hyN] using congrArg Rat.num he
    exact Prod.ext hD (by exact_mod_cast hN)
  have hRat (u : ℚ) (hu : u ∈ G.image r) : 0 ≤ u ∧ u < 1 ∧ u.den ≤ Y := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨hq,hqY,ha,hcop⟩ := hG z hz
    have hR : 0 < (z.1:ℚ) := Nat.cast_pos.mpr hq
    refine ⟨by dsimp [r]; positivity, ?_, ?_⟩
    · dsimp [r]
      exact (div_lt_one hR).mpr (Nat.cast_lt.mpr ha)
    · exact (rational_center_parts hq hcop).2.trans_le hqY
  have hEq (z : ℕ×ℕ) :
      (∑ k : Fin (n+1), C k * bvExp ((k:ℝ)*(r z:ℝ))) =
        frozenShiftedPrimeSeries n z.1 z.2 β := by
    unfold frozenShiftedPrimeSeries frozenRamanujanIndices
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    have hCast : (r z:ℝ) = (z.2:ℝ)/z.1 := by simp [r]
    simp only [C,hCast,mul_assoc,← bvExp_add,← mul_add]
    rw [add_comm β]
    by_cases h : n < (k:ℕ)^3
    · simp [c,h,bvExp,mul_comm Complex.I]
    · simp [c,h]
  have hCoeff : (∑ k : Fin (n+1), ‖C k‖^2) =
      ∑ k ∈ frozenRamanujanIndices n, (if k.Prime then Real.log (k:ℝ) else 0)^2 := by
    unfold frozenRamanujanIndices
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    simp only [C,norm_mul,norm_bvExp,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    by_cases h : n < (k:ℕ)^3 <;> simp [c,h]
  have h := rational_additive_large_sieve (G.image r) hY hRat (n+1) C
  rw [sum_image hInj,hCoeff] at h
  simp only [hEq,Nat.cast_add,Nat.cast_one] at h
  exact h

/-- Integrating the translated additive large sieve costs the full width `2*r`. -/
theorem frozen_rational_thin_arc_energy_le (n Y : ℕ) (hY : 0 < Y)
    (G : Finset (ℕ×ℕ))
    (hG : ∀ z ∈ G, 0 < z.1 ∧ z.1 ≤ Y ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    (ρ : ℕ×ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hρ : ∀ z ∈ G, 0 ≤ ρ z ∧ ρ z ≤ r) :
    (∑ z ∈ G, ∫ β in -(ρ z)..ρ z, ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2) ≤
      2*r*(((n:ℝ)+1+(Y:ℝ)^2*(harmonic (Y^2):ℝ))*(Real.log 4*(n:ℝ)*Real.log n)) := by
  apply frozen_thin_arc_energy_le_of_sieve n G ρ hr
  · exact add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (harmonic_cast_nonneg _))
  · exact hρ
  · exact frozen_rational_prime_row_large_sieve n Y hY G hG

private theorem eventually_frozen_thin_sieve_constant_le :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n:ℝ)^(13/50:ℝ)⌋₊
      ((n:ℝ)+1+(Y:ℝ)^2*(harmonic (Y^2):ℝ)) ≤ 3*n := by
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hNat.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ)<12/25 by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num))
  have hTwo := ((tendsto_rpow_atTop (show (0:ℝ)<12/25 by norm_num)).comp hNat).eventually_ge_atTop (2:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hLog,hTwo] with n hn hLog hTwo
  change (2:ℝ) ≤ (n:ℝ)^(12/25:ℝ) at hTwo
  let x : ℝ := (n:ℝ)^(13/50:ℝ)
  let Y : ℕ := ⌊x⌋₊
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hnR
  have hx : 1 ≤ x := Real.one_le_rpow hnR (by norm_num)
  have hY : (1:ℝ) ≤ Y := by exact_mod_cast (Nat.le_floor hx : 1 ≤ Y)
  have hYx : (Y:ℝ) ≤ x := Nat.floor_le (by positivity)
  have hH : (harmonic (Y^2):ℝ) ≤ 1+Real.log (n:ℝ) := by
    have h := harmonic_le_one_add_log (Y^2)
    push_cast at h
    have hs : (Y:ℝ)^2 ≤ (n:ℝ) := calc
      _ ≤ x^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hYx 2
      _ = (n:ℝ)^(13/25:ℝ) := by dsimp [x]; rw [← Real.rpow_natCast_mul hn0.le]; norm_num
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
      _ = _ := Real.rpow_one _
    exact h.trans (add_le_add_left (Real.log_le_log (by positivity) hs) 1)
  have hLog' : Real.log (n:ℝ) ≤ 1/2*(n:ℝ)^(12/25:ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.log_natCast_nonneg n),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(12/25:ℝ))] using hLog
  have hH' : (harmonic (Y^2):ℝ) ≤ (n:ℝ)^(12/25:ℝ) := hH.trans (by linarith only [hLog',hTwo])
  have hProd : (Y:ℝ)^2*(harmonic (Y^2):ℝ) ≤ n := calc
    _ ≤ x^2*(n:ℝ)^(12/25:ℝ) := mul_le_mul
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hYx 2) hH' (harmonic_cast_nonneg _) (by positivity)
    _ = _ := by
      dsimp [x]
      rw [← Real.rpow_natCast_mul hn0.le, ← Real.rpow_add hn0]
      norm_num
  change (n:ℝ)+1+(Y:ℝ)^2*(harmonic (Y^2):ℝ) ≤ 3*n
  linarith only [hProd,hnR]

/-- Dirichlet degree `n`, height `n^(13/50)`, and remaining radii bounded by
`1/(n*(log₂(n+2))⁴)` give an arbitrary `n/(1+log n)²` budget. -/
theorem eventually_frozen_small_dirichlet_thin_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n:ℝ)^(13/50:ℝ)⌋₊
      let Q := Nat.log 2 (n+2)^2
      ∀ (G : Finset (ℕ×ℕ)) (ρ : ℕ×ℕ → ℝ),
        (∀ z ∈ G, 0 < z.1 ∧ z.1 ≤ Y ∧ z.2 < z.1 ∧ z.2.Coprime z.1) →
        (∀ z ∈ G, 0 ≤ ρ z ∧ ρ z ≤ 1/((n:ℝ)*(Q:ℝ)^2)) →
        (∑ z ∈ G, ∫ β in -(ρ z)..ρ z, ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2) ≤
          ε*(n:ℝ)/(1+Real.log n)^2 := by
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (486*Real.log 4/ε)
  filter_upwards [eventually_ge_atTop (1:ℕ),hLog,eventually_frozen_thin_sieve_constant_le] with n hn hLog hS
  let Y := ⌊(n:ℝ)^(13/50:ℝ)⌋₊
  let D := Nat.log 2 (n+2)
  let L := 1+Real.log (n:ℝ)
  let r := 1/((n:ℝ)*((D^2:ℕ):ℝ)^2)
  change 486*Real.log 4/ε ≤ Real.log (n:ℝ) at hLog
  intro Y' Q' G ρ hG hρ
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hnR
  have hD : 1 ≤ D := Nat.le_log_of_pow_le (by decide) (by simp)
  have hDR : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have hD0 : 0 < (D:ℝ) := zero_lt_one.trans_le hDR
  have hPow : (n:ℝ) ≤ (2:ℝ)^(D+1) := by
    exact_mod_cast (show n ≤ 2^(D+1) from (Nat.le_add_right n 2).trans
      (Nat.lt_pow_succ_log_self (by decide : 1<2) (n+2)).le)
  have hLogD := Real.log_le_log hn0 hPow
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hLogD
  have hLcomp : L ≤ 3*(D:ℝ) := by
    have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    dsimp [L]
    linarith only [hDR, hLogD, mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ (D:ℝ)+1 by positivity)]
  have hL0 : 0 < L := by dsimp [L]; positivity
  have hY : 0 < Y := Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
  have hArc := frozen_rational_thin_arc_energy_le n Y hY G hG ρ (r:=r) (by positivity) hρ
  have hS' : (n:ℝ)+1+(Y:ℝ)^2*(harmonic (Y^2):ℝ) ≤ 3*n := hS
  have hQ : L^4 ≤ 81*(D:ℝ)^4 := calc
    _ ≤ (3*(D:ℝ))^4 := pow_le_pow_left₀ hL0.le hLcomp 4
    _ = _ := by ring
  change (∑ z ∈ G, ∫ β in -(ρ z)..ρ z, ‖frozenShiftedPrimeSeries n z.1 z.2 β‖^2) ≤ ε*(n:ℝ)/L^2
  calc
    _ ≤ 2*r*(3*(n:ℝ)*(Real.log 4*(n:ℝ)*Real.log n)) :=
      hArc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS' (by positivity)) (by positivity))
    _ = (6*Real.log 4*(n:ℝ)*Real.log n)/((D:ℝ)^4) := by
      dsimp [r]; push_cast; field_simp [hn0.ne',hD0.ne']; ring
    _ = (6*Real.log 4*(n:ℝ)*Real.log n)*(1/((D:ℝ)^4)) := by ring
    _ ≤ (6*Real.log 4*(n:ℝ)*L)*(81/L^4) := by
      apply mul_le_mul (by dsimp [L]; gcongr; linarith) _ (by positivity) (by positivity)
      apply (div_le_div_iff₀ (by positivity) (pow_pos hL0 4)).mpr
      simpa using hQ
    _ = ((486*Real.log 4)/L)*((n:ℝ)/L^2) := by field_simp [hL0.ne']; ring
    _ ≤ ε*((n:ℝ)/L^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_iff₀ hL0).mpr (by
        have hh := (div_le_iff₀ hε).mp hLog
        dsimp [L]
        linarith only [hh,hε])
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozen_rational_thin_arc_energy_le
#print axioms Goldbach.PrivateResearch.eventually_frozen_small_dirichlet_thin_energy_le
