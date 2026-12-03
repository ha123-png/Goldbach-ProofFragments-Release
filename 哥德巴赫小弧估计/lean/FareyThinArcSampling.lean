import Conjectures.Goldbach.FareySpacingLower
import Conjectures.Goldbach.SelbergSharpLargeSieve
import DyadicPrimeEnergyProjection

open Finset

namespace Goldbach.PrivateResearch

/-- A common real translation preserves the large-sieve spacing of reduced
Farey representatives in `[0,1)`. -/
theorem shifted_farey_spacing {Q a b q r : ℕ}
    (hq : q ∈ Icc 1 Q) (hr : r ∈ Icc 1 Q)
    (ha : a ∈ (range q).filter (fun k => k.Coprime q))
    (hb : b ∈ (range r).filter (fun k => k.Coprime r))
    (hne : q ≠ r ∨ a ≠ b) (β : ℝ) (m : ℤ) :
    1 / (Q : ℝ)^2 ≤ |((a : ℝ) / q + β) - ((b : ℝ) / r + β) - (m : ℝ)| := by
  obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
  obtain ⟨hr₁, hrQ⟩ := mem_Icc.mp hr
  obtain ⟨haq, hac⟩ := mem_filter.mp ha
  obtain ⟨hbr, hbc⟩ := mem_filter.mp hb
  have hmod : q ≠ r ∨ a % q ≠ b % r := by
    rw [Nat.mod_eq_of_lt (mem_range.mp haq), Nat.mod_eq_of_lt (mem_range.mp hbr)]
    exact hne
  rw [show ((a : ℝ) / q + β) - ((b : ℝ) / r + β) = (a : ℝ) / q - (b : ℝ) / r by ring]
  exact Conjectures.Goldbach.FareySpacingLower Q a b q r hq₁ hqQ hr₁ hrQ hac hbc hmod m

private noncomputable def frozenSampleCoeff (n k : ℕ) : ℂ :=
  if k.Prime ∧ n < k^3 then (Real.log (k : ℝ) : ℂ) else 0

private theorem frozenPrimeSpectrum_eq_sample (n : ℕ) (t : ℝ) :
    frozenPrimeSpectrum n t = residualPolynomial (range (n + 1)) (frozenSampleCoeff n) t := by
  classical
  simp only [frozenPrimeSpectrum, frozenPrimeSupport, residualPolynomial_eq_sum, sum_filter,
    frozenSampleCoeff, ite_mul, zero_mul]

private theorem frozenPrimeSpectrum_farey_sample_of_spacing (n : ℕ)
    (x₀ : ℕ → ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hseparated : ∀ q ∈ Icc 1 (Nat.sqrt n), ∀ r ∈ Icc 1 (Nat.sqrt n),
      ∀ a ∈ (range q).filter (fun a => a.Coprime q),
        ∀ b ∈ (range r).filter (fun b => b.Coprime r),
          (q ≠ r ∨ a ≠ b) → ∀ m : ℤ, δ ≤ |x₀ q a - x₀ r b - (m : ℝ)|) :
    (∑ q ∈ Icc 1 (Nat.sqrt n), ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖frozenPrimeSpectrum n (x₀ q a)‖^2) ≤
      ((n : ℝ) + max 1 (2 / δ)) * (∫ t in (0 : ℝ)..1, ‖frozenPrimeSpectrum n t‖^2) := by
  classical
  let Q := Nat.sqrt n
  let A (q : ℕ) := (range q).filter (fun a => a.Coprime q)
  let S : Finset (Σ _q : ℕ, ℕ) := (Icc 1 Q).sigma A
  let e := (Fintype.equivFin ↥S).symm
  let center (p : Σ _q : ℕ, ℕ) : ℝ := x₀ p.1 p.2
  let x (i : Fin (Fintype.card ↥S)) : ℝ := center (e i).val
  have hsep (i j : Fin (Fintype.card ↥S)) (hij : i ≠ j) (m : ℤ) :
      δ ≤ |x i - x j - (m : ℝ)| := by
    obtain ⟨hiq, hia⟩ := Finset.mem_sigma.mp (e i).property
    obtain ⟨hjq, hja⟩ := Finset.mem_sigma.mp (e j).property
    have hne : (e i).val.1 ≠ (e j).val.1 ∨ (e i).val.2 ≠ (e j).val.2 := by
      by_contra! h
      exact hij (e.injective (Subtype.ext (Sigma.ext h.1 (heq_of_eq h.2))))
    exact hseparated _ hiq _ hjq _ hia _ hja hne m
  have hSieve := Conjectures.Goldbach.SelbergSharpLargeSieve (Fintype.card ↥S) n x
    δ (frozenSampleCoeff n) hδ
    (fun i j hij => hsep i j hij (round (x i - x j)))
  dsimp only at hSieve
  simp_rw [← residualPolynomial_eq_sum, ← frozenPrimeSpectrum_eq_sample] at hSieve
  have hEnergy : (∫ t in (0 : ℝ)..1, ‖frozenPrimeSpectrum n t‖^2) =
      ∑ k ∈ range (n + 1), ‖frozenSampleCoeff n k‖^2 := by
    simp_rw [frozenPrimeSpectrum_eq_sample, residualPolynomial_eq_sum]
    exact sharp_polynomial_parseval n (frozenSampleCoeff n)
  rw [← hEnergy] at hSieve
  let E (p : Σ _q : ℕ, ℕ) : ℝ := ‖frozenPrimeSpectrum n (center p)‖^2
  calc
    _ = ∑ p ∈ S, E p := (Finset.sum_sigma (Icc 1 Q) A E).symm
    _ = ∑ p : ↥S, E p.val := (Finset.sum_coe_sort S E).symm
    _ = ∑ i : Fin (Fintype.card ↥S), E (e i).val := (e.sum_comp (fun p : ↥S => E p.val)).symm
    _ ≤ _ := hSieve

private theorem one_div_le_farey_spacing {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ≤ 1 / (Nat.sqrt n : ℝ)^2 := by
  have hQ : (0 : ℝ) < Nat.sqrt n := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)
  apply one_div_le_one_div_of_le (sq_pos_of_pos hQ)
  exact_mod_cast (Nat.le_sqrt'.mp (le_refl (Nat.sqrt n)))

/-- The Selberg sampling estimate on the full reduced Farey family at an
arbitrary common real offset. The right side uses the unit-period energy. -/
theorem frozenPrimeSpectrum_farey_sample_le_integral {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    (∑ q ∈ Icc 1 (Nat.sqrt n), ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖frozenPrimeSpectrum n ((a : ℝ) / q + β)‖^2) ≤
      (3 * (n : ℝ)) * (∫ t in (0 : ℝ)..1, ‖frozenPrimeSpectrum n t‖^2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h := frozenPrimeSpectrum_farey_sample_of_spacing n (fun q a => (a : ℝ) / q + β)
    (one_div_pos.mpr hnR) (fun _ hq _ hr _ ha _ hb hne m =>
      (one_div_le_farey_spacing hn).trans (shifted_farey_spacing hq hr ha hb hne β m))
  have hFactor : (n : ℝ) + max 1 (2 / (1 / (n : ℝ))) = 3 * (n : ℝ) := by
    rw [div_div_eq_mul_div, div_one, max_eq_right (by linarith only [hn₁])]
    ring
  rwa [hFactor] at h

/-- A bound convenient for integration over a common thin neighborhood of all
Farey centers with denominator at most `sqrt n`. -/
theorem frozenPrimeSpectrum_farey_sample_le {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    (∑ q ∈ Icc 1 (Nat.sqrt n), ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖frozenPrimeSpectrum n ((a : ℝ) / q + β)‖^2) ≤
      3 * (n : ℝ)^2 * (1 + Real.log (n : ℝ))^2 := by
  calc
    _ ≤ (3 * (n : ℝ)) * (∫ t in (0 : ℝ)..1, ‖frozenPrimeSpectrum n t‖^2) :=
      frozenPrimeSpectrum_farey_sample_le_integral hn β
    _ ≤ (3 * (n : ℝ)) * ((n : ℝ) * (1 + Real.log (n : ℝ))^2) :=
      mul_le_mul_of_nonneg_left (integral_frozenPrimeSpectralEnergy_le n) (by positivity)
    _ = _ := by ring

/-- Parseval and Chebyshev's upper bound for the real truncated prime weights. -/
theorem integral_frozenPrimeSpectralEnergy_le_chebyshev (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖frozenPrimeSpectrum n t‖^2) ≤
      Real.log 4 * (n : ℝ) * Real.log (n : ℝ) := by
  simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum, finite_polynomial_parseval]
  have hsub : frozenPrimeSupport n ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hpn, hprime, _⟩ := mem_filter.mp hp
    rw [Nat.primesLE_eq_filter_Icc_zero]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ (mem_range.mp hpn)⟩, hprime⟩
  calc
    _ ≤ ∑ p ∈ frozenPrimeSupport n, Real.log (n : ℝ) * Real.log (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpn, hprime, _⟩ := mem_filter.mp hp
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hprime.pos : (0 : ℝ) < p)
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hpn)) : (p : ℝ) ≤ n)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg p), pow_two]
      exact mul_le_mul_of_nonneg_right hlog (Real.log_natCast_nonneg p)
    _ = Real.log (n : ℝ) * (∑ p ∈ frozenPrimeSupport n, Real.log (p : ℝ)) := (mul_sum ..).symm
    _ ≤ Real.log (n : ℝ) * Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p))
        (Real.log_natCast_nonneg n)
    _ ≤ Real.log (n : ℝ) * (Real.log 4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
        (Real.log_natCast_nonneg n)
    _ = _ := by ring

/-- Independent perturbations within a quarter of the minimum Farey spacing
preserve half the spacing. The shared real shift determines the band of
perturbations and can be placed anywhere. -/
theorem frozenPrimeSpectrum_independent_farey_sample_le {n : ℕ} (hn : 1 ≤ n)
    (s : ℕ → ℕ → ℝ) (b u : ℝ)
    (hs : ∀ q ∈ Icc 1 (Nat.sqrt n), ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      |s q a - b| ≤ 1 / (4 * (n : ℝ))) :
    (∑ q ∈ Icc 1 (Nat.sqrt n), ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖frozenPrimeSpectrum n ((a : ℝ) / q + s q a + u)‖^2) ≤
      5 * Real.log 4 * (n : ℝ)^2 * Real.log (n : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hδ : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  let x (q a : ℕ) := (a : ℝ) / q + s q a + u
  have h := frozenPrimeSpectrum_farey_sample_of_spacing n x hδ (by
    intro q hq r hr a ha c hc hne m
    have hOrig := (one_div_le_farey_spacing hn).trans
      (shifted_farey_spacing hq hr ha hc hne 0 m)
    simp only [add_zero] at hOrig
    have hmove := abs_sub_le (s q a) b (s r c)
    rw [abs_sub_comm b (s r c)] at hmove
    have hTri := abs_add_le (x q a - x r c - (m : ℝ)) (s r c - s q a)
    rw [abs_sub_comm (s r c) (s q a)] at hTri
    have hsame : x q a - x r c - (m : ℝ) + (s r c - s q a) =
        (a : ℝ) / q - (c : ℝ) / r - (m : ℝ) := by dsimp [x]; ring
    rw [hsame] at hTri
    have hquarter : (1 : ℝ) / (4 * n) = (1 / n) / 4 := by ring
    have hhalf : (1 : ℝ) / (2 * n) = (1 / n) / 2 := by ring
    have hsa := hs q hq a ha
    have hsc := hs r hr c hc
    rw [hquarter] at hsa hsc
    rw [hhalf]
    linarith only [hOrig, hmove, hTri, hsa, hsc])
  have hFactor : (n : ℝ) + max 1 (2 / (1 / (2 * (n : ℝ)))) = 5 * (n : ℝ) := by
    rw [div_div_eq_mul_div, div_one, max_eq_right (by linarith only [hn₁])]
    ring
  rw [hFactor] at h
  calc
    _ ≤ (5 * (n : ℝ)) * (∫ t in (0 : ℝ)..1, ‖frozenPrimeSpectrum n t‖^2) := h
    _ ≤ (5 * (n : ℝ)) * (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (integral_frozenPrimeSpectralEnergy_le_chebyshev n) (by positivity)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shifted_farey_spacing
#print axioms Goldbach.PrivateResearch.frozenPrimeSpectrum_farey_sample_le
#print axioms Goldbach.PrivateResearch.integral_frozenPrimeSpectralEnergy_le_chebyshev
#print axioms Goldbach.PrivateResearch.frozenPrimeSpectrum_independent_farey_sample_le

