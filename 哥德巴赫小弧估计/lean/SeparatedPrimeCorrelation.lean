import SharpLongPrimeBlockEnergy
import SparseBlockCorrelations
import MaskedFourierEnergy
import CompositeOffDiagonalCriterion

open Filter Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

noncomputable def primeBlockCorrelation (n W : ℕ) (H : Set ℝ) (p r : ℕ) : ℝ :=
  (∫ t in H, longPrimeBlock n W p t * conj (longPrimeBlock n W r t)).re

theorem blockCorrelations_sum_eq (n W : ℕ) (H : Set ℝ) (hH : H ⊆ Set.Icc (0:ℝ) 1) :
    (∑ p ∈ longBlockPrimes n, ∑ r ∈ longBlockPrimes n, primeBlockCorrelation n W H p r) =
      ∫ t in H, ‖compositePrimeSpectrum n W t‖^2 := by
  let S := longBlockPrimes n
  let F := longPrimeBlock n W
  have hi (p r : ℕ) : IntegrableOn (fun t => F p t * conj (F r t)) H :=
    ((continuous_longPrimeBlock n W p).mul (Complex.continuous_conj.comp
      (continuous_longPrimeBlock n W r))).continuousOn.integrableOn_Icc.mono_set hH
  have hPoint (t : ℝ) :
      ((‖compositePrimeSpectrum n W t‖^2 : ℝ) : ℂ) =
        ∑ p ∈ S, ∑ r ∈ S, F p t * conj (F r t) := by
    rw [compositePrimeSpectrum_eq_sum_blocks, Complex.ofReal_pow, ← Complex.mul_conj',
      map_sum, Finset.sum_mul_sum]
  have he : ((∫ t in H, ‖compositePrimeSpectrum n W t‖^2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ r ∈ S, ∫ t in H, F p t * conj (F r t) := by
    rw [← integral_complex_ofReal]
    simp_rw [hPoint]
    rw [integral_finsetSum S (fun p _ => integrable_finsetSum S (fun r _ => hi p r))]
    exact sum_congr rfl (fun p _ => integral_finsetSum S (fun r _ => hi p r))
  simpa only [Complex.re_sum, Complex.ofReal_re, S, F, primeBlockCorrelation] using
    (congrArg Complex.re he).symm

/-- Edges in any graph with this degree bound can be paid for in absolute
value, uniformly in the auxiliary modulus and in the choice of time set. -/
theorem eventually_sparse_prime_correlations_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (H : Set ℝ) (adj : ℕ → ℕ → Prop) [DecidableRel adj] (Δ : ℕ),
      H ⊆ Set.Icc (0:ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ)/2 < ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∀ p ∈ longBlockPrimes n, ((longBlockPrimes n).filter (adj p)).card ≤ Δ) →
      (∀ p ∈ longBlockPrimes n, ((longBlockPrimes n).filter (fun r => adj r p)).card ≤ Δ) →
      (Δ : ℝ) ≤ (n : ℝ)^(11/100 : ℝ) →
      (∑ p ∈ longBlockPrimes n, ∑ r ∈ (longBlockPrimes n).filter (adj p),
        |primeBlockCorrelation n W H p r|) ≤ ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_sharp_longPrimeBlock_packet_energy,
    eventually_asymmetricUnitLongPrime_diagonal_le (by norm_num : (0:ℝ) < 1/100) hε]
    with n hn hBlock hDiag
  intro W H adj inst Δ hSub hPeak hOut hIn hDeg
  have hPos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ := sum_abs_re_integral_mul_conj_le_of_degree (volume.restrict H) (longBlockPrimes n)
    adj Δ (longPrimeBlock n W) hOut hIn (fun p _ =>
      ((continuous_longPrimeBlock n W p).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hSub)
  have hPower : (Δ : ℝ) * (n : ℝ)^(-(3/25) : ℝ) ≤ (n : ℝ)^(-(1/100) : ℝ) := calc
    _ ≤ (n : ℝ)^(11/100 : ℝ) * (n : ℝ)^(-(3/25) : ℝ) :=
      mul_le_mul_of_nonneg_right hDeg (Real.rpow_nonneg hPos.le _)
    _ = _ := by rw [← Real.rpow_add hPos]; norm_num
  exact h₁.trans ((mul_le_mul_of_nonneg_left (hBlock W H hSub hPeak) (Nat.cast_nonneg Δ)).trans
    (by rw [← mul_assoc]; exact hDiag W _ (by positivity) hPower))

theorem coeff_offDiagonal_le_energy (n W : ℕ) (H : Set ℝ) (hSub : H ⊆ Set.Icc (0:ℝ) 1) :
    compositeOffDiagonal n W H ≤ ∫ t in H, ‖compositePrimeSpectrum n W t‖^2 := by
  have h := masked_fourier_energy_eq H hSub (range (n+1)) (fun k : ℕ => (k : ℤ))
    (fun k => (asymmetricUnitLongPrimeCoeff n W k : ℂ))
  have he : (∫ t in H, ‖compositePrimeSpectrum n W t‖^2) =
      volume.real H * (∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2) +
        compositeOffDiagonal n W H := by
    simpa only [compositePrimeSpectrum, residualPolynomial_eq_sum, compositeOffDiagonal,
      asymmetricUnitLongPrimeCoeff, integerFourierPhase, Int.cast_natCast] using h
  rw [he]
  exact le_add_of_nonneg_left (by positivity)

/-- A bound for the signed contribution of only the complementary edges is
enough to recover the coefficient-level hypothesis in the middle-band theorem. -/
theorem eventually_complementary_prime_correlations_suffice :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (H : Set ℝ) (adj : ℕ → ℕ → Prop) [DecidableRel adj] (Δ : ℕ),
      H ⊆ Set.Icc (0:ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ)/2 < ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∀ p ∈ longBlockPrimes n, ((longBlockPrimes n).filter (adj p)).card ≤ Δ) →
      (∀ p ∈ longBlockPrimes n, ((longBlockPrimes n).filter (fun r => adj r p)).card ≤ Δ) →
      (Δ : ℝ) ≤ (n : ℝ)^(11/100 : ℝ) →
      (∑ p ∈ longBlockPrimes n, ∑ r ∈ (longBlockPrimes n).filter (fun r => ¬ adj p r),
        primeBlockCorrelation n W H p r) ≤ (n:ℝ)/(6553600000 * (1+Real.log n)^2) →
      compositeOffDiagonal n W H ≤ (n:ℝ)/(3276800000 * (1+Real.log n)^2) := by
  filter_upwards [eventually_sparse_prime_correlations_le
    (by norm_num : (0:ℝ) < 1/6553600000)] with n hn
  intro W H adj inst Δ hSub hPeak hOut hIn hDeg hFar
  have hNear := hn W H adj Δ hSub hPeak hOut hIn hDeg
  have hPart (p : ℕ) := Finset.sum_filter_add_sum_filter_not (longBlockPrimes n)
    (adj p) (primeBlockCorrelation n W H p)
  calc
    _ ≤ _ := coeff_offDiagonal_le_energy n W H hSub
    _ = _ := (blockCorrelations_sum_eq n W H hSub).symm
    _ = _ := by simp_rw [← hPart]; rw [sum_add_distrib]
    _ ≤ _ := add_le_add ((Finset.sum_le_sum fun p _ =>
      Finset.sum_le_sum fun r _ => le_abs_self (primeBlockCorrelation n W H p r)).trans hNear) hFar
    _ = _ := by simp only [div_mul_eq_div_div]; ring

/-- The discarded graph includes the diagonal and all prime differences of
size at most R. Its degree bound is independent of where the primes lie. -/
theorem eventually_distant_prime_correlations_suffice :
    ∀ᶠ n : ℕ in atTop, ∀ (W R : ℕ) (H : Set ℝ),
      (2*R+1 : ℝ) ≤ (n:ℝ)^(11/100 : ℝ) → H ⊆ Set.Icc (0:ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ)/2 < ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∑ p ∈ longBlockPrimes n, ∑ r ∈ (longBlockPrimes n).filter
        (fun r : ℕ => (R : ℤ) < |(p : ℤ)-(r : ℤ)|), primeBlockCorrelation n W H p r) ≤
          (n:ℝ)/(6553600000 * (1+Real.log n)^2) →
      compositeOffDiagonal n W H ≤ (n:ℝ)/(3276800000 * (1+Real.log n)^2) := by
  filter_upwards [eventually_complementary_prime_correlations_suffice] with n hn
  intro W R H hDeg hSub hPeak hFar
  let S := longBlockPrimes n
  let adj (p r : ℕ) := |(p:ℤ) - (r:ℤ)| ≤ (R:ℤ)
  have hOut (p : ℕ) : (S.filter (adj p)).card ≤ 2*R+1 := by
    have hInc : S.filter (adj p) ⊆ Finset.Icc (p-R) (p+R) := by
      intro r hr
      obtain ⟨hl,hu⟩ := abs_le.mp (mem_filter.mp hr).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hc := card_le_card hInc
    rw [Nat.card_Icc] at hc
    omega
  have hIn (p : ℕ) : (S.filter (fun r => adj r p)).card ≤ 2*R+1 := by
    simpa only [adj, abs_sub_comm (p:ℤ)] using hOut p
  apply hn W H adj (2*R+1) hSub hPeak (fun p _ => hOut p) (fun p _ => hIn p)
    (by exact_mod_cast hDeg)
  simpa only [adj, not_le] using hFar

/-- A radius at the degree scale in the strong block bound. -/
noncomputable def sharpPrimeCorrelationRadius (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (11 / 100 : ℝ) / 3⌋₊

theorem eventually_sharpRadius_distant_prime_correlations_suffice :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (H : Set ℝ), H ⊆ Set.Icc (0 : ℝ) 1 →
      (∀ t ∈ H, (ImprovedPacketTail.length n : ℝ) / 2 <
        ImprovedPacketTail.packet (ImprovedPacketTail.length n) t) →
      (∑ p ∈ longBlockPrimes n, ∑ r ∈ (longBlockPrimes n).filter
        (fun r : ℕ => (sharpPrimeCorrelationRadius n : ℤ) < |(p : ℤ) - (r : ℤ)|),
        primeBlockCorrelation n W H p r) ≤ (n : ℝ) / (6553600000 * (1 + Real.log n) ^ 2) →
      compositeOffDiagonal n W H ≤ (n : ℝ) / (3276800000 * (1 + Real.log n) ^ 2) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11 / 100)).comp hNat).eventually_ge_atTop 3
  filter_upwards [hGrow, eventually_distant_prime_correlations_suffice] with n hn hDistant
  change (3 : ℝ) ≤ (n : ℝ) ^ (11 / 100 : ℝ) at hn
  intro W H hSub hPeak hFar
  have hR : (sharpPrimeCorrelationRadius n : ℝ) ≤ (n : ℝ) ^ (11 / 100 : ℝ) / 3 :=
    Nat.floor_le (by positivity)
  exact hDistant W (sharpPrimeCorrelationRadius n) H (by linarith only [hR, hn]) hSub hPeak hFar

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_sparse_prime_correlations_le
#print axioms Goldbach.PrivateResearch.eventually_complementary_prime_correlations_suffice
#print axioms Goldbach.PrivateResearch.eventually_distant_prime_correlations_suffice
#print axioms Goldbach.PrivateResearch.eventually_sharpRadius_distant_prime_correlations_suffice
