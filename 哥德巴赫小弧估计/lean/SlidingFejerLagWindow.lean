import FejerCompositeGram
import WeightedFejerFrequencyBands
import FejerPowerLeakage
import FejerSpectrumCover
import NearRootFejerSeparation
import OddPrimeDiagonalBudget
import Mathlib.Data.Int.Interval

open Filter Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

def slidingWindowStarts (n R : ℕ) : Finset ℤ :=
  Icc (1 - (R : ℤ)) n

def slidingWindowIndices (n R : ℕ) (b : ℤ) : Finset ℕ :=
  (range (n + 1)).filter (fun k => b ≤ (k : ℤ) ∧ (k : ℤ) < b + (R : ℤ))

noncomputable def triangularLagWeight (R : ℕ) (h : ℤ) : ℝ :=
  max 0 ((R : ℝ) - |(h : ℝ)|) / (R : ℝ)

theorem card_slidingWindows_containing_pair {n R k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ((slidingWindowStarts n R).filter
      (fun b => k ∈ slidingWindowIndices n R b ∧ l ∈ slidingWindowIndices n R b)).card =
        ((R : ℤ) - |(k : ℤ) - (l : ℤ)|).toNat := by
  have hI : (slidingWindowStarts n R).filter
      (fun b => k ∈ slidingWindowIndices n R b ∧ l ∈ slidingWindowIndices n R b) =
      Icc (max (k : ℤ) (l : ℤ) + 1 - (R : ℤ)) (min (k : ℤ) (l : ℤ)) := by
    ext b
    have hk' : k < n + 1 := by omega
    have hl' : l < n + 1 := by omega
    have hkZ : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
    have hlZ : (l : ℤ) ≤ (n : ℤ) := by exact_mod_cast hl
    have hk₀ : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
    have hl₀ : (0 : ℤ) ≤ (l : ℤ) := Int.natCast_nonneg _
    simp only [slidingWindowStarts, slidingWindowIndices, mem_filter, mem_Icc, mem_range,
      hk', hl', true_and, le_min_iff, sub_le_iff_le_add]
    omega
  rw [hI, Int.card_Icc]
  congr 1
  rcases le_total (k : ℤ) (l : ℤ) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem cast_card_slidingWindows_containing_pair {n R k l : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) :
    (((slidingWindowStarts n R).filter
      (fun b => k ∈ slidingWindowIndices n R b ∧ l ∈ slidingWindowIndices n R b)).card : ℝ) =
      max 0 ((R : ℝ) - |(((k : ℤ) - (l : ℤ)) : ℝ)|) := by
  rw [card_slidingWindows_containing_pair hk hl]
  rw [← Int.cast_natCast, Int.toNat_eq_max]
  push_cast
  exact max_comm _ _

theorem card_slidingWindows_containing {n R k : ℕ} (hk : k ≤ n) :
    ((slidingWindowStarts n R).filter (fun b => k ∈ slidingWindowIndices n R b)).card = R := by
  have h := card_slidingWindows_containing_pair (R := R) hk hk
  simpa only [and_self, sub_self, abs_zero, sub_zero, Int.toNat_natCast] using h

/-- Summing coefficient weights over all the windows counts every index
exactly once per unit of window length. -/
theorem sum_slidingWindows_coeff_eq (n R : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ slidingWindowStarts n R, ∑ k ∈ slidingWindowIndices n R b, f k) =
      (R : ℝ) * ∑ k ∈ range (n + 1), f k := by
  calc
    _ = ∑ b ∈ slidingWindowStarts n R,
        ∑ k ∈ range (n + 1), if k ∈ slidingWindowIndices n R b then f k else 0 := by
      apply sum_congr rfl
      intro b _
      rw [← sum_filter]
      apply sum_congr
      · ext k
        simp only [slidingWindowIndices, mem_filter]
        tauto
      · exact fun _ _ => rfl
    _ = ∑ k ∈ range (n + 1),
        ∑ b ∈ slidingWindowStarts n R, if k ∈ slidingWindowIndices n R b then f k else 0 := sum_comm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, sum_const, card_slidingWindows_containing
        (Nat.le_of_lt_succ (mem_range.mp hk)), nsmul_eq_mul]

noncomputable def triangularGramSum (n R : ℕ) (G : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
    triangularLagWeight R ((k : ℤ) - (l : ℤ)) * G k l

/-- The two-index triangular multiplier is the exact average of all
sliding-window restrictions, including the windows at both endpoints. -/
theorem triangularGramSum_eq_window_average {n R : ℕ} (_hR : 0 < R) (G : ℕ → ℕ → ℝ) :
    triangularGramSum n R G =
      (∑ b ∈ slidingWindowStarts n R,
        ∑ k ∈ slidingWindowIndices n R b, ∑ l ∈ slidingWindowIndices n R b, G k l) / (R : ℝ) := by
  let S := range (n + 1)
  let B := slidingWindowStarts n R
  let A := slidingWindowIndices n R
  have hS (b : ℤ) : S.filter (fun k => k ∈ A b) = A b := by
    ext k
    simp only [S, A, slidingWindowIndices, mem_filter]
    tauto
  have hEq (b : ℤ) :
      (∑ k ∈ A b, ∑ l ∈ A b, G k l) = ∑ k ∈ S, ∑ l ∈ S,
        if k ∈ A b ∧ l ∈ A b then G k l else 0 := by
    calc
      _ = ∑ k ∈ S, if k ∈ A b then ∑ l ∈ A b, G k l else 0 := by
        rw [← sum_filter, hS]
      _ = _ := by
        apply sum_congr rfl
        intro k _
        by_cases hk : k ∈ A b
        · simp only [hk, ite_true, true_and, ← sum_filter, hS]
        · simp only [hk, ite_false, false_and, sum_const_zero]
  have hSwap : (∑ b ∈ B, ∑ k ∈ S, ∑ l ∈ S,
      if k ∈ A b ∧ l ∈ A b then G k l else 0) =
      ∑ k ∈ S, ∑ l ∈ S, ∑ b ∈ B,
        if k ∈ A b ∧ l ∈ A b then G k l else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]

  change _ = (∑ b ∈ B, ∑ k ∈ A b, ∑ l ∈ A b, G k l) / (R : ℝ)
  rw [show (∑ b ∈ B, ∑ k ∈ A b, ∑ l ∈ A b, G k l) =
      ∑ b ∈ B, ∑ k ∈ S, ∑ l ∈ S, if k ∈ A b ∧ l ∈ A b then G k l else 0 by
        exact sum_congr rfl (fun b _ => hEq b), hSwap]
  unfold triangularGramSum
  change (∑ k ∈ S, ∑ l ∈ S, _) = _
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  rw [sum_div]
  apply sum_congr rfl
  intro l hl
  simp only [← sum_filter, sum_const, nsmul_eq_mul, triangularLagWeight, A, B]
  rw [cast_card_slidingWindows_containing_pair
      (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp hl))]
  push_cast
  ring

noncomputable def weightedGramEntry (w : ℝ → ℝ) (c : ℕ → ℂ) (k l : ℕ) : ℝ :=
  (c k * conj (c l) * intervalWeightFourierMoment w ((k : ℤ) - (l : ℤ))).re

private theorem interval_weighted_residualEnergy_eq (w : ℝ → ℝ) (hw : Continuous w)
    (S : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, w t * ‖residualPolynomial S c t‖ ^ 2) =
      ∑ k ∈ S, ∑ l ∈ S, weightedGramEntry w c k l := by
  simpa only [residualPolynomial_eq_sum, integerFourierPhase, Int.cast_natCast, weightedGramEntry] using
    interval_weighted_fourier_energy_eq w hw S (fun k : ℕ => (k : ℤ)) c

/-- Shifting a weighted band down to zero preserves its Gram entries through
the difference of the two frequencies. -/
private theorem translated_weighted_band_le (w : ℝ → ℝ) (hw : Continuous w)
    (S : Finset ℕ) (c : ℕ → ℂ) (b : ℤ) (R : ℕ)
    (hS : ∀ k ∈ S, b ≤ (k : ℤ) ∧ (k : ℤ) ≤ b + R) {δ : ℝ}
    (hBase : ∀ (T : Finset ℕ) (d : ℕ → ℂ), (∀ k ∈ T, k ≤ R) →
      (∫ t in (0 : ℝ)..1, w t * ‖residualPolynomial T d t‖ ^ 2) ≤ δ * ∑ k ∈ T, ‖d k‖ ^ 2) :
    (∫ t in (0 : ℝ)..1, w t * ‖residualPolynomial S c t‖ ^ 2) ≤ δ * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  let shift (k : ℕ) := ((k : ℤ) - b).toNat
  let T := S.image shift
  let d (k : ℕ) := c (b + (k : ℤ)).toNat
  have hShift (k : ℕ) (hk : k ∈ S) : b + (shift k : ℤ) = (k : ℤ) := by
    dsimp only [shift]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hS k hk).1)]
    omega
  have hD (k : ℕ) (hk : k ∈ S) : d (shift k) = c k := by
    simp only [d, hShift k hk, Int.toNat_natCast]
  have hInj : Set.InjOn shift (↑S : Set ℕ) := by
    intro k hk l hl hEq
    have h := (hShift k hk).symm.trans ((congrArg (fun a : ℕ => b + (a : ℤ)) hEq).trans (hShift l hl))
    exact_mod_cast h
  have hT : ∀ k ∈ T, k ≤ R := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    have hs := hShift l hl
    have h := (hS l hl).2
    omega
  have hGram : (∑ k ∈ T, ∑ l ∈ T, weightedGramEntry w d k l) =
      ∑ k ∈ S, ∑ l ∈ S, weightedGramEntry w c k l := by
    dsimp only [T]
    rw [sum_image hInj]
    apply sum_congr rfl
    intro k hk
    rw [sum_image hInj]
    apply sum_congr rfl
    intro l hl
    have hDiff : (shift k : ℤ) - (shift l : ℤ) = (k : ℤ) - (l : ℤ) := by
      have hk' := hShift k hk
      have hl' := hShift l hl
      omega
    simp only [weightedGramEntry, hD k hk, hD l hl, hDiff]
  have hCoeff : (∑ k ∈ T, ‖d k‖ ^ 2) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    dsimp only [T]
    rw [sum_image hInj]
    exact sum_congr rfl (fun k hk => by rw [hD k hk])
  have hw' := hBase T d hT
  rw [interval_weighted_residualEnergy_eq w hw T d, hGram, hCoeff] at hw'
  rw [interval_weighted_residualEnergy_eq w hw S c]
  exact hw'

/-- A bound at zero-based width `R` controls the triangular Gram multiplier
with the same coefficient budget. Nonnegative weights make the average nonnegative. -/
theorem triangularWeightedGram_nonneg_and_le (n R : ℕ) (hR : 0 < R)
    (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t) (c : ℕ → ℂ) {δ : ℝ}
    (hBase : ∀ (S : Finset ℕ) (d : ℕ → ℂ), (∀ k ∈ S, k ≤ R) →
      (∫ t in (0 : ℝ)..1, w t * ‖residualPolynomial S d t‖ ^ 2) ≤ δ * ∑ k ∈ S, ‖d k‖ ^ 2) :
    0 ≤ triangularGramSum n R (weightedGramEntry w c) ∧
      triangularGramSum n R (weightedGramEntry w c) ≤ δ * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2 := by
  have hR₀ : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hBand (b : ℤ) (k : ℕ) (hk : k ∈ slidingWindowIndices n R b) :
      b ≤ (k : ℤ) ∧ (k : ℤ) ≤ b + R := by
    obtain ⟨_, hl, hu⟩ := mem_filter.mp hk
    exact ⟨hl, hu.le⟩
  rw [triangularGramSum_eq_window_average hR]
  simp_rw [← interval_weighted_residualEnergy_eq w hw]
  constructor
  · apply div_nonneg _ hR₀.le
    exact sum_nonneg (fun _ _ => intervalIntegral.integral_nonneg zero_le_one
      (fun t _ => mul_nonneg (hw₀ t) (sq_nonneg _)))
  · apply (div_le_iff₀ hR₀).mpr
    calc
      _ ≤ ∑ b ∈ slidingWindowStarts n R, δ * ∑ k ∈ slidingWindowIndices n R b, ‖c k‖ ^ 2 :=
        sum_le_sum (fun b _ => translated_weighted_band_le w hw _ c b R (hBand b) hBase)
      _ = _ := by rw [← mul_sum, sum_slidingWindows_coeff_eq]; ring

/-- The power-64 packet weight makes the triangular Gram sum small at all
strictly positive widths up to the packet bandwidth. -/
theorem eventually_triangularFejerGram_nonneg_and_le :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        ∀ R : ℕ, 0 < R → R ≤ packetBandRadius n → ∀ c : ℕ → ℂ,
          let T := triangularGramSum n R (weightedGramEntry (shiftedFejerPowerSum M J 64) c)
          0 ≤ T ∧ T ≤ (n : ℝ) ^ (-(1 / 20000) : ℝ) * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2 := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20000)).comp hNat).eventually_ge_atTop
    (Real.exp (2 / 50 : ℝ) + 1)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_packet_band_density_scale, hGrow,
    eventually_shiftedFejerPow64_packet_leakage] with n hn hDensity hLarge hLeak
  intro M m H J hJ hPeak hNear R hR hRle c T
  let w := shiftedFejerPowerSum M J 64
  let η := (n : ℝ) ^ (-(1 / 10) : ℝ)
  let B := (1 + 4 * Real.pi) * Real.exp (2 / 50 - (m : ℝ) / 5000) + η
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hScale : B ≤ (n : ℝ) ^ (-(1 / 20000) : ℝ) := by
    have hExp : (1 + 4 * Real.pi) * Real.exp (2 / 50 - (m : ℝ) / 5000) =
        Real.exp (2 / 50 : ℝ) * ((1 + 4 * Real.pi) * Real.exp (-(m : ℝ) / 5000)) := by
      rw [show (2 / 50 : ℝ) - (m : ℝ) / 5000 = 2 / 50 + (-(m : ℝ) / 5000) by ring,
        Real.exp_add]
      ring
    have hη : η ≤ (n : ℝ) ^ (-(1 / 10000) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    calc
      _ ≤ Real.exp (2 / 50 : ℝ) * (n : ℝ) ^ (-(1 / 10000) : ℝ) +
          (n : ℝ) ^ (-(1 / 10000) : ℝ) := by
        dsimp only [B]
        rw [hExp]
        exact add_le_add (mul_le_mul_of_nonneg_left hDensity (Real.exp_pos _).le) hη
      _ = (Real.exp (2 / 50 : ℝ) + 1) * (n : ℝ) ^ (-(1 / 10000) : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (1 / 20000 : ℝ) * (n : ℝ) ^ (-(1 / 10000) : ℝ) :=
        mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hw (t : ℝ) : 0 ≤ w t ∧ w t ≤ 1 := by
    have h := fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t
    exact ⟨h.1, h.2.trans (normalizedFejer_grid_partial_nonneg_le_one (packetFejerMesh_pos n) J hJ t).2⟩
  apply triangularWeightedGram_nonneg_and_le n R hR w (fejer_weight_continuous M J) (fun t => (hw t).1) c
  intro S d hS
  have h := weighted_relaxed_packet_frequency_band_energy_le (packetBandIndex_admissible n) 2 η
    (by positivity) w (fejer_weight_continuous M J) hw (hLeak H J hJ hPeak hNear) S d
    (fun k hk => (hS k hk).trans hRle)
  exact h.trans (mul_le_mul_of_nonneg_right hScale (sum_nonneg (fun _ _ => sq_nonneg _)))

noncomputable def plateauLagWeight (r : ℕ) (h : ℤ) : ℝ :=
  2 * triangularLagWeight (2 * r) h - triangularLagWeight r h

/-- The plateau agrees exactly with the identity multiplier on the central
lag range, including both endpoints. -/
theorem plateauLagWeight_eq_one {r : ℕ} (hr : 0 < r) {h : ℤ} (hh : |h| ≤ (r : ℤ)) :
    plateauLagWeight r h = 1 := by
  have hhR : |(h : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hh
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hDouble : 0 ≤ 2 * (r : ℝ) - |(h : ℝ)| := by linarith only [hhR, hrR]
  simp only [plateauLagWeight, triangularLagWeight, Nat.cast_mul, Nat.cast_ofNat,
    max_eq_right (sub_nonneg.mpr hhR), max_eq_right hDouble]
  field_simp
  ring

noncomputable def plateauGramSum (n r : ℕ) (G : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
    plateauLagWeight r ((k : ℤ) - (l : ℤ)) * G k l

theorem plateauGramSum_eq (n r : ℕ) (G : ℕ → ℕ → ℝ) :
    plateauGramSum n r G = 2 * triangularGramSum n (2 * r) G - triangularGramSum n r G := by
  simp only [plateauGramSum, triangularGramSum, mul_sum, ← sum_sub_distrib, plateauLagWeight,
    sub_mul, mul_assoc]

/-- Two small nonnegative triangular energies control the signed plateau sum. -/
theorem eventually_abs_plateauFejerGram_le :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        ∀ r : ℕ, 0 < r → 2 * r ≤ packetBandRadius n → ∀ c : ℕ → ℂ,
          |plateauGramSum n r (weightedGramEntry (shiftedFejerPowerSum M J 64) c)| ≤
            2 * ((n : ℝ) ^ (-(1 / 20000) : ℝ) * ∑ k ∈ range (n + 1), ‖c k‖ ^ 2) := by
  filter_upwards [eventually_triangularFejerGram_nonneg_and_le] with n hBudget
  intro M m H J hJ hPeak hNear r hr hrle c
  obtain ⟨hR₀, hR⟩ := hBudget H J hJ hPeak hNear (2 * r) (by omega) hrle c
  obtain ⟨hr₀, hr'⟩ := hBudget H J hJ hPeak hNear r hr (by omega) c
  rw [plateauGramSum_eq, abs_le]
  constructor <;> linarith only [hR₀, hR, hr₀, hr']

/-- Logarithmic odd-prime coefficients extended by zero to all natural
frequencies so that all windows have the same endpoint convention. -/
noncomputable def oddPrimeWindowCoeff (n k : ℕ) : ℂ :=
  if k ∈ oddPrimeIndices n then (Real.log (k : ℝ) : ℂ) else 0

/-- Any lag multiplier can be inserted directly into the genuine
odd-prime correlation pairing. -/
theorem oddPrimeLagWeightedGram_eq (n M : ℕ) (J : Finset ℕ) (L : ℤ → ℝ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64 * ((M : ℤ) - 1)
    (∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
      L ((k : ℤ) - (l : ℤ)) * weightedGramEntry w (oddPrimeWindowCoeff n) k l) =
      ∑ h ∈ Icc (-B) B, L h * (intervalWeightFourierMoment w h * (oddPrimeLogShift n h : ℂ)).re := by
  let w := shiftedFejerPowerSum M J 64
  let B : ℤ := 64 * ((M : ℤ) - 1)
  let P := oddPrimeIndices n
  let F (h : ℤ) := L h * (intervalWeightFourierMoment w h).re
  let G (k l : ℕ) := Real.log (k : ℝ) * Real.log (l : ℝ)
  let C (k l : ℕ) := L ((k : ℤ) - (l : ℤ)) * weightedGramEntry w (oddPrimeWindowCoeff n) k l
  have hSub : P ⊆ range (n + 1) := filter_subset _ _
  have hSupp (h : ℤ) (hh : h ∉ Icc (-B) B) : F h = 0 := by
    have hOutside : B < |h| := lt_of_not_ge (fun hhl => hh (mem_Icc.mpr (abs_le.mp hhl)))
    dsimp only [F, w]
    rw [intervalWeightFourierMoment, integral_shiftedFejerPow64_mul_phase_eq_zero M J h hOutside, Complex.zero_re, mul_zero]
  have hShift (h : ℤ) : L h * (intervalWeightFourierMoment w h * (oddPrimeLogShift n h : ℂ)).re =
      ∑ l ∈ P, ∑ k ∈ P, if (k : ℤ) - (l : ℤ) = h then F h * G k l else 0 := by
    have he : oddPrimeLogShift n h = ∑ l ∈ P, ∑ k ∈ P,
        if (k : ℤ) - (l : ℤ) = h then G k l else 0 := rfl
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← mul_assoc, he]
    simp only [F, mul_sum, mul_ite, mul_zero]
  have hC (k l : ℕ) (hk : k ∈ P) (hl : l ∈ P) : C k l = F ((k : ℤ) - (l : ℤ)) * G k l := by
    simp only [C, weightedGramEntry, oddPrimeWindowCoeff, P] at *
    simp only [ite_eq_left hk, ite_eq_left hl, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, F, G]
    ring
  have hSwap : (∑ h ∈ Icc (-B) B, ∑ l ∈ P, ∑ k ∈ P,
      if (k : ℤ) - (l : ℤ) = h then F h * G k l else 0) =
      ∑ l ∈ P, ∑ k ∈ P, ∑ h ∈ Icc (-B) B,
        if (k : ℤ) - (l : ℤ) = h then F h * G k l else 0 := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  change (∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), C k l) = _
  calc
    _ = ∑ k ∈ P, ∑ l ∈ range (n + 1), C k l := by
      symm
      apply sum_subset hSub
      intro k _ hk
      apply sum_eq_zero
      intro l _
      simp [C, weightedGramEntry, oddPrimeWindowCoeff, show k ∉ oddPrimeIndices n from hk]
    _ = ∑ k ∈ P, ∑ l ∈ P, C k l := by
      apply sum_congr rfl
      intro k _
      symm
      apply sum_subset hSub
      intro l _ hl
      simp [C, weightedGramEntry, oddPrimeWindowCoeff, show l ∉ oddPrimeIndices n from hl]
    _ = ∑ l ∈ P, ∑ k ∈ P, C k l := sum_comm
    _ = _ := by
      change (∑ l ∈ P, ∑ k ∈ P, C k l) =
        ∑ h ∈ Icc (-B) B, L h * (intervalWeightFourierMoment w h * (oddPrimeLogShift n h : ℂ)).re
      simp_rw [hShift]
      rw [hSwap]
      apply sum_congr rfl
      intro l hl
      apply sum_congr rfl
      intro k hk
      rw [hC k l hk hl, sum_ite_eq]
      by_cases h : ((k : ℤ) - (l : ℤ)) ∈ Icc (-B) B
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, hSupp _ h, zero_mul]

theorem plateauFejerGram_oddPrime_eq_shift_pair (n r M : ℕ) (J : Finset ℕ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64 * ((M : ℤ) - 1)
    plateauGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n)) =
      ∑ h ∈ Icc (-B) B, plateauLagWeight r h *
        (intervalWeightFourierMoment w h * (oddPrimeLogShift n h : ℂ)).re :=
  oddPrimeLagWeightedGram_eq n M J (plateauLagWeight r)

theorem triangularFejerGram_oddPrime_eq_shift_pair (n r M : ℕ) (J : Finset ℕ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64 * ((M : ℤ) - 1)
    triangularGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n)) =
      ∑ h ∈ Icc (-B) B, triangularLagWeight r h *
        (intervalWeightFourierMoment w h * (oddPrimeLogShift n h : ℂ)).re :=
  oddPrimeLagWeightedGram_eq n M J (triangularLagWeight r)

/-- Removing the plateau leaves the original odd-prime lag pairing with a
factor that vanishes on the entire central interval. -/
theorem oddPrimeFejerEnergy_eq_plateau_add_tail (n r M : ℕ) (J : Finset ℕ) :
    let w := shiftedFejerPowerSum M J 64
    let B : ℤ := 64 * ((M : ℤ) - 1)
    (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖ ^ 2) =
      plateauGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n)) +
        ∑ h ∈ Icc (-B) B, (1 - plateauLagWeight r h) *
          (intervalWeightFourierMoment w h * (oddPrimeLogShift n h : ℂ)).re := by
  dsimp only
  rw [integral_fejerPow64_oddPrime_eq_shift_pair, Complex.re_sum,
    plateauFejerGram_oddPrime_eq_shift_pair, ← sum_add_distrib]
  exact sum_congr rfl (fun h _ => by ring)

/-- The half bandwidth is eventually positive and still clears the
(n^{0.23}/3) threshold. -/
theorem eventually_packetBand_halfRadius_scale :
    ∀ᶠ n : ℕ in atTop,
      let r := packetBandRadius n / 2
      0 < r ∧ (n : ℝ) ^ (23 / 100 : ℝ) / 3 ≤ (r : ℝ) ∧ 2 * r ≤ packetBandRadius n := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 23 / 100)).comp hNat).eventually_ge_atTop 3
  filter_upwards [hGrow, eventually_packet_band_radius_scale] with n hn hRad
  let R := packetBandRadius n
  let r := R / 2
  have h3 : 3 ≤ R := by
    have hR : (3 : ℝ) ≤ (R : ℝ) := hn.trans hRad.1
    exact_mod_cast hR
  have hr : 0 < r := by dsimp [r]; omega
  have hHalf : R ≤ 3 * r := by dsimp [r]; omega
  have hHalfR : (R : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hHalf
  refine ⟨hr, (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr ?_, ?_⟩
  · exact hRad.1.trans (hHalfR.trans_eq (mul_comm _ _))
  · omega

/-- The remainder has only even shifts beyond the central lag cutoff. -/
noncomputable def oddPrimeFejerPlateauTail (n r M : ℕ) (J : Finset ℕ) : ℝ :=
  let w := shiftedFejerPowerSum M J 64
  let B : ℤ := 64 * ((M : ℤ) - 1)
  ∑ h ∈ (Icc (-B) B).filter (fun h => (r : ℤ) < |h| ∧ Even h),
    (1 - plateauLagWeight r h) *
      (intervalWeightFourierMoment w h * (oddPrimeLogShift n h : ℂ)).re

theorem oddPrimeFejerEnergy_eq_plateau_add_even_tail (n r M : ℕ) (J : Finset ℕ) (hr : 0 < r) :
    let w := shiftedFejerPowerSum M J 64
    (∫ t in (0 : ℝ)..1, w t * ‖oddPrimeLogSeries n t‖ ^ 2) =
      plateauGramSum n r (weightedGramEntry w (oddPrimeWindowCoeff n)) +
      oddPrimeFejerPlateauTail n r M J := by
  dsimp only
  rw [oddPrimeFejerEnergy_eq_plateau_add_tail n r M J]
  congr 1
  unfold oddPrimeFejerPlateauTail
  symm
  apply sum_subset (filter_subset _ _)
  intro h hh hNot
  by_cases hLag : (r : ℤ) < |h|
  · have hOdd := Int.not_even_iff_odd.mp (fun hEven => hNot (mem_filter.mpr ⟨hh, hLag, hEven⟩))
    rw [oddPrimeLogShift_eq_zero_of_odd n hOdd, Complex.ofReal_zero, mul_zero, Complex.zero_re, mul_zero]
  · rw [plateauLagWeight_eq_one hr (le_of_not_gt hLag), sub_self, zero_mul]

private theorem sum_oddPrimeWindowCoeff_sq (n : ℕ) :
    (∑ k ∈ range (n + 1), ‖oddPrimeWindowCoeff n k‖ ^ 2) = oddPrimeLogShift n 0 := by
  rw [oddPrimeLogShift_zero, oddPrimeIndices, sum_filter]
  apply sum_congr rfl
  intro k hk
  by_cases hp : k.Prime ∧ k ≠ 2
  · have h : k ∈ oddPrimeIndices n :=
      mem_oddPrimeIndices.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hk), hp⟩
    rw [ite_eq_left hp]
    simp only [oddPrimeWindowCoeff, h, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have h : k ∉ oddPrimeIndices n := fun h => hp (mem_filter.mp h).2
    simp only [oddPrimeWindowCoeff, h, ite_false, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), hp]

private theorem eventually_oddPrime_sliding_scale {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) ^ (-(1 / 20000) : ℝ) * oddPrimeLogShift n 0) ≤
        ε * n / (1 + Real.log n) ^ 2 := by
  let a : ℝ := min 1 (ε / 4)
  have ha : 0 < a := lt_min zero_lt_one (div_pos hε (by norm_num))
  have ha₁ : a ≤ 1 := min_le_left _ _
  have ha₄ : a ^ 4 ≤ ε / 4 := calc
    _ = a ^ 3 * a := by rw [pow_succ]
    _ ≤ (1 : ℝ) ^ 3 * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha₁ 3) ha.le
    _ ≤ _ := by simpa only [one_pow, one_mul, a] using min_le_right (1 : ℝ) (ε / 4)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_logScale_le_rpow (ε := 1 / 80000) (a := a) (by norm_num) ha]
    with n hn hlog
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let L := 1 + Real.log (n : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hL₄ : L ^ 4 ≤ (ε / 4) * (n : ℝ) ^ (1 / 20000 : ℝ) := calc
    _ ≤ (a * (n : ℝ) ^ (1 / 80000 : ℝ)) ^ 4 := pow_le_pow_left₀ hL.le hlog 4
    _ = a ^ 4 * (n : ℝ) ^ (1 / 20000 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn₀.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ha₄ (by positivity)
  have hDiag : oddPrimeLogShift n 0 ≤ 2 * (n : ℝ) * L ^ 2 :=
    (oddPrimeLogShift_zero_le n).trans <|
      mul_le_mul (by linarith only [hn₁])
        (pow_le_pow_left₀ (Real.log_natCast_nonneg n) (le_add_of_nonneg_left zero_le_one) 2)
        (sq_nonneg _) (by positivity)
  change _ ≤ ε * n / L ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ (2 * ((n : ℝ) ^ (-(1 / 20000) : ℝ) * (2 * (n : ℝ) * L ^ 2))) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hDiag (by positivity)) (by norm_num)) (sq_nonneg _)
    _ = (4 * n * (n : ℝ) ^ (-(1 / 20000) : ℝ)) * L ^ 4 := by ring
    _ ≤ (4 * n * (n : ℝ) ^ (-(1 / 20000) : ℝ)) * ((ε / 4) * (n : ℝ) ^ (1 / 20000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hL₄ (by positivity)
    _ = (ε * n) * ((n : ℝ) ^ (-(1 / 20000) : ℝ) * (n : ℝ) ^ (1 / 20000 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn₀, neg_add_cancel, Real.rpow_zero, mul_one]

/-- The plateau sum for the actual odd-prime coefficients fits an
arbitrarily small logarithmic energy budget. -/
theorem eventually_abs_oddPrime_plateauFejerGram_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        ∀ r : ℕ, 0 < r → 2 * r ≤ packetBandRadius n →
          |plateauGramSum n r (weightedGramEntry (shiftedFejerPowerSum M J 64) (oddPrimeWindowCoeff n))| ≤
            ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_abs_plateauFejerGram_le, eventually_oddPrime_sliding_scale hε]
    with n hBudget hScale
  intro M m H J hJ hPeak hNear r hr hR
  have h := hBudget H J hJ hPeak hNear r hr hR (oddPrimeWindowCoeff n)
  rw [sum_oddPrimeWindowCoeff_sq] at h
  exact h.trans hScale

/-- A logarithmic budget pays for all central lags in the genuine odd-prime
spectrum after subtracting the flat multiplier. -/
theorem eventually_oddPrimeFejerEnergy_le_plateau_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      let r := packetBandRadius n / 2
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖oddPrimeLogSeries n t‖ ^ 2) ≤
          ε * n / (1 + Real.log n) ^ 2 + oddPrimeFejerPlateauTail n r M J := by
  filter_upwards [eventually_abs_oddPrime_plateauFejerGram_le hε, eventually_packetBand_halfRadius_scale]
    with n hBudget hRadius
  intro M m r H J hJ hPeak hNear
  obtain ⟨hr, _, hRadius⟩ := hRadius
  have h := hBudget H J hJ hPeak hNear r hr hRadius
  rw [oddPrimeFejerEnergy_eq_plateau_add_even_tail n r M J hr]
  exact add_le_add ((le_abs_self _).trans h) le_rfl

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.card_slidingWindows_containing_pair
#print axioms Goldbach.PrivateResearch.sum_slidingWindows_coeff_eq
#print axioms Goldbach.PrivateResearch.triangularGramSum_eq_window_average
#print axioms Goldbach.PrivateResearch.triangularWeightedGram_nonneg_and_le
#print axioms Goldbach.PrivateResearch.eventually_triangularFejerGram_nonneg_and_le
#print axioms Goldbach.PrivateResearch.plateauLagWeight_eq_one
#print axioms Goldbach.PrivateResearch.eventually_abs_plateauFejerGram_le
#print axioms Goldbach.PrivateResearch.triangularFejerGram_oddPrime_eq_shift_pair
#print axioms Goldbach.PrivateResearch.oddPrimeFejerEnergy_eq_plateau_add_tail
#print axioms Goldbach.PrivateResearch.eventually_packetBand_halfRadius_scale
#print axioms Goldbach.PrivateResearch.oddPrimeFejerEnergy_eq_plateau_add_even_tail
#print axioms Goldbach.PrivateResearch.eventually_oddPrimeFejerEnergy_le_plateau_tail
#print axioms Goldbach.PrivateResearch.eventually_abs_oddPrime_plateauFejerGram_le
