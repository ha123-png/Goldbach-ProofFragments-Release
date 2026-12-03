import FejerParityCenterModel
import SlidingFejerLagWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

private theorem triangularLagWeight_eq_zero_of_le_abs {R : ℕ} {h : ℤ} (hh : (R : ℤ) ≤ |h|) :
    triangularLagWeight R h = 0 := by
  have hh' : (R : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast hh
  rw [triangularLagWeight, max_eq_left (sub_nonpos.mpr hh'), zero_div]

private theorem fejerPairCount_eq_toNat (n : ℕ) (h : ℤ) :
    fejerPairCount n h = ((n : ℤ) - |h|).toNat := by
  let S := Icc (max 0 (-h)) (min ((n : ℤ) - 1) ((n : ℤ) - 1 - h))
  unfold fejerPairCount
  calc
    _ = S.card := by
      apply Finset.card_nbij' (fun z : ℕ × ℕ => (z.2 : ℤ)) (fun l : ℤ => ((l + h).toNat, l.toNat))
      · rintro ⟨k, l⟩ hz
        change (k, l) ∈ (range n ×ˢ range n).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h) at hz
        change (l : ℤ) ∈ S
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S, Finset.mem_Icc] at hz ⊢
        omega
      · intro l hl
        change l ∈ S at hl
        change ((l + h).toNat, l.toNat) ∈
          (range n ×ˢ range n).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S, Finset.mem_Icc] at hl ⊢
        omega
      · rintro ⟨k, l⟩ hz
        change (k, l) ∈ (range n ×ˢ range n).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h) at hz
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
        change (((l : ℤ) + h).toNat, (l : ℤ).toNat) = (k, l)
        rw [show (l : ℤ) + h = (k : ℤ) by omega, Int.toNat_natCast, Int.toNat_natCast]
      · intro l hl
        change l ∈ S at hl
        simp only [S, Finset.mem_Icc] at hl
        change (l.toNat : ℤ) = l
        omega
    _ = _ := by
      rw [Int.card_Icc]
      congr 1
      rcases le_total 0 h with hh | hh
      · rw [max_eq_left (by omega), min_eq_right (by omega), abs_of_nonneg hh]
        ring
      · rw [max_eq_right (by omega), min_eq_left (by omega), abs_of_nonpos hh]
        ring

private theorem conj_integerFourierPhase (h : ℤ) (x : ℝ) :
    conj (integerFourierPhase h x) = integerFourierPhase (-h) x := by
  simp only [integerFourierPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem conj_intervalWeightFourierMoment (w : ℝ → ℝ) (h : ℤ) :
    conj (intervalWeightFourierMoment w h) = intervalWeightFourierMoment w (-h) := by
  simp only [intervalWeightFourierMoment, intervalIntegral, map_sub, ← integral_conj,
    map_mul, Complex.conj_ofReal, conj_integerFourierPhase]

private theorem phase_center_product (k l : ℕ) (x : ℝ) :
    integerFourierPhase (-(k : ℤ)) x * conj (integerFourierPhase (-(l : ℤ)) x) =
      integerFourierPhase (-((k : ℤ) - (l : ℤ))) x := by
  rw [conj_integerFourierPhase, integerFourierPhase, integerFourierPhase, integerFourierPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A tapered lag pairing with the exact physical overlap of `n` frequencies. -/
noncomputable def taperedCenterPhasePair (n : ℕ) (B : ℤ) (w : ℝ → ℝ) (T : ℤ → ℝ) (x : ℝ) : ℂ :=
  ∑ h ∈ Icc (-B) B, (T h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
    (intervalWeightFourierMoment w h * integerFourierPhase (-h) x))

/-- The taper is the same sliding-window multiplier used for the actual
polynomial. A zero at the last endpoint gives exactly `n - |h|`. -/
theorem triangular_centerPhasePair_eq_weightedGram {n R : ℕ} (hRn : R ≤ n)
    (B : ℤ) (w : ℝ → ℝ) (hBand : ∀ h : ℤ, B < |h| → intervalWeightFourierMoment w h = 0) (x : ℝ) :
    taperedCenterPhasePair n B w (triangularLagWeight R) x =
      (triangularGramSum n R (weightedGramEntry w
        (fun k => if k < n then integerFourierPhase (-(k : ℤ)) x else 0)) : ℂ) := by
  let c (k : ℕ) := if k < n then integerFourierPhase (-(k : ℤ)) x else 0
  let U (k l : ℕ) := (triangularLagWeight R ((k : ℤ) - (l : ℤ)) : ℂ) *
    (c k * conj (c l) * intervalWeightFourierMoment w ((k : ℤ) - (l : ℤ)))
  let f (h : ℤ) := (triangularLagWeight R h : ℂ) *
    (intervalWeightFourierMoment w h * integerFourierPhase (-h) x)
  let g (h : ℤ) := (triangularLagWeight R h : ℂ) * (((n : ℂ) - (↑|h| : ℂ)) *
    (intervalWeightFourierMoment w h * integerFourierPhase (-h) x))
  let d (p : ℕ × ℕ) := (p.1 : ℤ) - (p.2 : ℤ)
  let S := Icc (-B) B
  have hMap : ∀ p ∈ range n ×ˢ range n, d p ∈ fejerModes n := by
    rintro ⟨k, l⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [d, fejerModes, Finset.mem_Icc]
    omega
  have hS₀ (h : ℤ) (hh : h ∉ S) : g h = 0 := by
    have hh' : B < |h| := lt_of_not_ge (fun hb => hh (Finset.mem_Icc.mpr (abs_le.mp hb)))
    simp only [g, hBand h hh', zero_mul, mul_zero]
  have hS₁ (h : ℤ) (hh : h ∉ fejerModes n) : g h = 0 := by
    have hh' : (n : ℤ) ≤ |h| := by
      by_contra! ht
      apply hh
      simp only [fejerModes, Finset.mem_Icc]
      have h' := abs_le.mp (show |h| ≤ (n : ℤ) - 1 by omega)
      omega
    have hhR : (R : ℤ) ≤ |h| := (Int.ofNat_le.mpr hRn).trans hh'
    simp only [g, triangularLagWeight_eq_zero_of_le_abs hhR, Complex.ofReal_zero, zero_mul]
  have hMode : (∑ h ∈ S, g h) = ∑ h ∈ fejerModes n, g h := by
    calc
      _ = ∑ h ∈ S ∩ fejerModes n, g h :=
        (Finset.sum_subset Finset.inter_subset_left (fun h hh hnot =>
          hS₁ h (fun hmode => hnot (Finset.mem_inter.mpr ⟨hh, hmode⟩)))).symm
      _ = _ := Finset.sum_subset Finset.inter_subset_right (fun h hh hnot =>
        hS₀ h (fun hS => hnot (Finset.mem_inter.mpr ⟨hS, hh⟩)))
  have hExpand : (∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), U k l) = ∑ h ∈ S, g h := by
    rw [Finset.sum_range_succ]
    simp only [U, c, lt_irrefl, ite_false, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    have hShort (k : ℕ) (hk : k ∈ range n) :
        (∑ l ∈ range (n + 1), U k l) = ∑ l ∈ range n, f (d (k, l)) := by
      rw [Finset.sum_range_succ]
      have hn : U k n = 0 := by simp [U, c]
      rw [hn, add_zero]
      apply Finset.sum_congr rfl
      intro l hl
      simp only [U, c, ite_eq_left (Finset.mem_range.mp hk), ite_eq_left (Finset.mem_range.mp hl),
        phase_center_product, f, d]
      ring
    change (∑ k ∈ range n, ∑ l ∈ range (n + 1), U k l) = _
    calc
      _ = ∑ k ∈ range n, ∑ l ∈ range n, f (d (k, l)) := Finset.sum_congr rfl hShort
      _ = ∑ p ∈ range n ×ˢ range n, f (d p) := by rw [Finset.sum_product]
      _ = ∑ h ∈ fejerModes n, ∑ p ∈ (range n ×ˢ range n).filter (fun p => d p = h), f h :=
        (Finset.sum_fiberwise_of_maps_to' hMap f).symm
      _ = ∑ h ∈ fejerModes n, g h := by
        apply Finset.sum_congr rfl
        intro h hh
        have hAbs : |h| ≤ (n : ℤ) - 1 := by
          simp only [fejerModes, Finset.mem_Icc] at hh
          exact abs_le.mpr (by omega)
        have hCount : (fejerPairCount n h : ℂ) = (n : ℂ) - (↑|h| : ℂ) := by
          rw [fejerPairCount_eq_toNat, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
          push_cast
          rfl
        rw [Finset.sum_const, nsmul_eq_mul]
        change (fejerPairCount n h : ℂ) * f h = _
        rw [hCount]
        dsimp only [f, g]
        ring
      _ = _ := hMode.symm
  have hReal : conj (taperedCenterPhasePair n B w (triangularLagWeight R) x) =
      taperedCenterPhasePair n B w (triangularLagWeight R) x := by
    change conj (∑ h ∈ S, g h) = ∑ h ∈ S, g h
    rw [map_sum]
    apply Finset.sum_nbij' (fun h : ℤ => -h) (fun h : ℤ => -h)
    · intro h hh
      simp only [S, Finset.mem_Icc] at hh ⊢
      omega
    · intro h hh
      simp only [S, Finset.mem_Icc] at hh ⊢
      omega
    · exact fun h _ => neg_neg h
    · exact fun h _ => neg_neg h
    · intro h _
      simp only [g, triangularLagWeight, Int.cast_neg, abs_neg, map_mul, Complex.conj_ofReal,
        map_sub, Complex.conj_natCast, map_intCast, conj_intervalWeightFourierMoment,
        conj_integerFourierPhase]
  rw [← Complex.conj_eq_iff_re.mp hReal]
  apply congrArg Complex.ofReal
  change (∑ h ∈ S, g h).re = _
  rw [← hExpand]
  simp only [Complex.re_sum, triangularGramSum, weightedGramEntry, U, c, Complex.re_ofReal_mul]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.triangular_centerPhasePair_eq_weightedGram
