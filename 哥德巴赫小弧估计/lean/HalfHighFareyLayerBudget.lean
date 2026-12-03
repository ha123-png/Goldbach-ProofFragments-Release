import HalfHighFareyShellCount
import HalfHighFareyShellEnergy
import SelectedDenominatorHarmonic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private theorem sum_farey_rows_eq_range (R : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ Icc 1 R, f q) = ∑ i ∈ range R, f (i + 1) := by
  have hs : Icc 1 R = Ico 1 (R + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hs, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Reduced numerators whose center lies within one inverse square root of
a half-high point of the actual dyadic packet. -/
noncomputable def selectedHalfHighNumerators (n q : ℕ) : Finset ℕ := by
  classical
  exact (range q).filter (fun a => a.Coprime q ∧ ∃ t : ℝ,
    |t - (a : ℝ) / q| ≤ 1 / Real.sqrt n ∧ (length n : ℝ) / 2 < packet (length n) t)

/-- Transfer a cardinal estimate on arbitrary finite sets of reduced centers
to the inverse-denominator sum for any family satisfying the same predicate. -/
theorem weighted_reduced_rows_of_count (R : ℕ) (A : ℕ → Finset ℕ)
    (P : ℕ × ℕ → Prop) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hA : ∀ q a, a ∈ A q → a < q ∧ a.Coprime q ∧ P (q,a))
    (hCount : ∀ K ≤ R, M ≤ (K : ℝ) → ∀ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ K ∧ z.2 < z.1 ∧ z.2.Coprime z.1) →
      (∀ z ∈ S, P z) → (S.card : ℝ) ≤ C * (K : ℝ)^2) :
    (∑ q ∈ Icc 1 R, ((A q).card : ℝ) / q) ≤ M + 2 * C * R := by
  classical
  have hTriv (q : ℕ) : ((A q).card : ℝ) ≤ (q : ℝ) := by
    have hSub : A q ⊆ range q := fun a ha => mem_range.mpr (hA q a ha).1
    exact Nat.cast_le.mpr ((card_le_card hSub).trans_eq (card_range q))
  have hPrefix (K : ℕ) (hKR : K ≤ R) (hK : M ≤ (K : ℝ)) :
      (∑ i ∈ range K, ((A (i+1)).card : ℝ)) ≤ C * (K : ℝ)^2 := by
    let rows := (Icc 1 K).sigma A
    let S := rows.map (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding
    have hData (z : ℕ × ℕ) (hz : z ∈ S) :
        1 ≤ z.1 ∧ z.1 ≤ K ∧ z.2 < z.1 ∧ z.2.Coprime z.1 ∧ P z := by
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      obtain ⟨hq, ha⟩ := mem_sigma.mp hw
      exact ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2, hA w.1 w.2 ha⟩
    rw [← sum_farey_rows_eq_range K (fun q => ((A q).card : ℝ))]
    calc
      _ = (S.card : ℝ) := by simp [S, rows, card_sigma]
      _ ≤ _ := hCount K hKR hK S (fun z hz => ⟨(hData z hz).1,
        (hData z hz).2.1, (hData z hz).2.2.1, (hData z hz).2.2.2.1⟩)
        (fun z hz => (hData z hz).2.2.2.2)
  rw [sum_farey_rows_eq_range]
  push_cast
  exact harmonic_sum_with_small_rows (fun q => ((A q).card : ℝ)) hC hM
    (fun q => Nat.cast_nonneg _) hTriv hPrefix

theorem selectedHalfHigh_harmonic_bound {n : ℕ} (hn : 4 ≤ n) (R : ℕ) :
    (∑ q ∈ Icc 1 R, ((selectedHalfHighNumerators n q).card : ℝ) / q) ≤
      (n : ℝ) ^ (1 / 4 : ℝ) + 2 * (2 * Real.exp (109 / 5)) *
        (n : ℝ) ^ (-(13 / 100) : ℝ) * R := by
  classical
  let P (z : ℕ × ℕ) := ∃ t : ℝ, |t - (z.2 : ℝ) / z.1| ≤ 1 / Real.sqrt n ∧
    (length n : ℝ) / 2 < packet (length n) t
  let C := 2 * Real.exp (109 / 5) * (n : ℝ) ^ (-(13 / 100) : ℝ)
  have h := weighted_reduced_rows_of_count R (selectedHalfHighNumerators n) P (C := C)
    (M := (n : ℝ) ^ (1 / 4 : ℝ)) (by dsimp [C]; positivity) (by positivity)
    (fun _ _ ha => ⟨mem_range.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
    (fun K _ hK S hRed hNear => (halfHigh_farey_card_le_of_near_halfHigh hn hK S hRed hNear).trans_eq
      (by dsimp only [C]; ring))
  exact h.trans_eq (by dsimp only [C]; ring)

/-- A height bound is needed only on the intersection being integrated.
The arc halfwidth at denominator q is δ/q. -/
theorem frozenHalfHigh_farey_layer_energy {n R : ℕ} (hn : 4 ≤ n) {δ Y : ℝ}
    (hδ : 0 ≤ δ) (hδMax : δ ≤ 1 / Real.sqrt n) (hY : 0 ≤ Y) {D : Set ℝ}
    (hD : MeasurableSet D) (hI : D ⊆ Set.Icc 0 1)
    (hHalf : ∀ t ∈ D, (length n : ℝ) / 2 < packet (length n) t)
    (hArc : ∀ t ∈ D, ∃ q ∈ Icc 1 R, ∃ a ∈ range q, a.Coprime q ∧
      t ∈ orbitArc q a (δ / q))
    (hPoint : ∀ t ∈ D, ‖frozenPrimeSpectrum n t‖^2 ≤ Y) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ 2 * Y * δ *
      ((n : ℝ) ^ (1 / 4 : ℝ) + 2 * (2 * Real.exp (109 / 5)) *
        (n : ℝ) ^ (-(13 / 100) : ℝ) * R) := by
  classical
  let A := selectedHalfHighNumerators n
  have hCover (t : ℝ) (ht : t ∈ D) :
      ∃ q ∈ Icc 1 R, ∃ a ∈ A q, t ∈ orbitArc q a (δ / q) := by
    obtain ⟨q, hq, a, ha, hc, hmem⟩ := hArc t ht
    have hqOne : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hq).1
    have hdist : |t - (a : ℝ) / q| ≤ δ / q :=
      abs_le.mpr ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩
    have hsmall : δ / (q : ℝ) ≤ δ := (div_le_iff₀ (zero_lt_one.trans_le hqOne)).mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hqOne hδ)
    exact ⟨q, hq, a, mem_filter.mpr ⟨ha, hc, t, hdist.trans (hsmall.trans hδMax), hHalf t ht⟩, hmem⟩
  have h := frozenPrimeEnergy_farey_rows_le hD hI (Icc 1 R) A (fun q => δ / q)
    hY (fun _ _ => div_nonneg hδ (Nat.cast_nonneg _)) hCover hPoint
  have hw : (∑ q ∈ Icc 1 R, δ / (q:ℝ) * ((A q).card : ℝ)) =
      δ * (∑ q ∈ Icc 1 R, ((A q).card : ℝ) / q) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hw, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (selectedHalfHigh_harmonic_bound hn R)
    (mul_nonneg (mul_nonneg (by norm_num) hY) hδ))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.selectedHalfHigh_harmonic_bound
#print axioms Goldbach.PrivateResearch.frozenHalfHigh_farey_layer_energy

