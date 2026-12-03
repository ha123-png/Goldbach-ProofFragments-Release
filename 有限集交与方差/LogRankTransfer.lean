import Mathlib

open scoped BigOperators

namespace Conjectures.LogRank

/- The frozen statements are from goldbach-proofs at 55253bae, in
   research/problems.json under L-log-rank-adjacent-variance and
   L-log-rank-spectral-detection. The registry credits these source files:
   https://github.com/CGandGameEngineLearner/log-rank-spectral-hls/blob/20a856deb2a227f68f88f9e68193937e032ea11e/formal/AffineSectionLogRank/Variance.lean
   https://github.com/CGandGameEngineLearner/log-rank-spectral-hls/blob/20a856deb2a227f68f88f9e68193937e032ea11e/formal/AffineSectionLogRank/DeterministicSpectralSparseHLS.lean

   The proof below reuses the centering algebra from the local toolkit's
   GoldbachCircleToolkit.fejerGram_sub_mean_sq in FejerSamplingKit.lean.
   Specializing that algebra to a finite set avoids an enumeration by
   consecutive integers and makes this file independent of the Fourier toolkit. -/

private theorem sum_sub_sq_expand {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ x ∈ s, (f x - c) ^ 2) =
      (∑ x ∈ s, (f x) ^ 2) - (2 * c) * (∑ x ∈ s, f x) + (s.card : ℝ) * c ^ 2 := by
  simp_rw [show ∀ x, (f x - c) ^ 2 = (f x) ^ 2 - (2 * c) * f x + c ^ 2 from
    fun _ => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]

private theorem sum_sq_about_mean_le {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) (c : ℝ) :
    let mean := (∑ x ∈ s, f x) / (s.card : ℝ)
    (∑ x ∈ s, (f x - mean) ^ 2) ≤ ∑ x ∈ s, (f x - c) ^ 2 := by
  let mean := (∑ x ∈ s, f x) / (s.card : ℝ)
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hmean : (∑ x ∈ s, f x) = (s.card : ℝ) * mean := by
    dsimp only [mean]
    field_simp [hcard.ne'] <;> ring
  change (∑ x ∈ s, (f x - mean) ^ 2) ≤ ∑ x ∈ s, (f x - c) ^ 2
  calc
    (∑ x ∈ s, (f x - mean) ^ 2) ≤
        (∑ x ∈ s, (f x - mean) ^ 2) + (s.card : ℝ) * (c - mean) ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg hcard.le (sq_nonneg _))
    _ = ∑ x ∈ s, (f x - c) ^ 2 := by
      rw [sum_sub_sq_expand s f mean, sum_sub_sq_expand s f c, hmean]
      ring

theorem AdjacentVariance :
    ∀ (n : ℕ) (A : Finset (Fin n)) (Y : Finset (Finset (Fin n))) (a : ℤ),
      let adj := fun (A B : Finset (Fin n)) (a : ℤ) =>
        ((A ∩ B).card : ℤ) = a ∨ ((A ∩ B).card : ℤ) = a + 1
      let varY := fun (A : Finset (Fin n)) =>
        let f := fun B : Finset (Fin n) => ((A ∩ B).card : ℝ)
        let avg := Finset.sum Y f / (Y.card : ℝ)
        Finset.sum Y (fun B => (f B - avg) ^ 2) / (Y.card : ℝ)
      Y.Nonempty → (∀ B ∈ Y, adj A B a) → varY A ≤ 1 / 4 := by
  classical
  intro n A Y a
  dsimp only
  intro hY hAdj
  let f (B : Finset (Fin n)) : ℝ := (A ∩ B).card
  let mean := (∑ B ∈ Y, f B) / (Y.card : ℝ)
  let c : ℝ := (a : ℝ) + 1 / 2
  have hcard : 0 < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hY
  have hmidpoint (B : Finset (Fin n)) (hB : B ∈ Y) : (f B - c) ^ 2 = 1 / 4 := by
    rcases hAdj B hB with h | h
    · have hf : f B = (a : ℝ) := by
        dsimp only [f]
        exact_mod_cast h
      rw [hf]
      dsimp only [c]
      ring
    · have hf : f B = (a : ℝ) + 1 := by
        dsimp only [f]
        exact_mod_cast h
      rw [hf]
      dsimp only [c]
      ring
  change (∑ B ∈ Y, (f B - mean) ^ 2) / (Y.card : ℝ) ≤ 1 / 4
  calc
    (∑ B ∈ Y, (f B - mean) ^ 2) / (Y.card : ℝ) ≤
        (∑ B ∈ Y, (f B - c) ^ 2) / (Y.card : ℝ) :=
      div_le_div_of_nonneg_right (sum_sq_about_mean_le Y f hY c) hcard.le
    _ = 1 / 4 := by
      rw [Finset.sum_congr rfl hmidpoint, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard.ne'] <;> ring

theorem SpectralDetection :
    ∀ (n : ℕ) (Y : Finset (Finset (Fin n))) (l : ℝ),
      4 ≤ n → Y.Nonempty →
      let adj := fun (A B : Finset (Fin n)) (a : ℤ) =>
        ((A ∩ B).card : ℤ) = a ∨ ((A ∩ B).card : ℤ) = a + 1
      let detects := fun (Y : Finset (Finset (Fin n))) =>
        ∀ A : Finset (Fin n), 2 ≤ A.card → A.card + 2 ≤ n → ∀ a : ℤ, ∃ B ∈ Y, ¬ adj A B a
      let varY := fun (A : Finset (Fin n)) =>
        let f := fun B : Finset (Fin n) => ((A ∩ B).card : ℝ)
        let avg := Finset.sum Y f / (Y.card : ℝ)
        Finset.sum Y (fun B => (f B - avg) ^ 2) / (Y.card : ℝ)
      (n : ℝ) / (8 * ((n : ℝ) - 2)) < l →
      (∀ A : Finset (Fin n), l * (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ)) / (n : ℝ) ≤
        varY A) → detects Y := by
  classical
  intro n Y l hn hY
  dsimp only
  intro hl hvar A hA hAn a
  by_contra hnone
  have hadj : ∀ B ∈ Y, ((A ∩ B).card : ℤ) = a ∨ ((A ∩ B).card : ℤ) = a + 1 := by
    intro B hB
    by_contra h
    exact hnone ⟨B, hB, h⟩
  have hupper := AdjacentVariance n A Y a hY hadj
  have hlower := hvar A
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hden : 0 < 8 * ((n : ℝ) - 2) := mul_pos (by norm_num) (by linarith)
  have hlpos : 0 < l := lt_trans (div_pos hnpos hden) hl
  have hthreshold := (div_lt_iff₀ hden).mp hl
  have hleft : 0 ≤ (A.card : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hA)
  have hright : 0 ≤ (n : ℝ) - (A.card : ℝ) - 2 := by
    have hAnR : (A.card : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hAn
    linarith
  have hsize : 2 * ((n : ℝ) - 2) ≤ (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ)) := by
    nlinarith only [mul_nonneg hleft hright]
  have hscaled := mul_le_mul_of_nonneg_left hsize hlpos.le
  have hstrict : (1 : ℝ) / 4 < l * (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ)) / (n : ℝ) := by
    apply (lt_div_iff₀ hnpos).mpr
    nlinarith only [hscaled, hthreshold]
  exact (not_lt_of_ge (le_trans hlower hupper)) hstrict

end Conjectures.LogRank
