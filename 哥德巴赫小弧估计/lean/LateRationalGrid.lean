import RamanujanModelTail

open Finset

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/- The odd shifted estimate and cofactor decomposition are reused from
   RamanujanModelTail.lean
   (SHA-256 b1c2bcb781277e779cf65fdf8c36de81540411ea0f86bd6747603ab2b404f83f),
   with ShiftedPacketGrid providing the shifted-grid estimate. -/

/-- On an odd grid the dyadic dilation changes only the common real shift. -/
theorem sum_late_dilated_odd_grid_eq {r : ℕ} (hr : 0 < r) (hOdd : r.Coprime 2)
    (j : ℕ) {f : ℝ → ℝ} (hf : Function.Periodic f 1) (β : ℝ) :
    (∑ a ∈ range r, f ((2 : ℝ) ^ j * ((a : ℝ) / r + β))) =
      ∑ a ∈ range r, f ((a : ℝ) / r + (2 : ℝ) ^ j * β) := by
  let g (u : ℝ) := f (u + (2 : ℝ) ^ j * β)
  have hg : Function.Periodic g 1 := by
    intro u
    unfold g
    rw [show u + 1 + (2 : ℝ) ^ j * β = (u + (2 : ℝ) ^ j * β) + 1 by ring, hf]
  simpa only [g, Nat.cast_pow, Nat.cast_ofNat, mul_add] using
    sum_periodic_coprime_grid hr (hOdd.pow_right j) hg

/-- Transfer an odd-grid count to the entire grid with any positive cofactor.
The bound on the smaller grid must be uniform in the real shift. -/
theorem sum_late_dilated_grid_le_of_odd_factor {b r : ℕ} (hb : 0 < b) (hr : 0 < r)
    (hOdd : r.Coprime 2) (j : ℕ) {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    {C : ℝ} (hCount : ∀ γ : ℝ, (∑ a ∈ range r, f ((a : ℝ) / r + γ)) ≤ (r : ℝ) * C)
    (β : ℝ) :
    (∑ a ∈ range (b * r), f ((2 : ℝ) ^ j * ((a : ℝ) / ((b * r : ℕ) : ℝ) + β))) ≤
      ((b * r : ℕ) : ℝ) * C := by
  apply shifted_grid_count_le_of_cofactor hb hr (fun u => f ((2 : ℝ) ^ j * u)) _ β
  intro γ
  rw [sum_late_dilated_odd_grid_eq hr hOdd j hf]
  exact hCount _

/-- The late packet can use the short-block grid estimate at its own length,
without altering the original cutoff or the displacement interval. -/
theorem late_shifted_packet_grid_average_le_of_odd_factor
    {s b r block : ℕ} (hb : 0 < b) (hr : 0 < r) (hOdd : r.Coprime 2)
    (hBlock : 0 < block) (hBlocks : 24 ≤ s / block)
    (hGrid : 16 * (2 : ℝ) ^ block ≤ r) (j : ℕ)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hBound : ∀ t, f t ≤ 1)
    (hLow : ∀ t, packet s t ≤ (s : ℝ) / 2 - 2 → f t ≤ 0) (β : ℝ) :
    (∑ a ∈ range (b * r), f ((2 : ℝ) ^ j * ((a : ℝ) / ((b * r : ℕ) : ℝ) + β))) ≤
      ((b * r : ℕ) : ℝ) * (24 * Real.exp (3 / 50 - (block : ℝ) / 250)) := by
  apply sum_late_dilated_grid_le_of_odd_factor hb hr hOdd j hf _ β
  intro γ
  have h := (div_le_iff₀ (Nat.cast_pos.mpr hr : (0 : ℝ) < r)).mp
    (odd_shifted_packet_grid_average_le hr hOdd hBlock hBlocks hGrid γ le_rfl f hBound hLow)
  simpa only [zero_add, mul_comm] using h

private theorem late_grid_count_le_of_odd_factor {N b r s : ℕ}
    (hb : 0 < b) (hr : 2 ^ 48 ≤ r) (hrN : r ≤ N) (hOdd : r.Coprime 2)
    (hLength : length N = s) (j : ℕ)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hBound : ∀ t, f t ≤ 1)
    (hLow : ∀ t, packet s t ≤ (s : ℝ) / 2 - 2 → f t ≤ 0) (β : ℝ) :
    (∑ a ∈ range (b * r), f ((2 : ℝ) ^ j * ((a : ℝ) / ((b * r : ℕ) : ℝ) + β))) ≤
      24 * Real.exp 1 * ((b * r : ℕ) : ℝ) * (r : ℝ) ^ (-(1 / 12000) : ℝ) := by
  have hr0 : 0 < r := by omega
  have hLowN : ∀ t, packet (length N) t ≤ (length N : ℝ) / 2 - 2 → f t ≤ 0 := by
    simpa only [hLength] using hLow
  calc
    _ ≤ ((b * r : ℕ) : ℝ) * (24 * Real.exp 1 * (r : ℝ) ^ (-(1 / 12000) : ℝ)) := by
      apply sum_late_dilated_grid_le_of_odd_factor hb hr0 hOdd j hf _ β
      intro γ
      calc
        _ ≤ 24 * Real.exp 1 * (r : ℝ) * (r : ℝ) ^ (-(1 / 12000) : ℝ) := by
          simpa only [one_mul] using
            shifted_packet_grid_count_le_of_odd_factor (b := 1) Nat.one_pos hr hrN hOdd f
              hBound hLowN γ
        _ = _ := by ring
    _ = _ := by ring

private theorem late_rpow_mul_eq (x : ℝ) (hx : 0 < x) :
    x * x ^ (-(1 / 12000) : ℝ) = x ^ (1 - 1 / 12000 : ℝ) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]

/-- The squarefree denominator count retains the original numerator grid
and the original displacement `β`. The length parameter `N` is used only
to match the shorter packet and bound the odd factor. -/
theorem squarefree_shifted_late_packet_grid_count_le {N q s : ℕ}
    (hq : 2 ^ 49 ≤ q) (hqN : q ≤ N) (hSq : Squarefree q)
    (hLength : length N = s) (j : ℕ)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hBound : ∀ t, f t ≤ 1)
    (hLow : ∀ t, packet s t ≤ (s : ℝ) / 2 - 2 → f t ≤ 0) (β : ℝ) :
    (∑ a ∈ range q, f ((2 : ℝ) ^ j * ((a : ℝ) / q + β))) ≤
      48 * Real.exp 1 * (q : ℝ) ^ (1 - 1 / 12000 : ℝ) := by
  by_cases hOdd : q.Coprime 2
  · have hCount := late_grid_count_le_of_odd_factor (b := 1) Nat.one_pos
      (by omega : 2 ^ 48 ≤ q) hqN hOdd hLength j hf hBound hLow β
    have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [one_mul] at hCount
    rw [mul_assoc (24 * Real.exp 1), late_rpow_mul_eq _ hq0] at hCount
    have h48 : 24 * Real.exp 1 ≤ 48 * Real.exp 1 :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
    exact hCount.trans (mul_le_mul_of_nonneg_right h48 (Real.rpow_nonneg hq0.le _))
  · have hEven : 2 ∣ q := by
      by_contra hn
      exact hOdd ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm)
    obtain ⟨r, rfl⟩ := hEven
    have hr : 2 ^ 48 ≤ r := by omega
    have hrN : r ≤ N := by omega
    have hrOdd : r.Coprime 2 := (Nat.coprime_of_squarefree_mul hSq).symm
    have hr0 : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hCount := late_grid_count_le_of_odd_factor (b := 2) Nat.two_pos hr hrN hrOdd
      hLength j hf hBound hLow β
    have hPower : (r : ℝ) ^ (1 - 1 / 12000 : ℝ) ≤
        ((2 * r : ℕ) : ℝ) ^ (1 - 1 / 12000 : ℝ) :=
      Real.rpow_le_rpow hr0.le (by exact_mod_cast (show r ≤ 2 * r by omega)) (by norm_num)
    calc
      _ ≤ 24 * Real.exp 1 * ((2 * r : ℕ) : ℝ) * (r : ℝ) ^ (-(1 / 12000) : ℝ) := hCount
      _ = 48 * Real.exp 1 * (r : ℝ) ^ (1 - 1 / 12000 : ℝ) := by
        rw [← late_rpow_mul_eq _ hr0]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPower (by positivity)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_late_dilated_odd_grid_eq
#print axioms Goldbach.PrivateResearch.late_shifted_packet_grid_average_le_of_odd_factor
#print axioms Goldbach.PrivateResearch.squarefree_shifted_late_packet_grid_count_le
