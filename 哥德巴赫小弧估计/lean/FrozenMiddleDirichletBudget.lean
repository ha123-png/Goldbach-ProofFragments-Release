import FrozenThinDirichletCells

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem dirichletCell_real_length {M q a : ℕ} (hq : 0 < q) :
    volume.real (dirichletCell M (q,a)) = 2 / (((M : ℝ) + 1) * (q : ℝ)) := by
  let ρ := 1 / (((M : ℝ) + 1) * (q : ℝ))
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hInt : dirichletCell M (q,a) = Set.Icc ((a : ℝ) / q - ρ) ((a : ℝ) / q + ρ) := by
    ext t
    simp only [dirichletCell, ρ, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  rw [hInt, Real.volume_real_Icc_of_le (by linarith only [hρ])]
  dsimp [ρ]
  ring

/-- Exact n-scale Dirichlet cells whose denominators are between P and n/P
fit a thin portion of the coarser Dirichlet cover. -/
theorem frozen_middle_dirichlet_cells_energy_le {n P : ℕ} (hn : 0 < n) (hP : 0 < P)
    (Z : Finset (ℕ × ℕ))
    (hZ : ∀ z ∈ Z, P < z.1 ∧ z.1 ≤ n / P ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1) :
    (∑ z ∈ Z, ∫ t in dirichletCell n z, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
      (2 * (2 + 8 * Real.pi) / (P : ℝ)) * (Real.log 4 * n * Real.log n) := by
  by_cases hEmpty : Z = ∅
  · rw [hEmpty, sum_empty]
    positivity
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPR : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  let Y := n / P
  let η := ((Y : ℝ) + 1) / ((n : ℝ) + 1)
  let W := 2 / (((Y : ℝ) + 1) * (P : ℝ))
  have hYn : Y ≤ n := Nat.div_le_self n P
  have hPn : P ≤ n := by
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    exact ((hZ z hz).1.le.trans (hZ z hz).2.1).trans hYn
  have hM (z : ℕ × ℕ) (hz : z ∈ Z) :
      0 < z.1 ∧ z.1 ≤ Y ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1 := by
    obtain ⟨hPq,hqY,haq,hcop⟩ := hZ z hz
    have hq1 : 1 < z.1 := by omega
    have ha1 : 1 ≤ z.2 := by
      by_contra! h
      have ha0 : z.2 = 0 := by omega
      have hq : z.1 = 1 := by simpa [ha0] using hcop
      omega
    have halt : z.2 < z.1 := by
      by_contra! h
      have he : z.2 = z.1 := le_antisymm haq h
      have hq : z.1 = 1 := by simpa [he] using hcop
      omega
    exact ⟨(zero_lt_one.trans hq1),hqY,ha1,halt,hcop⟩
  have hWidth (z : ℕ × ℕ) (hz : z ∈ Z) :
      2 / (((Y : ℝ) + 1) * (z.1 : ℝ)) ≤ W := by
    have hPq : (P : ℝ) ≤ (z.1 : ℝ) := Nat.cast_le.mpr (hZ z hz).1.le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hPq (by positivity))
  have hParts (z : ℕ × ℕ) (hz : z ∈ Z) :
      MeasurableSet (dirichletCell n z) ∧ dirichletCell n z ⊆ dirichletCell Y z ∧
        volume.real (dirichletCell n z) ≤ η * (2 / (((Y : ℝ) + 1) * (z.1 : ℝ))) := by
    rcases z with ⟨q,a⟩
    have hq := (hM (q,a) hz).1
    have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    refine ⟨measurable_dirichletCell n (q,a), ?_, ?_⟩
    · intro t ht
      have ht' : |t - (a : ℝ) / q| ≤ 1 / (((n : ℝ) + 1) * q) := ht
      exact ht'.trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hYn : (Y : ℝ) ≤ n)
          (le_refl (1 : ℝ))) hqR.le))
    · rw [dirichletCell_real_length hq]
      dsimp [η]
      apply le_of_eq
      field_simp
  have h := frozen_thin_dirichlet_cells_energy_le_chebyshev (M := Y) hn Z (dirichletCell n)
    hM (η := η) (W := W) (by dsimp [η]; positivity) (by dsimp [W]; positivity) hWidth hParts
  have hFactor : (2 * η) * (1 + W * (4 * Real.pi * n)) =
      2 * (((Y : ℝ) + 1) + 8 * Real.pi * n / P) / ((n : ℝ) + 1) := by
    dsimp [η,W]
    field_simp [hPR.ne']
    ring
  rw [hFactor] at h
  have hY : (Y : ℝ) ≤ (n : ℝ) / (P : ℝ) := by
    apply (le_div_iff₀ hPR).mpr
    exact_mod_cast Nat.div_mul_le_self n P
  have hNP : 1 ≤ (n : ℝ) / (P : ℝ) :=
    (le_div_iff₀ hPR).mpr (by simpa only [one_mul] using Nat.cast_le.mpr hPn)
  have hNum : ((Y : ℝ) + 1) + 8 * Real.pi * n / P ≤ (2 + 8 * Real.pi) * ((n : ℝ) / P) := by
    calc
      _ ≤ 2 * ((n : ℝ) / P) + 8 * Real.pi * n / P :=
        add_le_add (by linarith only [hY,hNP]) le_rfl
      _ = _ := by ring
  have hnFrac : (n : ℝ)/((n : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hFactorLe : 2 * (((Y : ℝ) + 1) + 8 * Real.pi * n / P) / ((n : ℝ) + 1) ≤
      2 * (2 + 8 * Real.pi) / (P : ℝ) := by
    calc
      _ ≤ 2 * ((2 + 8 * Real.pi) * ((n : ℝ) / P)) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNum (by norm_num)) (by positivity)
      _ = (2 * (2 + 8 * Real.pi) / (P : ℝ)) * ((n : ℝ)/((n : ℝ)+1)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hnFrac
  exact h.trans (mul_le_mul_of_nonneg_right hFactorLe (by positivity))

/-- Every middle denominator contributes a negligible combined frozen integral.
The finite family can contain all reduced centers between the two cutoffs. -/
theorem eventually_frozen_middle_dirichlet_cells_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let P := (Nat.log 2 (n + 2)) ^ 4
      ∀ Z : Finset (ℕ × ℕ),
        (∀ z ∈ Z, P < z.1 ∧ z.1 ≤ n / P ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1) →
        (∑ z ∈ Z, ∫ t in dirichletCell n z, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
          ε * (n : ℝ) / (1 + Real.log n) ^ (2 : ℕ) := by
  let C : ℝ := 162 * (2 + 8 * Real.pi) * Real.log 4
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrow := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (C/ε)
  filter_upwards [eventually_ge_atTop (1 : ℕ),hGrow] with n hn hGrowth
  intro P Z hZ
  let k := Nat.log 2 (n + 2)
  let L := 1 + Real.log (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog₀ : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hL : 0 < L := by dsimp only [L]; positivity
  have hk : 1 ≤ k := by
    apply Nat.le_log_of_pow_le (by decide : (1 : ℕ) < 2)
    omega
  have hP : 0 < P := pow_pos (zero_lt_one.trans_le hk) 4
  have hPR : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hlogk : Real.log (n : ℝ) ≤ (k : ℝ) + 1 := by
    have hExp : (n : ℝ) + 2 < (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : (1 : ℕ) < 2) (n + 2)
    have hw := Real.log_lt_log (by positivity) hExp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hw
    have h2 : Real.log (2 : ℝ) ≤ 1 := by linarith only [Real.log_two_lt_d9]
    exact (Real.log_le_log hnR (by linarith)).trans
      (hw.le.trans (mul_le_of_le_one_right (by positivity) h2))
  have hLk : L ≤ 3 * (k : ℝ) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    dsimp only [L]
    linarith only [hlogk,hkR]
  have hPow : L ^ (4 : ℕ) ≤ 81 * (P : ℝ) := by
    refine (pow_le_pow_left₀ hL.le hLk 4).trans_eq ?_
    rw [mul_pow]
    have he : (P : ℝ) = (k : ℝ) ^ (4 : ℕ) := by exact_mod_cast (show P = k ^ 4 from rfl)
    rw [he]
    norm_num
  have hInv : 1 / (P : ℝ) ≤ 81 / L ^ (4 : ℕ) :=
    (div_le_div_iff₀ hPR (pow_pos hL 4)).mpr (by simpa only [one_mul] using hPow)
  have hLogL : Real.log (n : ℝ) ≤ L := le_add_of_nonneg_left zero_le_one
  have hC : C ≤ ε * L := by
    have hh : C ≤ Real.log (n : ℝ) * ε := (div_le_iff₀ hε).mp hGrowth
    rw [mul_comm ε]
    exact hh.trans (mul_le_mul_of_nonneg_right hLogL hε.le)
  have h := frozen_middle_dirichlet_cells_energy_le (zero_lt_one.trans_le hn) hP Z hZ
  calc
    _ ≤ (2 * (2 + 8 * Real.pi) / (P : ℝ)) * (Real.log 4 * n * Real.log n) := h
    _ = (2 * (2 + 8 * Real.pi) * Real.log 4 * n) *
        ((1 / (P : ℝ)) * Real.log n) := by ring
    _ ≤ (2 * (2 + 8 * Real.pi) * Real.log 4 * n) * ((81 / L ^ (4 : ℕ)) * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hInv hLogL hlog₀ (by positivity)) (by positivity)
    _ = C * n / L ^ (3 : ℕ) := by dsimp [C]; field_simp [hL.ne']; ring
    _ ≤ (ε * L) * n / L ^ (3 : ℕ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hnR.le) (by positivity)
    _ = _ := by
      change (ε * L) * n / L ^ (3 : ℕ) = ε * n / L ^ (2 : ℕ)
      field_simp [hL.ne']

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozen_middle_dirichlet_cells_energy_le
#print axioms Goldbach.PrivateResearch.eventually_frozen_middle_dirichlet_cells_energy_le
