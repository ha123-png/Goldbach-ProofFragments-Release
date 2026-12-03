import LateRationalModelEnergy
import DyadicPrefixTailSplit

open Filter Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private noncomputable def latePacketWeight (s : ℕ) : ℝ → ℝ :=
  (earlyPacketSet s).indicator (fun _ => 1)

private theorem latePacketWeight_periodic (s : ℕ) : Function.Periodic (latePacketWeight s) 1 := by
  classical
  intro t
  have hp : packet s (t + 1) = packet s t := by
    unfold packet
    apply sum_congr rfl
    intro i _
    have he : 2 * Real.pi * (2 : ℝ) ^ (i + 1) * (t + 1) =
        2 * Real.pi * (2 : ℝ) ^ (i + 1) * t + ((2 ^ (i + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [he, Real.cos_add_nat_mul_two_pi]
  simp [latePacketWeight, earlyPacketSet, Set.indicator_apply, hp]

private theorem measurable_latePacketWeight (s : ℕ) : Measurable (latePacketWeight s) :=
  measurable_const.indicator (earlyPacketSet_measurable s)

private theorem latePacketWeight_nonneg (s : ℕ) (t : ℝ) : 0 ≤ latePacketWeight s t :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) t

private theorem latePacketWeight_le_one (s : ℕ) (t : ℝ) : latePacketWeight s t ≤ 1 := by
  classical
  by_cases ht : t ∈ earlyPacketSet s <;> simp [latePacketWeight, ht]

private theorem latePacketWeight_eq_zero_of_low (s : ℕ) (t : ℝ)
    (ht : packet s t ≤ (s : ℝ) / 2 - 2) : latePacketWeight s t ≤ 0 := by
  have hOutside : t ∉ earlyPacketSet s := by
    intro hInside
    change (s : ℝ) / 2 < packet s t at hInside
    linarith only [hInside, ht]
  simp [latePacketWeight, hOutside]

private theorem indicator_le_dilated_latePacketWeight {k j : ℕ} {E : Set ℝ}
    (hLate : E ⊆ latePacketSet k j) (t : ℝ) :
    E.indicator (fun _ => (1 : ℝ)) t ≤ latePacketWeight (k - j) ((2 : ℝ) ^ j * t) := by
  classical
  by_cases ht : t ∈ E
  · have hMem : t ∈ latePacketSet k j := hLate ht
    have hu : (2 : ℝ) ^ j * t ∈ earlyPacketSet (k - j) := by
      change ((k - j : ℕ) : ℝ) / 2 < packet (k - j) ((2 : ℝ) ^ j * t) at hMem ⊢
      exact hMem
    rw [Set.indicator_of_mem ht, latePacketWeight, Set.indicator_of_mem hu]
  · simpa only [Set.indicator_of_notMem ht] using latePacketWeight_nonneg (k - j) ((2 : ℝ) ^ j * t)

private theorem shifted_late_model_energy_mono (S A : Finset ℕ) (q : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu₀ : ∀ t, 0 ≤ u t) (hu₁ : ∀ t, u t ≤ 1)
    (hv₀ : ∀ t, 0 ≤ v t) (hv₁ : ∀ t, v t ≤ 1) (huv : ∀ t, u t ≤ v t) :
    shiftedRamanujanModelArcEnergy S A q u ρ ≤ shiftedRamanujanModelArcEnergy S A q v ρ := by
  let M (β : ℝ) := ‖shiftedRamanujanModel S q β‖ ^ 2
  let F (w : ℝ → ℝ) (β : ℝ) := (∑ a ∈ A, w ((a : ℝ) / q + β)) * M β
  let H (β : ℝ) := (A.card : ℝ) * M β
  have hM : Continuous M := by
    unfold M shiftedRamanujanModel ramanujanPhaseSum
    fun_prop
  have hH : Continuous H := by unfold H; fun_prop
  have hInt (w : ℝ → ℝ) (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1) :
      IntervalIntegrable (F w) volume (-ρ) ρ := by
    have hF : Measurable (F w) := by
      unfold F
      fun_prop
    apply (hH.intervalIntegrable _ _).mono_fun' hF.aestronglyMeasurable
    apply Eventually.of_forall
    intro β
    have hM₀ : 0 ≤ M β := sq_nonneg _
    have hSum₀ : 0 ≤ ∑ a ∈ A, w ((a : ℝ) / q + β) := sum_nonneg fun _ _ => hw₀ _
    change ‖(∑ a ∈ A, w ((a : ℝ) / q + β)) * M β‖ ≤ (A.card : ℝ) * M β
    rw [Real.norm_of_nonneg (mul_nonneg hSum₀ hM₀)]
    apply mul_le_mul_of_nonneg_right _ hM₀
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (sum_le_sum fun a (_ : a ∈ A) => hw₁ ((a : ℝ) / q + β))
  change (∫ β in -ρ..ρ, F u β) ≤ ∫ β in -ρ..ρ, F v β
  apply intervalIntegral.integral_mono (neg_le_self hρ) (hInt u hu hu₀ hu₁) (hInt v hv hv₀ hv₁)
  intro β
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => huv _) (sq_nonneg _)

/-- On large reduced rows of the exact Dirichlet prefix, the cell mask is bounded at its
actual arc frequency by the periodic late-packet weight. The Ramanujan model still uses
the original spectral range and the original real displacement. -/
theorem dirichlet_late_model_tail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n j Q P : ℕ},
      0 < length n - j → 2 ^ 49 ≤ Q → P ≤ 2 ^ (2 * (length n - j)) →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ latePacketSet (length n) j →
      ∀ ρ : ℕ → ℝ, (∀ q, 0 ≤ ρ q) → (∀ q, ρ q ≤ 1 / 2) →
      (∑ q ∈ Ioc Q P, shiftedRamanujanModelArcEnergy (range (n + 1))
        ((range q).filter (fun a => a.Coprime q)) q (E.indicator (fun _ => (1 : ℝ))) (ρ q)) ≤
        C * ((n : ℝ) + 1) * (Q : ℝ) ^ (-(1 / 24000) : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := shifted_late_ramanujan_model_tail_le
  refine ⟨C, hC, ?_⟩
  intro n j Q P hs hQ hP E hE hLate ρ hρ hHalf
  let s := length n - j
  let N := 2 ^ (2 * s)
  let A (q : ℕ) := (range q).filter (fun a => a.Coprime q)
  let w : ℝ → ℝ := E.indicator (fun _ => 1)
  let f := latePacketWeight s
  let v (t : ℝ) := f ((2 : ℝ) ^ j * t)
  have hLength : length N = s := by
    unfold N length
    rw [Nat.log_pow (by decide : 1 < 2)]
    change 0 < s at hs
    omega
  have hw₀ (t : ℝ) : 0 ≤ w t := Set.indicator_nonneg (fun _ _ => zero_le_one) t
  have hw₁ (t : ℝ) : w t ≤ 1 := by
    classical
    by_cases ht : t ∈ E <;> simp [w, ht]
  have hv : Measurable v := (measurable_latePacketWeight s).comp (measurable_const.mul measurable_id)
  calc
    _ ≤ ∑ q ∈ Ioc Q P, shiftedRamanujanModelArcEnergy (range (n + 1)) (A q) q v (ρ q) := by
      apply sum_le_sum
      intro q _
      exact shifted_late_model_energy_mono (range (n + 1)) (A q) q (hρ q)
        (measurable_const.indicator hE) hv hw₀ hw₁
        (fun t => latePacketWeight_nonneg s _) (fun t => latePacketWeight_le_one s _)
        (indicator_le_dilated_latePacketWeight hLate)
    _ ≤ _ := hTail hQ hP hLength j (range (n + 1)) (Subset.refl _) A
      (fun q => filter_subset _ _) (latePacketWeight_periodic s) (measurable_latePacketWeight s)
      (latePacketWeight_nonneg s) (latePacketWeight_le_one s) (latePacketWeight_eq_zero_of_low s)
      ρ hρ hHalf

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.dirichlet_late_model_tail_le
