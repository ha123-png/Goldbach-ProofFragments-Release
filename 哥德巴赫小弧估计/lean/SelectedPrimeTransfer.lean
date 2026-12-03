import RamanujanModelTail

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- Total translated arc energy over a selected set of numerators. -/
noncomputable def selectedShiftedArcEnergy (A : Finset ℕ) (q : ℕ)
    (w : ℝ → ℝ) (ρ : ℝ) (f : ℕ → ℝ → ℂ) : ℝ :=
  ∑ a ∈ A, ∫ β in -ρ..ρ, w ((a:ℝ)/q+β) * ‖f a β‖^2

private theorem weighted_shifted_energy_integrable {w : ℝ → ℝ} (hw : Measurable w)
    (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1) {f : ℝ → ℂ}
    (hf : Continuous f) (x ρ : ℝ) :
    IntervalIntegrable (fun β => w (x+β) * ‖f β‖^2) volume (-ρ) ρ := by
  have hF : Measurable (fun β => w (x+β) * ‖f β‖^2) := by fun_prop
  exact (hf.norm.pow 2 |>.intervalIntegrable _ _).mono_fun' hF.aestronglyMeasurable <|
    Eventually.of_forall (fun β => by
      change ‖w (x+β) * ‖f β‖^2‖ ≤ ‖f β‖^2
      rw [Real.norm_of_nonneg (mul_nonneg (hw₀ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (hw₁ _))

private theorem norm_add_sq_le_young (x y : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖x+y‖^2 ≤ (1+δ)*‖x‖^2 + (1+δ⁻¹)*‖y‖^2 := by
  have hnorm := pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2
  have hsq := sq_nonneg (δ*‖x‖-‖y‖)
  have hid : δ * ((1+δ)*‖x‖^2+(1+δ⁻¹)*‖y‖^2-(‖x‖+‖y‖)^2) =
      (δ*‖x‖-‖y‖)^2 := by field_simp [hδ.ne']; ring
  apply hnorm.trans
  apply le_of_mul_le_mul_left (a:=δ) _ hδ
  rw [← sub_nonneg, ← mul_sub, hid]
  exact hsq

/-- A tunable one-sided budget for the model and residual on the same arcs. -/
theorem selected_shifted_arc_energy_add_le (A : Finset ℕ) (q : ℕ)
    (w : ℝ → ℝ) (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (f g : ℕ → ℝ → ℂ)
    (hf : ∀ a, Continuous (f a)) (hg : ∀ a, Continuous (g a)) :
    selectedShiftedArcEnergy A q w ρ (fun a β => f a β+g a β) ≤
      (1+δ)*selectedShiftedArcEnergy A q w ρ f +
        (1+δ⁻¹)*selectedShiftedArcEnergy A q w ρ g := by
  unfold selectedShiftedArcEnergy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  let W β := w ((a:ℝ)/q+β)
  have hF := weighted_shifted_energy_integrable hw hw₀ hw₁ (hf a) ((a:ℝ)/q) ρ
  have hG := weighted_shifted_energy_integrable hw hw₀ hw₁ (hg a) ((a:ℝ)/q) ρ
  have hFG := weighted_shifted_energy_integrable hw hw₀ hw₁ ((hf a).add (hg a)) ((a:ℝ)/q) ρ
  calc
    _ ≤ ∫ β in -ρ..ρ, (1+δ)*(W β*‖f a β‖^2)+(1+δ⁻¹)*(W β*‖g a β‖^2) := by
      apply intervalIntegral.integral_mono (neg_le_self hρ) hFG
        ((hF.const_mul _).add (hG.const_mul _))
      intro β
      have h := mul_le_mul_of_nonneg_left (norm_add_sq_le_young (f a β) (g a β) hδ) (hw₀ ((a:ℝ)/q+β))
      change W β * ‖f a β+g a β‖^2 ≤ _ at h
      calc
        _ ≤ W β * ((1+δ)*‖f a β‖^2 + (1+δ⁻¹)*‖g a β‖^2) := h
        _ = _ := by ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hF.const_mul _) (hG.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem selected_shifted_arc_energy_model_eq (s A : Finset ℕ) (q : ℕ)
    (w : ℝ → ℝ) (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1)
    (ρ : ℝ) :
    selectedShiftedArcEnergy A q w ρ (fun _ => shiftedRamanujanModel s q) =
      shiftedRamanujanModelArcEnergy s A q w ρ := by
  have hM : Continuous (shiftedRamanujanModel s q) := by
    unfold shiftedRamanujanModel ramanujanPhaseSum
    fun_prop
  unfold selectedShiftedArcEnergy shiftedRamanujanModelArcEnergy
  simp_rw [Finset.sum_mul]
  exact (intervalIntegral.integral_finsetSum (s:=A) fun a _ =>
    weighted_shifted_energy_integrable hw hw₀ hw₁ hM ((a:ℝ)/q) ρ).symm

/-- The exact retained indices in the frozen sharp prime-log series. -/
def frozenRamanujanIndices (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun k : ℕ => n < k^3)

/-- The frozen sharp prime-log series at the translated rational point. -/
noncomputable def frozenShiftedPrimeSeries (n q a : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ frozenRamanujanIndices n,
    (↑(if k.Prime then Real.log (k:ℝ) else 0) : ℂ) *
      Complex.exp (((2*Real.pi*((k:ℝ)*((a:ℝ)/q+β)) : ℝ):ℂ) * Complex.I)

/-- The cutoff by subtraction in the frozen statement equals the filtered sharp sum. -/
theorem frozen_shifted_prime_series_eq_sub (n q a : ℕ) (β : ℝ) :
    frozenShiftedPrimeSeries n q a β =
      let p (k : ℕ) := if k.Prime then Real.log (k:ℝ) else 0
      ∑ k ∈ range (n+1),
        (↑(p k - (if k^3 ≤ n then p k else 0)) : ℂ) *
          Complex.exp (((2*Real.pi*((k:ℝ)*((a:ℝ)/q+β)) : ℝ):ℂ) * Complex.I) := by
  unfold frozenShiftedPrimeSeries frozenRamanujanIndices
  rw [sum_filter]
  dsimp only
  apply sum_congr rfl
  intro k _
  by_cases h : k^3 ≤ n
  · simp only [h, ite_true, not_lt_of_ge h, ite_false, sub_self, Complex.ofReal_zero, zero_mul]
  · simp only [h, ite_false, lt_of_not_ge h, ite_true, sub_zero]

/-- The actual prime-log series minus its full Ramanujan term. -/
noncomputable def frozenShiftedPrimeResidual (n q a : ℕ) (β : ℝ) : ℂ :=
  frozenShiftedPrimeSeries n q a β - shiftedRamanujanModel (frozenRamanujanIndices n) q β

private theorem frozenShiftedPrimeSeries_continuous (n q a : ℕ) :
    Continuous (frozenShiftedPrimeSeries n q a) := by
  unfold frozenShiftedPrimeSeries
  fun_prop

/-- High-denominator true energy differs from the residual budget by a tunable factor
and the explicit small Ramanujan tail. -/
theorem frozen_shifted_prime_energy_le_residual_add :
    ∃ C : ℝ, 0 < C ∧ ∀ {n R Q : ℕ}, 2^49 ≤ R → Q ≤ n →
      ∀ (A : ℕ → Finset ℕ), (∀ q, A q ⊆ range q) →
      ∀ (w : ℝ → ℝ), Measurable w → (∀ t, 0 ≤ w t) → (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) →
      ∀ (ρ : ℕ → ℝ), (∀ q, 0 ≤ ρ q) → (∀ q, ρ q ≤ 1/2) →
      ∀ δ : ℝ, 0 < δ →
      (∑ q ∈ Ioc R Q, selectedShiftedArcEnergy (A q) q w (ρ q) (frozenShiftedPrimeSeries n q)) ≤
        (1+δ)*(∑ q ∈ Ioc R Q, selectedShiftedArcEnergy (A q) q w (ρ q)
          (frozenShiftedPrimeResidual n q)) +
        (1+δ⁻¹)*(C*((n:ℝ)+1)*(R:ℝ)^(-(1/24000):ℝ)) := by
  obtain ⟨C,hC,hTail⟩ := shifted_ramanujan_model_tail_le
  refine ⟨C,hC,?_⟩
  intro n R Q hR hQ A hA w hw hw₀ hw₁ hlow ρ hρ₀ hρ₁ δ hδ
  let s := frozenRamanujanIndices n
  have hM (q : ℕ) : Continuous (shiftedRamanujanModel s q) := by
    unfold shiftedRamanujanModel ramanujanPhaseSum
    fun_prop
  have hSub (q a : ℕ) : Continuous (frozenShiftedPrimeResidual n q a) :=
    (frozenShiftedPrimeSeries_continuous n q a).sub (hM q)
  have hAdd (q : ℕ) := selected_shifted_arc_energy_add_le (A q) q w hw hw₀ hw₁
    (hρ₀ q) hδ (frozenShiftedPrimeResidual n q) (fun _ => shiftedRamanujanModel s q)
    (hSub q) (fun _ => hM q)
  have hF (q : ℕ) : (fun a β => frozenShiftedPrimeResidual n q a β+shiftedRamanujanModel s q β) =
      frozenShiftedPrimeSeries n q := by
    funext a β
    exact sub_add_cancel _ _
  have hBound (q : ℕ) := by
    have h := hAdd q
    rw [hF q, selected_shifted_arc_energy_model_eq s (A q) q w hw hw₀ hw₁ (ρ q)] at h
    exact h
  have hs : s ⊆ range (n+1) := filter_subset _ _
  calc
    _ ≤ ∑ q ∈ Ioc R Q, _ := sum_le_sum (fun q _ => hBound q)
    _ = (1+δ)*(∑ q ∈ Ioc R Q, selectedShiftedArcEnergy (A q) q w (ρ q)
          (frozenShiftedPrimeResidual n q)) +
        (1+δ⁻¹)*(∑ q ∈ Ioc R Q, shiftedRamanujanModelArcEnergy s (A q) q w (ρ q)) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (hTail hR hQ s hs A hA w hw hw₀ hw₁ hlow ρ hρ₀ hρ₁)
        (show 0 ≤ 1+δ⁻¹ by positivity)

/-- Arc energy with a separate selector on each translated rational arc. -/
noncomputable def assignedShiftedArcEnergy (A : Finset ℕ) (q : ℕ)
    (w : ℕ → ℝ → ℝ) (ρ : ℝ) (f : ℕ → ℝ → ℂ) : ℝ :=
  ∑ a ∈ A, ∫ β in -ρ..ρ, w a ((a:ℝ)/q+β) * ‖f a β‖^2

/-- The same remainder budget applies to arbitrary measurable subpieces of the arcs,
including a disjoint assignment of their union. -/
theorem frozen_assigned_shifted_prime_energy_le_residual_add :
    ∃ C : ℝ, 0 < C ∧ ∀ {n R Q : ℕ}, 2^49 ≤ R → Q ≤ n →
      ∀ (A : ℕ → Finset ℕ), (∀ q, A q ⊆ range q) →
      ∀ (w : ℝ → ℝ), Measurable w → (∀ t, 0 ≤ w t) → (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) →
      ∀ (W : ℕ → ℕ → ℝ → ℝ), (∀ q a, Measurable (W q a)) →
        (∀ q a t, 0 ≤ W q a t) → (∀ q a t, W q a t ≤ w t) →
      ∀ (ρ : ℕ → ℝ), (∀ q, 0 ≤ ρ q) → (∀ q, ρ q ≤ 1/2) →
      ∀ δ : ℝ, 0 < δ →
      (∑ q ∈ Ioc R Q, assignedShiftedArcEnergy (A q) q (W q) (ρ q) (frozenShiftedPrimeSeries n q)) ≤
        (1+δ)*(∑ q ∈ Ioc R Q, assignedShiftedArcEnergy (A q) q (W q) (ρ q)
          (frozenShiftedPrimeResidual n q)) +
        (1+δ⁻¹)*(C*((n:ℝ)+1)*(R:ℝ)^(-(1/24000):ℝ)) := by
  obtain ⟨C,hC,hTail⟩ := shifted_ramanujan_model_tail_le
  refine ⟨C,hC,?_⟩
  intro n R Q hR hQ A hA w hw hw₀ hw₁ hlow W hW hW₀ hWw ρ hρ₀ hρ₁ δ hδ
  let s := frozenRamanujanIndices n
  have hM (q : ℕ) : Continuous (shiftedRamanujanModel s q) := by
    unfold shiftedRamanujanModel ramanujanPhaseSum
    fun_prop
  have hW₁ (q a : ℕ) (t : ℝ) : W q a t ≤ 1 := (hWw q a t).trans (hw₁ t)
  have hCδ : 0 ≤ 1+δ⁻¹ := by positivity
  have hRow (q a : ℕ) :
      (∫ β in -(ρ q)..ρ q, W q a ((a:ℝ)/q+β) * ‖frozenShiftedPrimeSeries n q a β‖^2) ≤
        (1+δ)*(∫ β in -(ρ q)..ρ q, W q a ((a:ℝ)/q+β) * ‖frozenShiftedPrimeResidual n q a β‖^2) +
        (1+δ⁻¹)*(∫ β in -(ρ q)..ρ q, w ((a:ℝ)/q+β) * ‖shiftedRamanujanModel s q β‖^2) := by
    have hSub (a : ℕ) : Continuous (frozenShiftedPrimeResidual n q a) :=
      (frozenShiftedPrimeSeries_continuous n q a).sub (hM q)
    have hF : (fun b β => frozenShiftedPrimeResidual n q b β+shiftedRamanujanModel s q β) =
        frozenShiftedPrimeSeries n q := by
      funext b β
      exact sub_add_cancel _ _
    have h := selected_shifted_arc_energy_add_le {a} q (W q a) (hW q a) (hW₀ q a) (hW₁ q a)
      (hρ₀ q) hδ (frozenShiftedPrimeResidual n q) (fun _ => shiftedRamanujanModel s q)
      hSub (fun _ => hM q)
    rw [hF] at h
    simp only [selectedShiftedArcEnergy, sum_singleton] at h
    apply h.trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hCδ
    exact intervalIntegral.integral_mono (neg_le_self (hρ₀ q))
      (weighted_shifted_energy_integrable (hW q a) (hW₀ q a) (hW₁ q a) (hM q) ((a:ℝ)/q) (ρ q))
      (weighted_shifted_energy_integrable hw hw₀ hw₁ (hM q) ((a:ℝ)/q) (ρ q))
      (fun β => mul_le_mul_of_nonneg_right (hWw q a _) (sq_nonneg _))
  have hBound (q : ℕ) :
      assignedShiftedArcEnergy (A q) q (W q) (ρ q) (frozenShiftedPrimeSeries n q) ≤
        (1+δ)*assignedShiftedArcEnergy (A q) q (W q) (ρ q) (frozenShiftedPrimeResidual n q) +
        (1+δ⁻¹)*shiftedRamanujanModelArcEnergy s (A q) q w (ρ q) := by
    rw [← selected_shifted_arc_energy_model_eq s (A q) q w hw hw₀ hw₁ (ρ q)]
    unfold assignedShiftedArcEnergy selectedShiftedArcEnergy
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun a _ => hRow q a)
  have hs : s ⊆ range (n+1) := filter_subset _ _
  calc
    _ ≤ ∑ q ∈ Ioc R Q, _ := sum_le_sum (fun q _ => hBound q)
    _ = (1+δ)*(∑ q ∈ Ioc R Q, assignedShiftedArcEnergy (A q) q (W q) (ρ q)
          (frozenShiftedPrimeResidual n q)) +
        (1+δ⁻¹)*(∑ q ∈ Ioc R Q, shiftedRamanujanModelArcEnergy s (A q) q w (ρ q)) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (hTail hR hQ s hs A hA w hw hw₀ hw₁ hlow ρ hρ₀ hρ₁) hCδ

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozen_shifted_prime_series_eq_sub
#print axioms Goldbach.PrivateResearch.frozen_shifted_prime_energy_le_residual_add
#print axioms Goldbach.PrivateResearch.frozen_assigned_shifted_prime_energy_le_residual_add
