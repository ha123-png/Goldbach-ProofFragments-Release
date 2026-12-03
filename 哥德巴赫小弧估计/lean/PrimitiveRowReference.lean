import FareyArcMultiplicity
import PrimitivePacketDensity

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet length)

noncomputable def primitiveSelectionRatio (D : Set ℝ) (q : ℕ) (β : ℝ) : ℝ := by
  classical
  exact (((range q).filter (fun a : ℕ => a.Coprime q ∧ (a:ℝ)/q+β ∈ D)).card:ℝ) / q.totient

theorem primitiveSelectionRatio_nonneg (D : Set ℝ) (q : ℕ) (β : ℝ) :
    0 ≤ primitiveSelectionRatio D q β := by unfold primitiveSelectionRatio; positivity

theorem primitiveSelectionRatio_measurable {D : Set ℝ} (hD : MeasurableSet D) (q : ℕ) :
    Measurable (primitiveSelectionRatio D q) := by
  classical
  let f (a : ℕ) (x : ℝ) : ℝ := if a.Coprime q ∧ (a:ℝ)/q+x ∈ D then 1 else 0
  have hm (a : ℕ) : Measurable (f a) := by
    have hSet : MeasurableSet {x : ℝ | a.Coprime q ∧ (a:ℝ)/q+x ∈ D} :=
      (MeasurableSet.const (a.Coprime q)).inter (hD.preimage
        (show Measurable (fun x : ℝ => (a:ℝ)/q+x) from measurable_const.add measurable_id))
    exact Measurable.ite hSet measurable_const measurable_const
  have he (x : ℝ) : primitiveSelectionRatio D q x = (∑ a ∈ range q, f a x)/q.totient := by
    unfold primitiveSelectionRatio
    dsimp only [f]
    rw [←sum_filter, sum_const, nsmul_eq_mul,mul_one]
  change Measurable (fun x => primitiveSelectionRatio D q x)
  simp_rw [he]
  exact (Finset.measurable_sum _ (fun a _ => hm a)).div_const _

theorem eventually_primitiveSelectionRatio_le :
    ∀ᶠ n : ℕ in atTop, ∀ D : Set ℝ, (∀ t ∈ D, (length n:ℝ)/2 < packet (length n) t) →
      ∀ q : ℕ, (n:ℝ)^(13/50:ℝ) ≤ q → (q:ℝ) ≤ n → ∀ β : ℝ,
        primitiveSelectionRatio D q β ≤ (n:ℝ)^(-(1/100000):ℝ) := by
  classical
  filter_upwards [eventually_primitivePacketNumerators_density_le] with n hden
  intro D hD q hlo hhi β
  apply le_trans _ (hden q hlo hhi β)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨hr,hc,ht⟩ := mem_filter.mp ha
  exact mem_primitivePacketNumerators.mpr ⟨mem_range.mp hr,hc,hD _ ht⟩

/-- A uniform bound on the selected primitive fraction pays for the entire
reference contribution, for any finite family of reduced Dirichlet arcs. -/
theorem primitive_selected_energy_le_covariance_of_density (M : ℕ) (Z : Finset (ℕ × ℕ))
    (E D : Set ℝ) (V : ℝ → ℝ) (hD : MeasurableSet D) {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1)
    (hBound : ∀ z ∈ Z, ∀ β, primitiveSelectionRatio D z.1 β ≤ δ)
    (hV0 : ∀ t, 0 ≤ V t) (hV : IntegrableOn V E volume) :
    (∑ z ∈ Z, ∫ t in E ∩ dirichletCell M z, D.indicator V t) ≤
      (∑ z ∈ Z, ∫ t in E ∩ dirichletCell M z,
        D.indicator V t - primitiveSelectionRatio D z.1 (t-(z.2:ℝ)/z.1) * V t) +
      (2*δ) * ∫ t in E, V t := by
  let U (z : ℕ × ℕ) := E ∩ dirichletCell M z
  let B (z : ℕ × ℕ) (t : ℝ) := primitiveSelectionRatio D z.1 (t-(z.2:ℝ)/z.1)
  have hI (z) : IntegrableOn V (U z) volume := hV.mono_set Set.inter_subset_left
  have hM (z : ℕ × ℕ) : Measurable (B z) :=
    (primitiveSelectionRatio_measurable hD z.1).comp (measurable_id.sub measurable_const)
  have hShift (z) (hz : z ∈ Z) (t : ℝ) : B z t ≤ δ := hBound z hz _
  have hJ (z) (hz : z ∈ Z) : IntegrableOn (fun t => B z t * V t) (U z) volume :=
    (hI z).bdd_mul (hM z).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (primitiveSelectionRatio_nonneg ..)]
      exact hShift z hz t)
  have hMean (z) (hz : z ∈ Z) :
      (∫ t in U z, B z t*V t) ≤ δ * ∫ t in U z, V t := by
    rw [← integral_const_mul]
    exact integral_mono (hJ z hz) ((hI z).const_mul δ)
      (fun t => mul_le_mul_of_nonneg_right (hShift z hz t) (hV0 t))
  have hWhole := dirichletCell_energy_sum_le_two Z hZ E hV0 hV
  have hRef : (∑ z ∈ Z, ∫ t in U z, B z t*V t) ≤ (2*δ)*∫ t in E, V t := by
    calc
      _ ≤ ∑ z ∈ Z, δ * ∫ t in U z, V t := sum_le_sum hMean
      _ = δ*(∑ z ∈ Z, ∫ t in U z, V t) := (mul_sum ..).symm
      _ ≤ δ*(2*∫ t in E, V t) := mul_le_mul_of_nonneg_left hWhole hδ
      _ = _ := by ring
  have hSub (z) (hz : z ∈ Z) :
      (∫ t in U z, D.indicator V t - B z t*V t) =
      (∫ t in U z, D.indicator V t) - ∫ t in U z, B z t * V t :=
    integral_sub ((hI z).indicator hD) (hJ z hz)
  change (∑ z ∈ Z, ∫ t in U z, D.indicator V t) ≤
    (∑ z ∈ Z, ∫ t in U z, D.indicator V t - B z t*V t) + _
  rw [sum_congr rfl hSub, sum_sub_distrib]
  linarith only [hRef]

/-- The portions selected by D, summed over primitive Dirichlet cells,
are bounded by a signed deviation from the primitive row mean and a
power-saving multiple of the original full energy. No distributional
assumption on the spectrum enters the mean bound. -/
theorem eventually_primitive_selected_energy_le_covariance :
    ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (Z : Finset (ℕ × ℕ)) (E D : Set ℝ) (V : ℝ → ℝ),
      MeasurableSet D → (∀ t ∈ D, (length n:ℝ)/2 < packet (length n) t) →
      (∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 ∧
        (n:ℝ)^(13/50:ℝ) ≤ z.1 ∧ (z.1:ℝ) ≤ n) →
      (∀ t, 0 ≤ V t) → IntegrableOn V E volume →
      (∑ z ∈ Z, ∫ t in E ∩ dirichletCell M z, D.indicator V t) ≤
        (∑ z ∈ Z, ∫ t in E ∩ dirichletCell M z,
          D.indicator V t - primitiveSelectionRatio D z.1 (t-(z.2:ℝ)/z.1) * V t) +
        (2 * (n:ℝ)^(-(1/100000):ℝ)) * ∫ t in E, V t := by
  filter_upwards [eventually_primitiveSelectionRatio_le] with n hden
  intro M Z E D V hD hHalf hZ hV0 hV
  exact primitive_selected_energy_le_covariance_of_density M Z E D V hD
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun z hz => ⟨(hZ z hz).1,(hZ z hz).2.1,(hZ z hz).2.2.1,(hZ z hz).2.2.2.1⟩)
    (fun z hz => hden D hHalf z.1 (hZ z hz).2.2.2.2.1 (hZ z hz).2.2.2.2.2) hV0 hV

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.primitiveSelectionRatio_measurable
#print axioms Goldbach.PrivateResearch.eventually_primitive_selected_energy_le_covariance
