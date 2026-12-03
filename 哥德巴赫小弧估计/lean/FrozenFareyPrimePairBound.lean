import FrozenFareyMeanBudget
import PrimitivePacketPairRow

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

def completeReducedRows (G : Finset ℕ) : Finset (ℕ × ℕ) :=
  G.biUnion fun q => (reducedNumerators q).image (Prod.mk q)

theorem mem_completeReducedRows {G : Finset ℕ} {q a : ℕ} :
    (q,a) ∈ completeReducedRows G ↔ q ∈ G ∧ a < q ∧ a.Coprime q := by
  simp [completeReducedRows,reducedNumerators]

private theorem completeReducedRows_sum (G : Finset ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ z ∈ completeReducedRows G, F z = ∑ q ∈ G, ∑ a ∈ reducedNumerators q, F (q,a) := by
  unfold completeReducedRows
  rw [sum_biUnion (fun q _ r _ hqr => by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨a,_,hqa⟩ := mem_image.mp hz
    obtain ⟨b,_,hrb⟩ := mem_image.mp hz'
    exact hqr (congrArg Prod.fst (hqa.trans hrb.symm)))]
  apply sum_congr rfl
  intro q _
  exact sum_image (fun a _ b _ h => congrArg Prod.snd h)

noncomputable def reducedRowCover (M : ℕ) (G : Finset ℕ) : Set ℝ :=
  ⋃ z ∈ completeReducedRows G, dirichletCell M z

theorem measurable_reducedRowCover (M : ℕ) (G : Finset ℕ) : MeasurableSet (reducedRowCover M G) :=
  MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => measurable_dirichletCell M z

private theorem dirichletCell_inside_unit {q a M : ℕ} (hq : 2 ≤ q) (hM : q ≤ M)
    (ha : a ∈ reducedNumerators q) :
    Set.Ioc (0:ℝ) 1 ∩ dirichletCell M (q,a) =
      Set.Icc ((a:ℝ)/q-1/(((M:ℝ)+1)*q)) ((a:ℝ)/q+1/(((M:ℝ)+1)*q)) := by
  obtain ⟨har,hc⟩ := mem_filter.mp ha
  have haq := mem_range.mp har
  have ha0 : 0 < a := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst a; simp at hc; omega
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1 : (1:ℝ) < (M:ℝ)+1 := by exact_mod_cast (show 1 < M+1 by omega)
  have hR : 1/(((M:ℝ)+1)*q) < 1/(q:ℝ) := by
    exact one_div_lt_one_div_of_lt hq' (by nlinarith only [mul_lt_mul_of_pos_right hM1 hq'])
  have hLeft : 1/(q:ℝ) ≤ (a:ℝ)/q := div_le_div_of_nonneg_right (Nat.one_le_cast.mpr ha0) hq'.le
  have hRight : (a:ℝ)/q+1/q ≤ 1 := by
    rw [←add_div,div_le_one hq']
    exact_mod_cast Nat.succ_le_of_lt haq
  ext t
  change ((0<t ∧ t≤1) ∧ |t-(a:ℝ)/q| ≤ 1/(((M:ℝ)+1)*q)) ↔ _
  rw [abs_le]
  constructor
  · rintro ⟨_,hlo,hhi⟩
    exact ⟨by linarith only [hlo],by linarith only [hhi]⟩
  · rintro ⟨hlo,hhi⟩
    exact ⟨⟨by linarith only [hR,hLeft,hlo],by linarith only [hR,hRight,hhi]⟩,
      by linarith only [hlo],by linarith only [hhi]⟩

noncomputable def frozenDirichletPairIntegral (n M q : ℕ) (D : Set ℝ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    let ρ := 1/(((M:ℝ)+1)*q)
    ∫ β in -ρ..ρ, frozenPrimitivePrimePairRow (q:=q) n D β

/-- Every uncovered point has a genuine reduced Dirichlet approximant whose
denominator is outside G, or is 1 (the endpoint 1/1). -/
theorem uncovered_has_complementary_denominator {M : ℕ} (hM : 0 < M) (G : Finset ℕ)
    (hG : ∀ q ∈ G, 2 ≤ q) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hu : t ∉ reducedRowCover M G) :
    ∃ q a : ℕ, q ∉ G ∧ (q,a) ∈ dirichletArcCandidates M t := by
  obtain ⟨⟨q,a⟩,hz⟩ := dirichletArcCandidates_nonempty hM ht
  refine ⟨q,a,?_,hz⟩
  intro hq
  obtain ⟨_,_,ha,hc,hd⟩ := mem_dirichletArcCandidates.mp hz
  have halt : a < q := by
    by_contra! h
    have he := le_antisymm ha h
    subst a
    simp at hc
    have := hG q hq
    omega
  have hh := mem_completeReducedRows.mpr ⟨hq,halt,hc⟩
  exact hu (Set.mem_iUnion.mpr ⟨(q,a),Set.mem_iUnion.mpr ⟨hh,hd⟩⟩)

/-- On the whole measurable mask, the cost outside the chosen denominator
family is counted once. Inside it, only signed pairs with q not dividing
twice their difference remain, with an arbitrarily small log-squared error. -/
theorem eventually_frozen_integral_le_uncovered_add_signed_pairs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (G : Finset ℕ) (D : Set ℝ),
      MeasurableSet D → D ⊆ Set.Ioc 0 1 → (∀ t ∈ D, (length n:ℝ)/2 < packet (length n) t) →
      (∀ q ∈ G, 2 ≤ q ∧ q ≤ M ∧ q ≤ n ∧ packetDensityModulus n q) →
      let W := D ∩ reducedRowCover M G
      let V := fun t => ‖frozenCubePrimeLogSeries n t‖^2
      (∫ t in D, V t) ≤ (∫ t in D \ W, V t) +
        (∑ q ∈ G, frozenDirichletPairIntegral n M q W) + ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_mixed_primitive_ratio_le,eventually_mixed_primitive_reference_cost hε]
    with n hDen hCost
  intro M G D hD hUnit hHalf hG W V
  let Z := completeReducedRows G
  let E := Set.Ioc (0:ℝ) 1
  let δ : ℝ := (1+48*Real.exp 1)/(1+Real.log n)^4
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hW : MeasurableSet W := hD.inter (measurable_reducedRowCover M G)
  have hsub : W ⊆ D := Set.inter_subset_left
  have hc : Continuous V := by
    dsimp only [V]
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hV : IntegrableOn V E volume := (hc.intervalIntegrable 0 1).1
  have h0 (t : ℝ) : 0 ≤ V t := sq_nonneg _
  have geom (z) (hz : z ∈ Z) : 0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
    rcases z with ⟨q,a⟩
    obtain ⟨hq,ha,hc'⟩ := mem_completeReducedRows.mp hz
    exact ⟨by have := (hG q hq).1; omega,(hG q hq).2.1,ha.le,hc'⟩
  have hCover (t : ℝ) (ht : t ∈ W) : ∃ z ∈ Z, t ∈ dirichletCell M z := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp ht.2
    obtain ⟨hz,hcell⟩ := Set.mem_iUnion.mp hz
    exact ⟨z,hz,hcell⟩
  have hRatio (z) (hz : z ∈ Z) (β : ℝ) : primitiveSelectionRatio W z.1 β ≤ δ := by
    rcases z with ⟨q,a⟩
    have hgood := hG q (mem_completeReducedRows.mp hz).1
    exact hDen W (fun t ht => hHalf t (hsub ht)) q hgood.2.2.1 hgood.2.2.2 β
  have hbound := (covered_integral_le_dirichletCells M Z hW (hsub.trans hUnit) h0 hV hCover).trans
    (primitive_selected_energy_le_covariance_of_density M Z E W V hW hδ geom hRatio h0 hV)
  let B (z : ℕ × ℕ) := ∫ t in E ∩ dirichletCell M z,
    W.indicator V t - primitiveSelectionRatio W z.1 (t-(z.2:ℝ)/z.1)*V t
  have hRows : ∑ z ∈ Z, B z = ∑ q ∈ G, frozenDirichletPairIntegral n M q W := by
    rw [completeReducedRows_sum]
    apply sum_congr rfl
    intro q hq
    have hq0 : 0 < q := by have := (hG q hq).1; omega
    let _ : NeZero q := ⟨hq0.ne'⟩
    unfold frozenDirichletPairIntegral
    rw [dite_eq_right hq0.ne', integral_frozenPrimitivePrimePairRow n W hW (by positivity)]
    apply sum_congr rfl
    intro a ha
    dsimp only [B,E,V]
    rw [dirichletCell_inside_unit (hG q hq).1 (hG q hq).2.1 ha]
  change (∫ t in W, V t) ≤ (∑ z ∈ Z, B z)+(2*δ)*(∫ t in E, V t) at hbound
  rw [hRows] at hbound
  have hRef := (mul_le_mul_of_nonneg_left (frozenCubePrimeLogSeries_energy_chebyshev n)
    (show 0 ≤ 2*δ by positivity)).trans hCost
  have hSplit := setIntegral_sdiff hW (hV.mono_set hUnit) hsub
  linarith only [hSplit,hbound,hRef]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.uncovered_has_complementary_denominator
#print axioms Goldbach.PrivateResearch.eventually_frozen_integral_le_uncovered_add_signed_pairs
