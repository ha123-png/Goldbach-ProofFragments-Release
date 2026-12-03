import DirichletArcMultiplicity
import FareyThinArcSampling
import FrozenPrimeRowTarget
import LocalDensityVariation
import PolynomialEnergyVariation

open Filter Finset MeasureTheory
open scoped Classical

namespace Goldbach.PrivateResearch

private noncomputable def standardDirichletCenter (p : ℕ × ℕ) : ℝ :=
  (p.2 : ℝ) / p.1

noncomputable def standardDirichletClosedArc (X : ℝ) (p : ℕ × ℕ) : Set ℝ :=
  {t | |t - standardDirichletCenter p| ≤ 1 / ((p.1 : ℝ) * X)}

private theorem standardDirichlet_card_at_point (A : Finset (ℕ × ℕ)) {X t : ℝ}
    (hden : ∀ p ∈ A, 0 < p.1 ∧ (p.1 : ℝ) ≤ X ∧ p.2.Coprime p.1) :
    (A.filter fun p => t ∈ standardDirichletClosedArc X p).card ≤ 3 := by
  classical
  let C := A.filter fun p => t ∈ standardDirichletClosedArc X p
  let away (p : ℕ × ℕ) := t ≠ standardDirichletCenter p
  have hn : (C.filter away).card ≤ 2 := by
    have h := dirichlet_arc_multiplicity (A.filter away) (X := X) (t := t)
      (fun p hp => hden p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2)
    have heq : C.filter away = (A.filter away).filter
        (fun p => |t - (p.2 : ℝ) / p.1| ≤ 1 / ((p.1 : ℝ) * X)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpC, hpAway⟩ := mem_filter.mp hp
        obtain ⟨hpA, hpArc⟩ := mem_filter.mp hpC
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpAway⟩, hpArc⟩
      · intro hp
        obtain ⟨hpA', hpArc⟩ := mem_filter.mp hp
        obtain ⟨hpA, hpAway⟩ := mem_filter.mp hpA'
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpArc⟩, hpAway⟩
    rw [heq]
    exact h
  have hc : (C.filter fun p => ¬ away p).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
    have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
    by_contra hn
    have hgap := reduced_fraction_separation (hden p hpA).1 (hden q hqA).1
      (hden p hpA).2.2 (hden q hqA).2.2 hn
    have hp0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (hden p hpA).1
    have hq0 : (0 : ℝ) < q.1 := Nat.cast_pos.mpr (hden q hqA).1
    have hpEq : t = standardDirichletCenter p := not_ne_iff.mp (mem_filter.mp hp).2
    have hqEq : t = standardDirichletCenter q := not_ne_iff.mp (mem_filter.mp hq).2
    change 1 / ((p.1 : ℝ) * q.1) ≤ |standardDirichletCenter p - standardDirichletCenter q| at hgap
    rw [← hpEq, ← hqEq, sub_self, abs_zero] at hgap
    exact (not_le_of_gt (one_div_pos.mpr (mul_pos hp0 hq0))) hgap
  rw [← card_filter_add_card_filter_not (s := C) away]
  exact Nat.add_le_add hn hc

/-- A unit mesh cell meets at most six standard Dirichlet arcs. Each arc
is at least twice as long as the cell, so it contains one cell endpoint. -/
theorem standardDirichlet_card_intersect_cell (n : ℕ) (hn : 0 < n) (i : ℕ)
    (A : Finset (ℕ × ℕ))
    (hden : ∀ p ∈ A, 0 < p.1 ∧ (p.1 : ℝ) ≤ Real.sqrt n ∧ p.2.Coprime p.1) :
    (A.filter fun p => (periodCell n i ∩ standardDirichletClosedArc (Real.sqrt n) p).Nonempty).card ≤ 6 := by
  classical
  let a : ℝ := (i : ℝ) / n
  let b : ℝ := ((i + 1 : ℕ) : ℝ) / n
  let X := Real.sqrt (n : ℝ)
  let left := A.filter fun p => a ∈ standardDirichletClosedArc X p
  let right := A.filter fun p => b ∈ standardDirichletClosedArc X p
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < X := Real.sqrt_pos.mpr hn0
  have hLen : b - a = 1 / (n : ℝ) := by
    simp only [a, b, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  have hSub : (A.filter fun p => (periodCell n i ∩ standardDirichletClosedArc X p).Nonempty) ⊆
      left ∪ right := by
    intro p hp
    obtain ⟨hpa, x, hxCell, hxArc⟩ := mem_filter.mp hp
    change a < x ∧ x ≤ b at hxCell
    let c := standardDirichletCenter p
    let r := 1 / ((p.1 : ℝ) * X)
    have hq0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (hden p hpa).1
    have hr : 0 ≤ r := one_div_nonneg.mpr (mul_nonneg hq0.le hs.le)
    have hRadius : b - a ≤ r := by
      rw [hLen]
      apply one_div_le_one_div_of_le (mul_pos hq0 hs)
      exact (mul_le_mul_of_nonneg_right (hden p hpa).2.1 hs.le).trans_eq
        (Real.mul_self_sqrt hn0.le)
    have hx : |x - c| ≤ r := hxArc
    obtain ⟨hxLeft, hxRight⟩ := abs_le.mp hx
    apply mem_union.mpr
    by_cases ha : c - r ≤ a
    · refine Or.inl (mem_filter.mpr ⟨hpa, ?_⟩)
      change |a - c| ≤ r
      exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hxRight, hxCell.1]⟩
    · refine Or.inr (mem_filter.mpr ⟨hpa, ?_⟩)
      change |b - c| ≤ r
      have halt : a < c - r := lt_of_not_ge ha
      exact abs_le.mpr ⟨by linarith only [hxLeft, hxCell.2], by linarith only [halt, hRadius, hr]⟩
  calc
    _ ≤ (left ∪ right).card := card_le_card hSub
    _ ≤ left.card + right.card := card_union_le _ _
    _ ≤ 6 := Nat.add_le_add (standardDirichlet_card_at_point A hden)
        (standardDirichlet_card_at_point A hden)

/-- Any pieces of total length at most `r` in each standard arc, even with
independently chosen locations, have total length at most `6*r` per mesh cell. -/
theorem standardDirichlet_occupancy_cell {n : ℕ} (hn : 0 < n) (i : ℕ)
    (A : Finset (ℕ × ℕ)) (E : (ℕ × ℕ) → Set ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hden : ∀ p ∈ A, 0 < p.1 ∧ (p.1 : ℝ) ≤ Real.sqrt n ∧ p.2.Coprime p.1)
    (hArc : ∀ p ∈ A, E p ⊆ standardDirichletClosedArc (Real.sqrt n) p)
    (hMass : ∀ p ∈ A, volume.real (E p) ≤ r)
    {D : Set ℝ} (hCover : ∀ t ∈ D, ∃ p ∈ A, t ∈ E p) :
    volume.real (D ∩ periodCell n i) ≤ 6 * r := by
  classical
  let J := periodCell n i
  let B := A.filter fun p => (J ∩ standardDirichletClosedArc (Real.sqrt n) p).Nonempty
  have hCard : B.card ≤ 6 := standardDirichlet_card_intersect_cell n hn i A hden
  have hSub : D ∩ J ⊆ ⋃ p ∈ B, E p ∩ J := by
    intro t ht
    obtain ⟨p, hp, htE⟩ := hCover t ht.1
    have hpB : p ∈ B := mem_filter.mpr ⟨hp, ⟨t, ht.2, hArc p hp htE⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨p, hpB, htE, ht.2⟩
  have hUnion : (⋃ p ∈ B, E p ∩ J) ⊆ J := by
    intro t ht
    obtain ⟨p, _, h⟩ := Set.mem_iUnion₂.mp ht
    exact h.2
  have hJ : volume J ≠ ⊤ := by simp [J, periodCell, Real.volume_Ioc]
  have hFinite (p : ℕ × ℕ) (hp : p ∈ A) : volume (E p) ≠ ⊤ := by
    have hSubArc := hArc p hp
    let c := standardDirichletCenter p
    let R := 1 / ((p.1 : ℝ) * Real.sqrt (n : ℝ))
    have hI : E p ⊆ Set.Icc (c - R) (c + R) := by
      intro t ht
      have h : |t - c| ≤ R := hSubArc ht
      obtain ⟨hLeft, hRight⟩ := abs_le.mp h
      exact ⟨by linarith only [hLeft], by linarith only [hRight]⟩
    exact measure_ne_top_of_subset hI (by simp [Real.volume_Icc])
  calc
    _ ≤ volume.real (⋃ p ∈ B, E p ∩ J) :=
      measureReal_mono hSub (measure_ne_top_of_subset hUnion hJ)
    _ ≤ ∑ p ∈ B, volume.real (E p ∩ J) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ B, r := by
      apply sum_le_sum
      intro p hp
      have hpA := (mem_filter.mp hp).1
      exact (measureReal_mono Set.inter_subset_left (hFinite p hpA)).trans (hMass p hpA)
    _ = (B.card : ℝ) * r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hr

/-- A uniform total length bound inside each standard arc controls the frozen
prime energy through the variation on the unit mesh. -/
theorem frozenPrimeEnergy_le_of_standardArc_occupancy {n : ℕ} (hn : 0 < n)
    (A : Finset (ℕ × ℕ)) (E : (ℕ × ℕ) → Set ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hden : ∀ p ∈ A, 0 < p.1 ∧ (p.1 : ℝ) ≤ Real.sqrt n ∧ p.2.Coprime p.1)
    (hArc : ∀ p ∈ A, E p ⊆ standardDirichletClosedArc (Real.sqrt n) p)
    (hMass : ∀ p ∈ A, volume.real (E p) ≤ r)
    {D : Set ℝ} (hD : MeasurableSet D) (hUnit : D ⊆ Set.Ioc (0 : ℝ) 1)
    (hCover : ∀ t ∈ D, ∃ p ∈ A, t ∈ E p) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
      6 * (1 + 4 * Real.pi) * Real.log 4 * r * (n : ℝ)^2 * Real.log (n : ℝ) := by
  let S := frozenPrimeSupport n
  let c (k : ℕ) := (Real.log (k : ℝ) : ℂ)
  let F (t : ℝ) := ‖frozenPrimeSpectrum n t‖^2
  let dF := polynomialEnergyDerivative S c
  let δ : ℝ := 6 * r * (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : δ * (1 / (n : ℝ)) = 6 * r := by dsimp [δ]; field_simp [hnR.ne']
  have hDeriv (t : ℝ) : HasDerivAt F (dF t) t := hasDerivAt_polynomial_energy S c t
  have hCell (i : ℕ) (_hi : i < n) : volume.real (D ∩ periodCell n i) ≤ δ * (1 / (n : ℝ)) := by
    rw [hδ]
    exact standardDirichlet_occupancy_cell hn i A E hr hden hArc hMass hCover
  have hIntegral := setIntegral_le_of_grid_density_and_variation hn hD hUnit
    (continuous_polynomialEnergyDerivative S c) hDeriv (fun t => sq_nonneg _) hCell
  have hSupport (k : ℕ) (hk : k ∈ S) : k ≤ n :=
    Nat.le_of_lt_succ (mem_range.mp ((mem_filter.mp hk).1))
  have hCoeff : (∑ k ∈ S, ‖c k‖^2) = ∫ t in (0 : ℝ)..1, F t := by
    dsimp only [F]
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum, finite_polynomial_parseval, S, c]
  have hVar : (∫ t in (0 : ℝ)..1, |dF t|) ≤
      4 * Real.pi * (n : ℝ) * (∫ t in (0 : ℝ)..1, F t) := by
    rw [← hCoeff]
    exact polynomial_energy_variation_le hn S c hSupport
  have hCheb : (∫ t in (0 : ℝ)..1, F t) ≤ Real.log 4 * (n : ℝ) * Real.log (n : ℝ) :=
    integral_frozenPrimeSpectralEnergy_le_chebyshev n
  rw [hδ] at hIntegral
  calc
    _ ≤ δ * (∫ t in (0 : ℝ)..1, F t) + 6 * r * (∫ t in (0 : ℝ)..1, |dF t|) := hIntegral
    _ ≤ δ * (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) +
        6 * r * (4 * Real.pi * (n : ℝ) * (Real.log 4 * (n : ℝ) * Real.log (n : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hCheb (by dsimp [δ]; positivity))
        (mul_le_mul_of_nonneg_left (hVar.trans (mul_le_mul_of_nonneg_left hCheb (by positivity)))
          (by positivity))
    _ = _ := by dsimp [δ]; ring

/-- Arbitrarily small linear energy for any family of reduced standard arcs
whose selected pieces have total length at most `1/(n*(1+log n)^2)` per arc. -/
theorem eventually_frozenPrimeEnergy_le_of_standardArc_occupancy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Finset (ℕ × ℕ)) (E : (ℕ × ℕ) → Set ℝ) (D : Set ℝ),
      (∀ p ∈ A, 0 < p.1 ∧ (p.1 : ℝ) ≤ Real.sqrt n ∧ p.2.Coprime p.1) →
      (∀ p ∈ A, E p ⊆ standardDirichletClosedArc (Real.sqrt n) p) →
      (∀ p ∈ A, volume.real (E p) ≤ 1 / ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2)) →
      MeasurableSet D → D ⊆ Set.Ioc (0 : ℝ) 1 →
      (∀ t ∈ D, ∃ p ∈ A, t ∈ E p) →
      (∫ t in D, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤ ε * (n : ℝ) := by
  let C : ℝ := 6 * (1 + 4 * Real.pi) * Real.log 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop (C / ε)] with n hn hLarge
  intro A E D hden hArc hMass hD hUnit hCover
  let L := 1 + Real.log (n : ℝ)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hLogL : Real.log (n : ℝ) ≤ L := by dsimp [L]; linarith
  have hεL : C ≤ ε * L := by
    change C / ε ≤ Real.log (n : ℝ) at hLarge
    rw [mul_comm ε L]
    exact (div_le_iff₀ hε).mp (hLarge.trans hLogL)
  have hBound := frozenPrimeEnergy_le_of_standardArc_occupancy hn A E
    (show 0 ≤ 1 / ((n : ℝ) * L ^ 2) by positivity) hden hArc hMass hD hUnit hCover
  change _ ≤ C * (1 / ((n : ℝ) * L ^ 2)) * (n : ℝ) ^ 2 * Real.log (n : ℝ) at hBound
  calc
    _ ≤ C * (1 / ((n : ℝ) * L ^ 2)) * (n : ℝ) ^ 2 * Real.log (n : ℝ) := hBound
    _ ≤ C * (1 / ((n : ℝ) * L ^ 2)) * (n : ℝ) ^ 2 * L :=
      mul_le_mul_of_nonneg_left hLogL (by positivity)
    _ = (C / L) * (n : ℝ) := by field_simp [hnR.ne', hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mpr hεL) hnR.le

/-- The arc occupancy estimate on an arbitrary measurable part of the
original frozen mask. The length is measured after intersecting with that mask. -/
theorem frozenMask_standardArc_occupancy {n : ℕ} (hn : 0 < n)
    (A : Finset (ℕ × ℕ)) (U : Set ℝ) (hU : MeasurableSet U) {r : ℝ} (hr : 0 ≤ r)
    (hden : ∀ p ∈ A, 0 < p.1 ∧ (p.1 : ℝ) ≤ Real.sqrt n ∧ p.2.Coprime p.1) :
    let D := (Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n) ∩ U
    (D ⊆ ⋃ p ∈ A, standardDirichletClosedArc (Real.sqrt n) p) →
    (∀ p ∈ A, volume.real (D ∩ standardDirichletClosedArc (Real.sqrt n) p) ≤ r) →
    (∫ t in D, ‖frozenPrimeSpectrum n t‖ ^ 2) ≤
      6 * (1 + 4 * Real.pi) * Real.log 4 * r * (n : ℝ)^2 * Real.log (n : ℝ) := by
  intro D hCover hMass
  let E (p : ℕ × ℕ) := D ∩ standardDirichletClosedArc (Real.sqrt n) p
  have hD : MeasurableSet D := (measurableSet_Ioc.inter (measurable_primeRowMask n)).inter hU
  have hI : D ⊆ Set.Ioc (0 : ℝ) 1 := fun _ ht => ht.1.1
  apply frozenPrimeEnergy_le_of_standardArc_occupancy hn A E hr hden
    (fun _ _ => Set.inter_subset_right) hMass hD hI
  intro t ht
  obtain ⟨p, hp, htArc⟩ := Set.mem_iUnion₂.mp (hCover ht)
  exact ⟨p, hp, ht, htArc⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.standardDirichlet_card_intersect_cell
#print axioms Goldbach.PrivateResearch.frozenPrimeEnergy_le_of_standardArc_occupancy
#print axioms Goldbach.PrivateResearch.eventually_frozenPrimeEnergy_le_of_standardArc_occupancy
#print axioms Goldbach.PrivateResearch.frozenMask_standardArc_occupancy
