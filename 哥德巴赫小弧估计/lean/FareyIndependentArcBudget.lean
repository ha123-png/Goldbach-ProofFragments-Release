import FareyThinArcSampling
import FrozenPrimeRowTarget

open Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- A simultaneous bound for common displacements from a finite list of real
centers pays for the corresponding union of intervals. -/
private theorem integral_centered_arcs_of_samples {ι : Type*} {D : Set ℝ}
    (hD : MeasurableSet D) (hI : D ⊆ Set.Icc 0 1)
    (S : Finset ι) (center : ι → ℝ) {R K : ℝ} (hR : 0 ≤ R)
    (F : ℝ → ℝ) (hF : Continuous F) (hF₀ : ∀ t, 0 ≤ F t)
    (hCover : ∀ t ∈ D, ∃ i ∈ S, t ∈ Set.Icc (-R + center i) (R + center i))
    (hSample : ∀ u ∈ Set.Icc (-R) R, (∑ i ∈ S, F (u + center i)) ≤ K) :
    (∫ t in D, F t) ≤ 2 * R * K := by
  classical
  let J (i : ι) : Set ℝ := Set.Icc (-R + center i) (R + center i)
  let g (i : ι) : ℝ → ℝ := (J i).indicator F
  have hInt : IntegrableOn F D := hF.continuousOn.integrableOn_Icc.mono_set hI
  have hgInt (i) : IntegrableOn (g i) D := hInt.indicator measurableSet_Icc
  have hMajor (t : ℝ) (ht : t ∈ D) : F t ≤ ∑ i ∈ S, g i t := by
    obtain ⟨i, hi, htJ⟩ := hCover t ht
    have h := single_le_sum (f := fun i => g i t)
      (fun j _ => Set.indicator_nonneg (fun u _ => hF₀ u) t) hi
    simpa only [g, Set.indicator_of_mem (show t ∈ J i from htJ)] using h
  have hSum := setIntegral_mono_on hInt
    (integrable_finsetSum S (fun i _ => hgInt i)) hD hMajor
  rw [integral_finsetSum S (fun i _ => hgInt i)] at hSum
  have hCharge (i) : (∫ t in D, g i t) ≤ ∫ t in J i, F t := by
    change (∫ t in D, (J i).indicator F t) ≤ _
    rw [setIntegral_indicator (show MeasurableSet (J i) from measurableSet_Icc)]
    exact setIntegral_mono_set hF.continuousOn.integrableOn_Icc (Filter.Eventually.of_forall hF₀)
      (Filter.Eventually.of_forall fun _ ht => ht.2)
  have hArc (i) : (∫ t in J i, F t) = ∫ u in (-R)..R, F (u + center i) := by
    rw [intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le
        (show -R + center i ≤ R + center i by linarith only [hR]),
      ← integral_Icc_eq_integral_Ioc]
  have hc (i : ι) : Continuous (fun u : ℝ => F (u + center i)) :=
    hF.comp (continuous_id.add continuous_const)
  have hAll : Continuous (fun u : ℝ => ∑ i ∈ S, F (u + center i)) :=
    continuous_finsetSum _ (fun i _ => hc i)
  calc
    _ ≤ ∑ i ∈ S, ∫ t in J i, F t := hSum.trans (sum_le_sum fun i _ => hCharge i)
    _ = ∫ u in (-R)..R, ∑ i ∈ S, F (u + center i) := by
      simp_rw [hArc]
      exact (intervalIntegral.integral_finsetSum
        (fun i _ => (hc i).intervalIntegrable _ _)).symm
    _ ≤ ∫ _u in (-R)..R, K := intervalIntegral.integral_mono_on (neg_le_self hR)
      (hAll.intervalIntegrable _ _) intervalIntegrable_const hSample
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- One interval of common half-width around each independently shifted center. -/
noncomputable def independentFareyNeighborhood (n : ℕ) (s : ℕ → ℕ → ℝ) (R : ℝ) : Set ℝ :=
  ⋃ q ∈ Icc 1 (Nat.sqrt n), ⋃ a ∈ (range q).filter (fun a => a.Coprime q),
    Set.Icc (-R + ((a : ℝ) / q + s q a)) (R + ((a : ℝ) / q + s q a))

theorem independentFareyNeighborhood_measurable (n : ℕ) (s : ℕ → ℕ → ℝ) (R : ℝ) :
    MeasurableSet (independentFareyNeighborhood n s R) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc

/-- Independent offsets in a common band of width `1/(2n)` have a uniform
energy budget on every covered measurable part of the unit interval. -/
theorem frozenPrimeEnergy_independent_farey_arcs {n : ℕ} (hn : 1 ≤ n)
    (s : ℕ → ℕ → ℝ) (b : ℝ)
    (hs : ∀ q ∈ Icc 1 (Nat.sqrt n), ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      |s q a - b| ≤ 1 / (4 * (n : ℝ)))
    {R : ℝ} (hR : 0 ≤ R) {D : Set ℝ} (hD : MeasurableSet D)
    (hI : D ⊆ Set.Icc 0 1) (hCover : D ⊆ independentFareyNeighborhood n s R) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
      2 * R * (5 * Real.log 4 * (n : ℝ)^2 * Real.log (n : ℝ)) := by
  let F (t : ℝ) : ℝ := ‖frozenPrimeSpectrum n t‖^2
  let A (q : ℕ) := (range q).filter (fun a => a.Coprime q)
  let S : Finset (Σ _q : ℕ, ℕ) := (Icc 1 n.sqrt).sigma A
  let center (p : Σ _q : ℕ, ℕ) : ℝ := (p.2 : ℝ) / p.1 + s p.1 p.2
  have hF : Continuous F := by
    dsimp [F]
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  refine integral_centered_arcs_of_samples hD hI S center hR F hF (fun _ => sq_nonneg _) ?_ ?_
  · intro t ht
    have h := hCover ht
    simp only [independentFareyNeighborhood, Set.mem_iUnion, exists_prop] at h
    obtain ⟨q, hq, a, ha, htArc⟩ := h
    exact ⟨⟨q, a⟩, mem_sigma.mpr ⟨hq, ha⟩, htArc⟩
  · intro u _
    simpa only [S, sum_sigma, center, F, add_comm u] using
      frozenPrimeSpectrum_independent_farey_sample_le hn s b u hs

/-- A single explicit half-width that costs at most `n/4608`. -/
noncomputable def independentThinFareyRadius (n : ℕ) : ℝ :=
  1 / (92160 * (n : ℝ) * Real.log (n : ℝ))

theorem frozenPrimeEnergy_independent_thin_farey {n : ℕ} (hn : 2 ≤ n)
    (s : ℕ → ℕ → ℝ) (b : ℝ)
    (hs : ∀ q ∈ Icc 1 (Nat.sqrt n), ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      |s q a - b| ≤ 1 / (4 * (n : ℝ)))
    {D : Set ℝ} (hD : MeasurableSet D) (hI : D ⊆ Set.Icc 0 1)
    (hCover : D ⊆ independentFareyNeighborhood n s (independentThinFareyRadius n)) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ (n : ℝ) / 4608 := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hp : (0 : ℝ) < n := zero_lt_one.trans hn₁
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn₁
  let R := independentThinFareyRadius n
  have hR : 0 ≤ R := by dsimp [R, independentThinFareyRadius]; positivity
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ 2 * R * (5 * Real.log 4 * (n : ℝ)^2 * Real.log (n : ℝ)) :=
      frozenPrimeEnergy_independent_farey_arcs (by omega) s b hs hR hD hI hCover
    _ ≤ 2 * R * (10 * (n : ℝ)^2 * Real.log (n : ℝ)) := by
      gcongr
      linarith only [hlog4]
    _ = _ := by
      dsimp [R, independentThinFareyRadius]
      field_simp [hp.ne', hlog.ne']
      ring

theorem frozenMask_independent_thin_farey {n : ℕ} (hn : 2 ≤ n)
    (s : ℕ → ℕ → ℝ) (b : ℝ)
    (hs : ∀ q ∈ Icc 1 (Nat.sqrt n), ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      |s q a - b| ≤ 1 / (4 * (n : ℝ))) :
    (∫ t in (Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n) ∩
      independentFareyNeighborhood n s (independentThinFareyRadius n),
      ‖frozenPrimeSpectrum n t‖^2) ≤ (n : ℝ) / 4608 := by
  apply frozenPrimeEnergy_independent_thin_farey hn s b hs
  · exact (measurableSet_Ioc.inter (measurable_primeRowMask n)).inter
      (independentFareyNeighborhood_measurable _ _ _)
  · intro t ht
    exact Set.Ioc_subset_Icc_self ht.1.1
  · exact Set.inter_subset_right

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenPrimeEnergy_independent_farey_arcs
#print axioms Goldbach.PrivateResearch.frozenPrimeEnergy_independent_thin_farey
#print axioms Goldbach.PrivateResearch.frozenMask_independent_thin_farey

