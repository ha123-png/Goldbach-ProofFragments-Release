import DyadicOrbitErrorScale
import DyadicOrbitExteriorEnergy
import FrozenOrbitMainBudget
import FrozenCubePrefixBudget
import OrbitRationalModelEnvelope

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

noncomputable def smallOrbitBase (n : ℕ) : Set ℝ :=
  ⋃ q ∈ Icc 1 (frozenOrbitHeight n / 2),
    ⋃ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      orbitArc q a ((frozenOrbitHeight n : ℝ)/n)

theorem smallOrbitBase_measurable (n : ℕ) : MeasurableSet (smallOrbitBase n) :=
  MeasurableSet.iUnion fun _q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _a => MeasurableSet.iUnion fun _ => measurableSet_Icc

private theorem smallOrbitBase_centers (n : ℕ) (u : ℝ) (hu : u ∈ smallOrbitBase n) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ frozenOrbitHeight n / 2 ∧ a.Coprime q ∧
      |u-(a:ℝ)/q| ≤ (frozenOrbitHeight n : ℝ)/n := by
  simp only [smallOrbitBase, Set.mem_iUnion, exists_prop, orbitArc, Set.mem_Icc] at hu
  obtain ⟨q,hq,a,ha,hl,hr⟩ := hu
  exact ⟨q,a,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,(mem_filter.mp ha).2,
    abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩⟩

private theorem reduced_model_far_on_frozen {n q a : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hqW : q ≤ frozenOrbitHeight n) (haq : a ≤ q) (ha : a.Coprime q) {t : ℝ}
    (ht : t ∈ primeRowMask n) : 1 ≤ (n : ℝ)*|t-(a : ℝ)/q| := by
  have hex : t ∉ primeRowArc n (frozenOrbitHeight n) (frozenOrbitHeight n : ℝ) := by
    simpa only [frozenOrbitHeight, Nat.cast_pow] using ht.1.2
  have hd : (frozenOrbitHeight n : ℝ)/((q : ℝ)*n) < |t-(a : ℝ)/q| := by
    apply lt_of_not_ge
    exact fun hb => hex ⟨q,a,hq,hqW,haq,ha,hb⟩
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hW : (q : ℝ) ≤ frozenOrbitHeight n := by exact_mod_cast hqW
  have hx := (div_lt_iff₀ (mul_pos hqr hnr)).mp hd
  by_contra! h
  nlinarith only [hx, hW, mul_lt_mul_of_pos_left h hqr]

/-- All points removed by the dyadic orbit of the small rational arcs have
negligible *actual* frozen prime energy, with each model center charged once. -/
theorem eventually_frozen_orbit_arc_energy_of_residual
    (hResidual : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let P := orbitDepthCutoff n
      let r := (frozenOrbitHeight n : ℝ)/n
      (∑ q ∈ Icc 1 P, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        ∫ t in Set.Icc ((a:ℝ)/q-r) ((a:ℝ)/q+r),
          ‖fullPrimeLogSeries n t-nearRootRationalModel n q (t-(a:ℝ)/q)‖^2) ≤ δ*n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
      let G := dyadicOrbitAvoid (shallowPacketDepth n) (smallOrbitBase n)
      (∫ t in D \ G, ‖frozenPrimeSpectrum n t‖^2) ≤ ε * n := by
  have he : 0 < ε/8 := by positivity
  filter_upwards [eventually_orbit_residual_scale (C := 0) le_rfl he,
    eventually_integral_frozenOrbitModelEnvelope_le he,
    eventually_frozenCubePrefixSpectrum_energy_le_on he, hResidual (ε/8) he]
    with n hScale hMain hPrefix hR
  let W := frozenOrbitHeight n
  let j := shallowPacketDepth n
  let r := (W : ℝ)/(n : ℝ)
  let B := smallOrbitBase n
  let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
  let G := dyadicOrbitAvoid j B
  obtain ⟨hn,_,hr48,hgap,_⟩ := hScale
  have hn0 : 0 < n := by omega
  have hBm : MeasurableSet B := smallOrbitBase_measurable n
  have hEm : MeasurableSet (D \ G) := (measurableSet_Ioc.inter (measurable_primeRowMask n)).diff
    (dyadicOrbitAvoid_measurable j hBm)
  have hED : D \ G ⊆ Set.Ioc 0 1 ∩ primeRowMask n := Set.sdiff_subset
  have hI : D \ G ⊆ Set.Icc 0 1 := fun _ h => Set.Ioc_subset_Icc_self (hED h).1
  have hBase : ∀ u ∈ B, ∃ q a : ℕ, 0 < q ∧ q ≤ W/2 ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ r :=
    smallOrbitBase_centers n
  have hHit : ∀ t ∈ D \ G, ∃ z : ℤ, t + (z : ℝ)/(2 : ℝ)^(j+1) ∈ B := by
    intro t ht
    simpa only [G, dyadicOrbitAvoid, Set.mem_ofPred_eq, not_forall, not_not] using ht.2
  let M (q a : ℕ) (t : ℝ) := nearRootRationalModel n q (t-(a : ℝ)/q)
  let F := fullPrimeLogSeries n
  let E (q a : ℕ) (t : ℝ) := F t - M q a t
  have hF : Continuous F := by unfold F fullPrimeLogSeries primeSeriesPhase; fun_prop
  have hE (q a : ℕ) : Continuous (E q a) := by
    unfold E M F fullPrimeLogSeries nearRootRationalModel sharpUnitExpSum primeSeriesPhase
    fun_prop
  have hEnergy := integral_dyadicOrbit_hit_energy_le (W := W) (depth := j+1) (r := r)
    hEm hI hBase hHit hgap hF (frozenCubePrefixSpectrum_continuous n) hE
    (M := M) (fun q a _ _ _ t => by dsimp [E]; abel)
    (fun q a hμ t => nearRootRationalModel_eq_zero_of_moebius_eq_zero n (t-(a:ℝ)/q) hμ)
    (fun q a hq hqW haq ha t ht hdist => twice_norm_nearRootRationalModel_sq_le_envelope
      (by omega) hq (hdist.trans (by linarith only [hr48])) (reduced_model_far_on_frozen hn0 hq hqW haq ha (hED ht).2))
  have hM := hMain (D \ G) hED
  have hU := hPrefix (Set.Icc (0:ℝ) 1) (Set.Subset.refl _)
  change (∫ t in D \ G, ‖frozenPrimeSpectrum n t‖^2) ≤ ε * (n : ℝ)
  simp_rw [frozenPrimeSpectrum_eq_full_sub_cubePrefix]
  dsimp only [E,F,M,orbitArc] at hEnergy
  dsimp only [orbitDepthCutoff] at hR
  linarith only [hEnergy,hR,hM,hU]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozen_orbit_arc_energy_of_residual
