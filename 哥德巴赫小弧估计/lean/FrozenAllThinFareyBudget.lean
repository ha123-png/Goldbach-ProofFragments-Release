import FareyThinArcSampling
import FrozenSparseRationalArcs
import FrozenPrimeRowTarget

open Filter MeasureTheory
namespace Goldbach.PrivateResearch
open Finset

/-- Common thin neighborhoods of the unique representatives in [0,1) of
every reduced rational of denominator at most sqrt(n). -/
noncomputable def thinFareyNeighborhood (n : ℕ) : Set ℝ :=
  ⋃ q ∈ Icc 1 n.sqrt, ⋃ a ∈ (range q).filter (fun a => a.Coprime q),
    orbitArc q a (1 / ((n:ℝ)*(1+Real.log n)^3))

theorem thinFareyNeighborhood_measurable (n : ℕ) : MeasurableSet (thinFareyNeighborhood n) :=
  MeasurableSet.iUnion fun _q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _a => MeasurableSet.iUnion fun _ => measurableSet_Icc

/-- The common thin cores at *all* Farey denominators through sqrt(n)
are negligible for the true spectrum, uniformly in the chosen subset. -/
theorem frozenPrimeEnergy_all_thin_farey {n : ℕ} (hn : 1 ≤ n) {D : Set ℝ}
    (hD : MeasurableSet D) (hI : D ⊆ Set.Icc 0 1) (hF : D ⊆ thinFareyNeighborhood n) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ 6*(n:ℝ)/(1+Real.log n) := by
  let Q := Icc 1 n.sqrt
  let A (q : ℕ) := (range q).filter (fun a => a.Coprime q)
  let L := 1+Real.log (n:ℝ)
  let r := 1/((n:ℝ)*L^3)
  let F (t : ℝ) := ‖frozenPrimeSpectrum n t‖^2
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hc : Continuous F := by dsimp [F]; simp_rw [frozenPrimeSpectrum,residualPolynomial_eq_sum]; fun_prop
  have hCover (t : ℝ) (ht : t ∈ D) : ∃ q ∈ Q, ∃ a ∈ A q, t ∈ orbitArc q a r := by
    have hm := hF ht
    simpa only [thinFareyNeighborhood,Set.mem_iUnion,exists_prop] using hm
  have hs (β : ℝ) (_ : β ∈ Set.Icc (-r) r) :
      (∑ q ∈ Q, ∑ a ∈ A q, F ((a:ℝ)/q+β)) ≤ 3*(n:ℝ)^2*L^2 :=
    frozenPrimeSpectrum_farey_sample_le hn β
  have h := integral_common_rational_arcs_of_samples hD hI Q A (by dsimp only [r]; positivity)
    F hc (fun _ => sq_nonneg _) hCover hs
  apply h.trans_eq
  change 2*(1/((n:ℝ)*L^3))*(3*(n:ℝ)^2*L^2) = 6*(n:ℝ)/L
  field_simp
  ring

theorem eventually_frozenMask_all_thin_farey {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (Set.Ioc (0:ℝ) 1 ∩ primeRowMask n) ∩ thinFareyNeighborhood n,
        ‖frozenPrimeSpectrum n t‖^2) ≤ ε*n := by
  have hl : Tendsto (fun n : ℕ => 1 + Real.log (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1:ℕ), hl.eventually_ge_atTop (6/ε)] with n hn hLarge
  let L := 1+Real.log (n:ℝ)
  let D := (Set.Ioc (0:ℝ) 1 ∩ primeRowMask n) ∩ thinFareyNeighborhood n
  have hD : MeasurableSet D := (measurableSet_Ioc.inter (measurable_primeRowMask n)).inter
    (thinFareyNeighborhood_measurable n)
  have hI : D ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hE : 6 ≤ ε*L := calc
    6 ≤ L*ε := (div_le_iff₀ hε).mp hLarge
    _ = ε*L := mul_comm _ _
  apply (frozenPrimeEnergy_all_thin_farey hn hD hI (show D ⊆ thinFareyNeighborhood n from Set.inter_subset_right)).trans
  apply (div_le_iff₀ hLpos).mpr
  calc
    6*(n:ℝ) ≤ (ε*L)*(n:ℝ) := mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg _)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenPrimeEnergy_all_thin_farey
#print axioms Goldbach.PrivateResearch.eventually_frozenMask_all_thin_farey
