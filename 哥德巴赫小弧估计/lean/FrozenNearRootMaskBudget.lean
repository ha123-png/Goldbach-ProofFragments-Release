import FrozenSparseNearRootBand
import SparseNearRootVaughanSource
import FrozenPrimeRowTarget

open Filter Finset MeasureTheory
namespace Goldbach.PrivateResearch
open ImprovedPacketTail (length packet)

/-- The union of standard reduced arcs charged to the chosen denominators. -/
noncomputable def sparseNearRootArcs (n : ℕ) (Q : Finset ℕ) : Set ℝ :=
  ⋃ q ∈ Q, ⋃ a ∈ (range q).filter (fun a => a.Coprime q),
    orbitArc q a (1/((q:ℝ)*Real.sqrt n))

private theorem sparseNearRootArcs_measurable (n : ℕ) (Q : Finset ℕ) :
    MeasurableSet (sparseNearRootArcs n Q) :=
  MeasurableSet.iUnion fun _q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _a => MeasurableSet.iUnion fun _ => measurableSet_Icc

theorem eventually_frozenMask_sparse_near_root_arcs {ε Csize : ℝ} (hε : 0 < ε)
    (hSize : 0 ≤ Csize) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Finset ℕ,
      (Q.card:ℝ) ≤ Csize*(n:ℝ)^(1/50:ℝ)*(1+Real.log n)^d →
      (∀ q ∈ Q, (n:ℝ)^(49/100:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ Real.sqrt n) →
      (∫ t in (Set.Ioc (0:ℝ) 1 ∩ primeRowMask n) ∩ sparseNearRootArcs n Q,
        ‖frozenPrimeSpectrum n t‖^2) ≤ ε*n := by
  filter_upwards [eventually_sparse_near_root_true_energy sparseNearRootMangoldtVaughanInput_verified
    hε hSize d] with n hR
  intro Q hCard hQ
  let D := (Set.Ioc (0:ℝ) 1 ∩ primeRowMask n) ∩ sparseNearRootArcs n Q
  have hD : MeasurableSet D := (measurableSet_Ioc.inter (measurable_primeRowMask n)).inter
    (sparseNearRootArcs_measurable n Q)
  have hI : D ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1.1
  have hL : 0 ≤ Real.log (1 + Real.log (n:ℝ)) := Real.log_nonneg
    (by linarith only [Real.log_natCast_nonneg n])
  apply hR 0 Q D (Nat.zero_le _) (by push_cast; linarith only [hL]) hCard hQ hD hI
  · intro t ht
    have hp := ht.1.2.1.1.2
    have hk : 0 < (length n : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left 1 _)
    have hh := (lt_div_iff₀ hk).mp hp
    simp only [latePacketSet,Set.mem_ofPred_eq,Nat.sub_zero,pow_zero,one_mul]
    linarith only [hh]
  · intro t ht
    have hu := ht.2
    simp only [sparseNearRootArcs,Set.mem_iUnion,exists_prop,orbitArc,Set.mem_Icc] at hu
    obtain ⟨q,hq,a,ha,hl,hr⟩ := hu
    exact ⟨q,hq,a,mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,
      abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_frozenMask_sparse_near_root_arcs
