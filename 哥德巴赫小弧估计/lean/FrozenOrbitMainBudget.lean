import Conjectures.Goldbach.PacketAllRationalModelMass
import DyadicOrbitErrorScale
import DyadicOrbitExteriorEnergy

open Filter Finset MeasureTheory
open scoped Interval

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private noncomputable def packetModelMask (n : ℕ) : Set ℝ :=
  let Q := (Nat.log 2 (n + 2)) ^ 2
  {t : ℝ | t ∉ primeRowArc n Q (Q : ℝ) ∧ (1 / 2 : ℝ) < packet (length n) t / (length n : ℝ)}

-- The countable union is the measurability argument for primeRowArc from FrozenPrimeRowTarget.
private theorem measurable_modelArcs (n Q : ℕ) : MeasurableSet (primeRowArc n Q (Q : ℝ)) := by
  let I := {z : ℕ × ℕ // 1 ≤ z.1 ∧ z.1 ≤ Q ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1}
  have h : primeRowArc n Q (Q : ℝ) = ⋃ i : I,
      {t : ℝ | |t - (i.val.2 : ℝ) / (i.val.1 : ℝ)| ≤ (Q : ℝ) / ((i.val.1 : ℝ) * n)} := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hc, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hQ, ha, hc⟩, ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1,
        i.property.2.2.1, i.property.2.2.2, hi⟩
  rw [h]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet

private theorem measurable_packetModelMask (n : ℕ) : MeasurableSet (packetModelMask n) := by
  have hPacket : Continuous (fun t => packet (length n) t / (length n : ℝ)) := by
    unfold packet
    fun_prop
  exact (measurable_modelArcs n ((Nat.log 2 (n + 2)) ^ 2)).compl.inter
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ) / 2)) hPacket).measurableSet

private theorem primeRowMask_subset_packetModelMask (n : ℕ) :
    primeRowMask n ⊆ packetModelMask n := by
  intro t ht
  exact ht.1.1

private theorem nonneg_packetEnvelope (n W : ℕ) (t : ℝ) :
    0 ≤ orbitModelEnvelope n W t := by
  unfold orbitModelEnvelope
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold orbitModelTerm; positivity

private theorem continuous_packetEnvelope (n W : ℕ) : Continuous (orbitModelEnvelope n W) := by
  unfold orbitModelEnvelope
  apply continuous_finsetSum
  intro q hq
  apply continuous_finsetSum
  intro a _
  have hphi : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
  unfold orbitModelTerm
  have harg : Continuous (fun t : ℝ => (n : ℝ) * (t - (a : ℝ) / q)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  apply continuous_const.div (continuous_const.mul (continuous_const.add (harg.pow 2)))
  intro t
  have hargpos : 0 < 1 + ((n : ℝ) * (t - (a : ℝ) / q)) ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  exact (mul_pos (sq_pos_of_pos hphi) hargpos).ne'

/-- The official rational model budget applies to any subset of the frozen
mask in a unit interval, including subsets selected by the dyadic orbit. -/
theorem eventually_integral_frozenOrbitModelEnvelope_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Set ℝ, D ⊆ Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n →
      (∫ t in D, orbitModelEnvelope n (frozenOrbitHeight n) t) ≤ ε * (n : ℝ) := by
  have hOfficial :
      ∃ N : ℕ, ∀ n ≥ N,
        (∫ t in (0 : ℝ)..1, (packetModelMask n).indicator
          (orbitModelEnvelope n (frozenOrbitHeight n)) t) ≤ ε * (n : ℝ) :=
    Conjectures.Goldbach.PacketAllRationalModelMass ε hε
  obtain ⟨N, hN⟩ := hOfficial
  filter_upwards [eventually_ge_atTop N] with n hn D hD
  let B := packetModelMask n
  have hDB : D ⊆ Set.Ioc (0 : ℝ) 1 ∩ B := fun _ ht =>
    ⟨(hD ht).1, primeRowMask_subset_packetModelMask n (hD ht).2⟩
  calc
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1 ∩ B, orbitModelEnvelope n (frozenOrbitHeight n) t :=
      setIntegral_mono_set
        ((continuous_packetEnvelope n _).continuousOn.integrableOn_Icc.mono_set
          (fun _ ht => Set.Ioc_subset_Icc_self ht.1))
        (Filter.Eventually.of_forall (nonneg_packetEnvelope n _))
        (Filter.Eventually.of_forall (fun _ ht => hDB ht))
    _ = ∫ t in (0 : ℝ)..1, B.indicator (orbitModelEnvelope n (frozenOrbitHeight n)) t := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurable_packetModelMask n)]
    _ ≤ ε * (n : ℝ) := hN n hn

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_integral_frozenOrbitModelEnvelope_le
