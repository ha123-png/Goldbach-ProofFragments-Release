import FrozenPrimeCrossResidue

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (packet)

/-- The original packet split at a depth that can be much smaller than half its length. -/
def earlyPacketSet (j : ℕ) : Set ℝ := {t | (j : ℝ)/2 < packet j t}

def latePacketSet (k j : ℕ) : Set ℝ :=
  {t | ((k-j : ℕ) : ℝ)/2 < packet (k-j) ((2 : ℝ)^j * t)}

theorem earlyPacketSet_measurable (j : ℕ) : MeasurableSet (earlyPacketSet j) := by
  apply measurableSet_lt measurable_const
  unfold packet
  fun_prop

theorem latePacketSet_measurable (k j : ℕ) : MeasurableSet (latePacketSet k j) := by
  apply measurableSet_lt measurable_const
  unfold packet
  fun_prop

theorem latePacketSet_of_half {k j : ℕ} (hj : j ≤ k) {t : ℝ}
    (hHalf : (k : ℝ)/2 < packet k t) (hEarly : t ∉ earlyPacketSet j) :
    t ∈ latePacketSet k j := by
  change ¬ (j : ℝ)/2 < packet j t at hEarly
  change ((k-j : ℕ) : ℝ)/2 < packet (k-j) ((2 : ℝ)^j*t)
  have hSplit := packet_prefix_tail j (k-j) t
  rw [Nat.add_sub_of_le hj] at hSplit
  rw [Nat.cast_sub hj]
  linarith only [hHalf, le_of_not_gt hEarly, hSplit]

theorem latePacketSet_step (k j : ℕ) (t : ℝ) :
    t + 1 / (2 : ℝ)^(j+1) ∈ latePacketSet k j ↔ t ∈ latePacketSet k j := by
  have hs : (2 : ℝ)^j * (t + 1 / (2 : ℝ)^(j+1)) = (2 : ℝ)^j*t+1/2 := by
    rw [pow_succ]
    have hp : (2 : ℝ)^j ≠ 0 := by positivity
    field_simp
  have hp (u : ℝ) : packet (k-j) (u+1/2) = packet (k-j) u := by
    unfold packet
    apply sum_congr rfl
    intro i _
    have he : 2 * Real.pi * (2 : ℝ)^(i+1) * (u+1/2) =
        2 * Real.pi * (2 : ℝ)^(i+1) * u + ((2^i : ℕ) : ℝ)*(2*Real.pi) := by
      push_cast
      rw [pow_succ]
      ring
    rw [he, Real.cos_add_nat_mul_two_pi]
  change ((k-j : ℕ) : ℝ)/2 < packet (k-j) ((2 : ℝ)^j*(t+1/(2 : ℝ)^(j+1))) ↔
    ((k-j : ℕ) : ℝ)/2 < packet (k-j) ((2 : ℝ)^j*t)
  rw [hs, hp]

/-- The guard rejects every dyadic translate of a forbidden set, including
integer translates. Its periodicity is independent of periodicity of the forbidden set. -/
def dyadicOrbitAvoid (j : ℕ) (B : Set ℝ) : Set ℝ :=
  {t | ∀ z : ℤ, t + (z : ℝ)/(2 : ℝ)^(j+1) ∉ B}

theorem dyadicOrbitAvoid_measurable (j : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (dyadicOrbitAvoid j B) := by
  have he : dyadicOrbitAvoid j B =
      ⋂ z : ℤ, (fun t : ℝ => t + (z : ℝ)/(2 : ℝ)^(j+1)) ⁻¹' Bᶜ := by
    ext t
    simp [dyadicOrbitAvoid]
  rw [he]
  exact MeasurableSet.iInter fun z => (measurable_id.add measurable_const) hB.compl

theorem dyadicOrbitAvoid_step (j : ℕ) (B : Set ℝ) (t : ℝ) :
    t + 1/(2 : ℝ)^(j+1) ∈ dyadicOrbitAvoid j B ↔ t ∈ dyadicOrbitAvoid j B := by
  change (∀ z : ℤ, t + 1/_ + (z : ℝ)/_ ∉ B) ↔ (∀ z : ℤ, t + (z : ℝ)/_ ∉ B)
  constructor
  · intro h z
    have e := h (z-1)
    rw [Int.cast_sub, Int.cast_one] at e
    convert e using 2; ring
  · intro h z
    have e := h (z+1)
    rw [Int.cast_add, Int.cast_one] at e
    convert e using 2; ring

/-- On the high-prefix part of an arbitrary mask the discarded congruence class
has a small signed integral, even for depth on the scale of log log n. -/
theorem prefix_energy_le_cross_at_shallow_depth {D : Set ℝ} (hD : MeasurableSet D)
    (hI : D ⊆ Set.Icc 0 1) {n j : ℕ} (hj : 0 < j)
    (hDepth : 56 * Real.log (1 + Real.log n) ≤ (j : ℝ)) :
    (∫ t in D ∩ earlyPacketSet j, ‖frozenPrimeSpectrum n t‖^2) ≤
      (∫ t in D ∩ earlyPacketSet j, frozenPrimeCrossResidue n j t) +
        (n : ℝ)/(1+Real.log n)^5 := by
  have hScale : 14 * (j : ℝ) * Real.log (1 + Real.log n) ≤ ((j : ℝ) - (j : ℝ)/2)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hDepth)]
  exact integral_frozenPrimeEnergy_le_crossResidue_add (hD.inter (earlyPacketSet_measurable j))
    (Set.inter_subset_left.trans hI) n (k := j) (j := j) le_rfl hj (fun _ ht => ht.2)
    (by have := Nat.cast_nonneg (α := ℝ) j; linarith) hScale

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.prefix_energy_le_cross_at_shallow_depth
