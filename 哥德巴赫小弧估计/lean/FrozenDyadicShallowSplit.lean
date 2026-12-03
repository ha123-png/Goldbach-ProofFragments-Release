import DyadicPrefixTailEnergy
import FrozenPrimeRowTarget

open Filter MeasureTheory
open scoped Topology

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- At this explicit depth the high-prefix contribution has the required
logarithmic saving while the full dyadic orbit still has polylogarithmic size. -/
noncomputable def shallowPacketDepth (n : ℕ) : ℕ :=
  ⌈56 * Real.log (1 + Real.log (n : ℝ))⌉₊ + 1

theorem shallowPacketDepth_bounds (n : ℕ) :
    0 < shallowPacketDepth n ∧
    56 * Real.log (1 + Real.log n) ≤ (shallowPacketDepth n : ℝ) ∧
    (2 : ℝ)^(shallowPacketDepth n + 1) ≤ 8 * (1 + Real.log n)^40 := by
  let L : ℝ := 1 + Real.log n
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hLog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hceil := Nat.le_ceil (56 * Real.log L)
  have hceil' := (Nat.ceil_lt_add_one (show 0 ≤ 56 * Real.log L by positivity)).le
  have hj : (shallowPacketDepth n : ℝ) ≤ 56 * Real.log L + 2 := by
    simp only [shallowPacketDepth, Nat.cast_add, Nat.cast_one]
    change (⌈56 * Real.log L⌉₊ : ℝ) + 1 ≤ _
    linarith only [hceil']
  refine ⟨by unfold shallowPacketDepth; omega, ?_, ?_⟩
  · simp only [shallowPacketDepth, Nat.cast_add, Nat.cast_one]
    change 56 * Real.log L ≤ (⌈56 * Real.log L⌉₊ : ℝ) + 1
    linarith only [hceil]
  · have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2upper : 56 * Real.log 2 ≤ 40 := by linarith only [Real.log_two_lt_d9.le]
    have hbound : Real.log 2 * (↑(shallowPacketDepth n + 1) : ℝ) ≤
        Real.log 2 * 3 + Real.log L * 40 := by
      push_cast
      nlinarith only [mul_nonneg h2 (sub_nonneg.mpr hj),
        mul_nonneg hLog (sub_nonneg.mpr h2upper)]
    have he (x : ℝ) (hx : 0 < x) (m : ℕ) :
        Real.exp (Real.log x * (m : ℝ)) = x^m := by
      rw [← Real.rpow_def_of_pos hx, Real.rpow_natCast]
    calc
      _ = Real.exp (Real.log 2 * (↑(shallowPacketDepth n + 1) : ℝ)) := (he _ (by norm_num) _).symm
      _ ≤ Real.exp (Real.log 2 * 3 + Real.log L * 40) := Real.exp_le_exp.mpr hbound
      _ = _ := by
        rw [Real.exp_add, show (3 : ℝ) = ↑(3 : ℕ) by norm_num, he 2 (by norm_num),
          show (40 : ℝ) = ↑(40 : ℕ) by norm_num, he L hp]
        norm_num [L]

theorem eventually_shallowPacketDepth_le : ∀ᶠ n : ℕ in atTop, shallowPacketDepth n ≤ length n := by
  have ht : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hslow := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/224 by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), ht.eventually hslow, ht.eventually_ge_atTop 16]
    with n hn hLog hLarge
  let L : ℝ := 1 + Real.log n
  have hpos : 1 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  change 16 ≤ L at hLarge
  change ‖Real.log L‖ ≤ (1/224 : ℝ) * ‖id L‖ at hLog
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hpos), id_eq,
    Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hpos)] at hLog
  have hlen : L ≤ 2 * (length n : ℝ) + 3 := by
    have h := (packet_length_log_bounds hn).2.trans
      (mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9.le])
        (by positivity))
    dsimp [L]
    linarith only [h]
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 56 * Real.log L by
    exact mul_nonneg (by norm_num) (Real.log_nonneg hpos))).le
  apply (Nat.cast_le (α := ℝ)).mp
  change ((⌈56 * Real.log L⌉₊ + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith only [hceil,hLog,hlen,hLarge]

/-- Applied without altering either rational cutoff or the prime threshold. -/
theorem eventually_frozenMask_dyadic_orbit_split (B : ℕ → Set ℝ)
    (hB : ∀ n, MeasurableSet (B n)) :
    ∀ᶠ n : ℕ in atTop,
      let j := shallowPacketDepth n
      let D := Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n
      let G := dyadicOrbitAvoid j (B n)
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
        (∫ t in D \ G, ‖frozenPrimeSpectrum n t‖^2) +
        (∫ t in (D ∩ G) ∩ earlyPacketSet j, frozenPrimeCrossResidue n j t) +
        (∫ t in (0 : ℝ)..1, (G ∩ latePacketSet (length n) j).indicator (frozenPrimeTrace n j) t) +
        (n : ℝ)/(1+Real.log n)^5 := by
  filter_upwards [eventually_shallowPacketDepth_le] with n hj
  exact dyadic_arc_orbit_split (measurableSet_Ioc.inter (measurable_primeRowMask n)) (hB n)
    Set.inter_subset_left (shallowPacketDepth_bounds n).1 hj (shallowPacketDepth_bounds n).2.1
    (fun t ht => by
      have hh := ht.2.1.1.2
      have hk : (0 : ℝ) < length n := by exact_mod_cast (Nat.zero_lt_one.trans_le (le_max_left 1 _))
      have h := (lt_div_iff₀ hk).mp hh
      linarith only [h])

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.shallowPacketDepth_bounds
#print axioms Goldbach.PrivateResearch.eventually_frozenMask_dyadic_orbit_split
