import FrozenOrbitArcBudget
import FrozenNullCenterEnergy
import DeepOrbitScale
import DyadicNestedGuardCenters
import DyadicNestedGuardDenominatorMass

open Filter Finset MeasureTheory
namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length)

private theorem mem_smallOrbitBase (n : ℕ) (u : ℝ) :
    u ∈ smallOrbitBase n ↔ ∃ q a : ℕ, 0 < q ∧ q ≤ frozenOrbitHeight n / 2 ∧
      a ≤ q ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ (frozenOrbitHeight n:ℝ)/n := by
  simp only [smallOrbitBase, Set.mem_iUnion, exists_prop, orbitArc, Set.mem_Icc,
    Finset.mem_Icc, mem_filter, mem_range]
  constructor
  · rintro ⟨q,⟨hq,hqW⟩,a,⟨haq,ha⟩,hl,hr⟩
    exact ⟨q,a,hq,hqW,by omega,ha,abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩⟩
  · rintro ⟨q,a,hq,hqW,haq,ha,hd⟩
    obtain ⟨hl,hr⟩ := abs_le.mp hd
    exact ⟨q,⟨hq,hqW⟩,a,⟨by omega,ha⟩,by linarith only [hl],by linarith only [hr]⟩

/-- The extra arcs swept when moving to the full packet depth have negligible
true energy even outside the frozen mask. At the charged centers the rational
model vanishes and the denominator cost is sparse in the full-depth modulus. -/
theorem eventually_full_depth_guard_difference (hGRH : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      let B := smallOrbitBase n
      let G := dyadicOrbitAvoid j B
      let H := dyadicOrbitAvoid (length n) B
      (∫ t in Set.Ioc (0:ℝ) 1 ∩ (G \ H), ‖frozenPrimeSpectrum n t‖^2) ≤ ε*n := by
  obtain ⟨C,hC,he⟩ := allRadius_prime_residue_energy hGRH
  have h4 : 0 < ε/4 := by positivity
  filter_upwards [eventually_full_orbit_sparse_scale hC.le h4,
    eventually_frozenCubePrefixSpectrum_energy_le_on h4] with n hScale hPrefix
  intro j
  let W := frozenOrbitHeight n
  let k := length n
  let M := 2^(k+1)
  let r := (W:ℝ)/n
  let Q := nestedGuardDenominators k W
  let B := smallOrbitBase n
  let G := dyadicOrbitAvoid j B
  let H := dyadicOrbitAvoid k B
  let D := Set.Ioc (0:ℝ) 1 ∩ (G \ H)
  let budget := 2*C*r*(n:ℝ)*(1+Real.log n)^4
  obtain ⟨hn,hPn,hr48,hGap,hCost⟩ := hScale
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hMeas : MeasurableSet D := measurableSet_Ioc.inter
    ((dyadicOrbitAvoid_measurable j (smallOrbitBase_measurable n)).diff
      (dyadicOrbitAvoid_measurable k (smallOrbitBase_measurable n)))
  have hI : D ⊆ Set.Icc 0 1 := fun _ ht => Set.Ioc_subset_Icc_self ht.1
  have hCover : ∀ t ∈ D, ∃ q a : ℕ, q ∈ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ r ∧ ArithmeticFunction.moebius q = 0 := by
    intro t ht
    obtain ⟨q,a,_,_,haq,ha,hd,hzero,q₀,hq₀,hw,hm⟩ :=
      dyadicNestedGuard_zero_model_divisor_center (j := j) (d := k) (mem_smallOrbitBase n)
        (hI ht) hGap ht.2.1 ht.2.2
    exact ⟨q,a,mem_nestedGuardDenominators_of_dvd hq₀ hw hm,haq,ha,hd,hzero⟩
  have hBound := frozen_null_centers_energy (n := n) hMeas hI hCover
  let row (q : ℕ) := ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    ∫ t in Set.Icc ((a:ℝ)/q-r) ((a:ℝ)/q+r),
      ‖fullPrimeLogSeries n t - nearRootRationalModel n q (t-(a:ℝ)/q)‖^2
  have hEach (q : ℕ) (hq : q ∈ Q) : row q ≤ budget*(q:ℝ) := by
    obtain ⟨hpos,hle⟩ := nestedGuardDenominators_bounds hq
    let _ : NeZero q := ⟨hpos.ne'⟩
    exact frozenOrbitResidueError_per_denominator he n q hn (hle.trans hPn) r hr0 hr48
  have hsum : (∑ q ∈ Q, (q:ℝ)) ≤ 2*(M:ℝ)*(W:ℝ)^2 := by
    have h : ((∑ q ∈ Q, q : ℕ) : ℝ) ≤ ((2*M*W^2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_nestedGuardDenominators_le k W)
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using h
  have hb0 : 0 ≤ budget := by dsimp [budget]; positivity
  have hRows : 2*(∑ q ∈ Q, row q) ≤ (ε/4)*(n:ℝ) := calc
    _ ≤ 2*(∑ q ∈ Q, budget*(q:ℝ)) := mul_le_mul_of_nonneg_left (sum_le_sum hEach) (by norm_num)
    _ = 2*(budget*(∑ q ∈ Q, (q:ℝ))) := by rw [← mul_sum]
    _ ≤ 2*(budget*(2*(M:ℝ)*(W:ℝ)^2)) := by gcongr
    _ = 8*C*(W:ℝ)*(1+Real.log n)^4*(M:ℝ)*(W:ℝ)^2 := by
      dsimp [budget,r]
      field_simp
      ring
    _ ≤ _ := hCost
  have hU := hPrefix (Set.Icc (0:ℝ) 1) (Set.Subset.refl _)
  change (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ ε*n
  change (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ 2*(∑ q ∈ Q, row q) +
    2*(∫ t in Set.Icc (0:ℝ) 1, ‖frozenCubePrefixSpectrum n t‖^2) at hBound
  linarith only [hBound,hRows,hU,mul_pos hε hn0]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_full_depth_guard_difference
