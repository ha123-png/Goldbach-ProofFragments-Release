import FrozenOrbitResidueError
import FrozenCubePrefixBudget
import OrbitRationalModelEnvelope

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- A cover on which the rational model vanishes can be charged entirely to
the arc-integrated approximation error and the discarded cube-root prefix. -/
theorem frozen_null_centers_energy {n : ℕ} {qs : Finset ℕ} {r : ℝ} {D : Set ℝ}
    (hD : MeasurableSet D) (hI : D ⊆ Set.Icc (0 : ℝ) 1)
    (hCover : ∀ t ∈ D, ∃ q a : ℕ, q ∈ qs ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ r ∧ ArithmeticFunction.moebius q = 0) :
    (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤
      2 * (∑ q ∈ qs, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        ∫ t in Set.Icc ((a:ℝ)/q-r) ((a:ℝ)/q+r),
          ‖fullPrimeLogSeries n t-nearRootRationalModel n q (t-(a:ℝ)/q)‖^2) +
      2 * (∫ t in Set.Icc (0:ℝ) 1, ‖frozenCubePrefixSpectrum n t‖^2) := by
  let nums (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)
  let A := qs.sigma nums
  let arc (i : (q : ℕ) × ℕ) := Set.Icc ((i.2:ℝ)/i.1-r) ((i.2:ℝ)/i.1+r)
  let F := fullPrimeLogSeries n
  let U := frozenCubePrefixSpectrum n
  let R (i : (q : ℕ) × ℕ) (t : ℝ) := ‖F t-nearRootRationalModel n i.1 (t-(i.2:ℝ)/i.1)‖^2
  let V (i : (q : ℕ) × ℕ) := (arc i).indicator (R i)
  have hcF : Continuous F := by unfold F fullPrimeLogSeries primeSeriesPhase; fun_prop
  have hcU : Continuous U := frozenCubePrefixSpectrum_continuous n
  have hcR (i) : Continuous (R i) := by
    unfold R F fullPrimeLogSeries nearRootRationalModel sharpUnitExpSum primeSeriesPhase
    fun_prop
  have hv (i t) : 0 ≤ V i t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hvInt (i) : IntegrableOn (V i) D :=
    ((hcR i).continuousOn.integrableOn_Icc.mono_set hI).indicator measurableSet_Icc
  have hSum (t : ℝ) (ht : t ∈ D) : ‖F t‖^2 ≤ ∑ i ∈ A, V i t := by
    obtain ⟨q,a,hq,haq,ha,hd,hzero⟩ := hCover t ht
    let i : (q : ℕ) × ℕ := ⟨q,a⟩
    have hi : i ∈ A := mem_sigma.mpr ⟨hq,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le haq),ha⟩⟩
    have htArc : t ∈ arc i := by
      obtain ⟨hl,hr⟩ := abs_le.mp hd
      exact ⟨by dsimp [arc,i]; linarith only [hl], by dsimp [arc,i]; linarith only [hr]⟩
    have h := single_le_sum (f := fun i => V i t) (fun i _ => hv i t) hi
    simpa only [V, Set.indicator_of_mem htArc, R, i,
      nearRootRationalModel_eq_zero_of_moebius_eq_zero n (t-(a:ℝ)/q) hzero, sub_zero] using h
  have hFint : IntegrableOn (fun t => ‖F t‖^2) D := (hcF.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hI
  have hFle := setIntegral_mono_on hFint
    (integrable_finsetSum A (fun i _ => hvInt i)) hD hSum
  have hRows (i) : (∫ t in D, V i t) ≤ ∫ t in arc i, R i t := by
    change (∫ t in D, (arc i).indicator (R i) t) ≤ _
    rw [setIntegral_indicator (show MeasurableSet (arc i) from measurableSet_Icc)]
    exact setIntegral_mono_set (hcR i).continuousOn.integrableOn_Icc
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ ht => ht.2)
  rw [integral_finsetSum A (fun i _ => hvInt i)] at hFle
  have hPaid := hFle.trans (sum_le_sum (fun i _ => hRows i))
  simp only [A,sum_sigma] at hPaid
  have hUint : IntegrableOn (fun t => ‖U t‖^2) (Set.Icc (0:ℝ) 1) :=
    (hcU.norm.pow 2).continuousOn.integrableOn_Icc
  have hUle := setIntegral_mono_set hUint (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ ht => hI ht)
  have hCutInt : IntegrableOn (fun t => ‖F t - U t‖^2) D :=
    ((hcF.sub hcU).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hI
  have hCut := setIntegral_mono_on hCutInt
    ((hFint.const_mul 2).add
      ((hUint.mono_set hI).const_mul 2)) hD (fun t _ => by
        change ‖F t - U t‖^2 ≤ 2 * ‖F t‖^2 + 2 * ‖U t‖^2
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
          (by nlinarith only [sq_nonneg (‖F t‖-‖U t‖)]))
  change _ ≤ ∫ t in D, 2*‖F t‖^2 + 2*‖U t‖^2 at hCut
  rw [integral_add (hFint.const_mul 2)
    ((hUint.mono_set hI).const_mul 2), integral_const_mul, integral_const_mul] at hCut
  simp_rw [frozenPrimeSpectrum_eq_full_sub_cubePrefix]
  exact hCut.trans (add_le_add (mul_le_mul_of_nonneg_left hPaid (by norm_num))
    (mul_le_mul_of_nonneg_left hUle (by norm_num)))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozen_null_centers_energy
