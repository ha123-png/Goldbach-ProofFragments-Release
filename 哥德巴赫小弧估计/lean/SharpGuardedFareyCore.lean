import SharpPacketBoundaryEnergy
import UnconditionalFullPrefix

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open GoldbachBeaumontParameters
open UnconditionalSmallDenominatorTail
open ImprovedPacketTail (length packet)

def centerSharpGuard (n q a : ℕ) : Prop :=
  (length n:ℝ)/2 < packet (length n) ((a:ℝ)/q) ∧
  ∀ s b : ℕ, 1 ≤ s → s ≤ denominatorCutoff n → s ≤ n.sqrt → b ≤ s → b.Coprime s →
    exactDirichletRadius n.sqrt s/2 < |(a:ℝ)/q-(b:ℝ)/s|

noncomputable def sharpGuardedNumerators (n q : ℕ) : Finset ℕ := by
  classical
  exact (selectedNumerators n q).filter (centerSharpGuard n q)

noncomputable def sharpGuardedCenters (n : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact (selectedCenters n).filter (fun z => centerSharpGuard n z.1 z.2)

theorem mem_sharpGuardedCenters {n q a : ℕ} :
    (q,a) ∈ sharpGuardedCenters n ↔ q ∈ longDenominators n ∧ a ∈ sharpGuardedNumerators n q := by
  classical
  simp [sharpGuardedCenters,sharpGuardedNumerators,mem_selectedCenters,and_assoc]

noncomputable def sharpGuardedCore (n : ℕ) : Set ℝ :=
  (longCovered n \ dirichletPrefixSet n (denominatorCutoff n)) \
    boundaryNeighborhood (packetBoundary (length n)) ((n:ℝ)^(-(7/4):ℝ))

theorem measurable_sharpGuardedCore (n : ℕ) : MeasurableSet (sharpGuardedCore n) :=
  (((measurableSet_Ioc.inter (measurable_mask n)).inter (measurable_reducedRowCover ..)).diff
    (measurable_dirichletPrefixSet ..)).diff (measurable_boundaryNeighborhood ..)

private theorem half_prefix_radius {n q s : ℕ} (hn : 0 < n) (hq : 4 ≤ q)
    (hs : 1 ≤ s) (hsm : s ≤ n.sqrt) :
    1/(((n:ℝ)+1)*q) ≤ exactDirichletRadius n.sqrt s/2 := by
  have hsq : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hsq' : (n.sqrt:ℝ) ≤ n := Nat.cast_le.mpr (Nat.sqrt_le_self n)
  have hq' : (4:ℝ) ≤ q := Nat.cast_le.mpr hq
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold exactDirichletRadius
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hM := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsm : (s:ℝ) ≤ n.sqrt)
    (show 0 ≤ (n.sqrt:ℝ)+1 by positivity)
  have hN := mul_le_mul_of_nonneg_left hq' (show 0 ≤ (n:ℝ)+1 by positivity)
  nlinarith only [hM,hN,hsq,hsq',hx]

theorem eventually_sharpGuardedCore_cover :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ sharpGuardedCore n,
      ∃ z ∈ sharpGuardedCenters n, t ∈ dirichletCell n z := by
  classical
  have hQgrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (4:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_longCovered_has_selected_center,
    eventually_longCell_radius_le,eventually_longDenominators_ge_rpow,hQgrow] with n hn hCover hRad hQ hGrow
  intro t ht
  obtain ⟨⟨q,a⟩,hz,hcell⟩ := hCover t ht.1.1
  obtain ⟨hg,ha⟩ := mem_selectedCenters.mp hz
  have hq4 : 4 ≤ q := by exact_mod_cast hGrow.trans (hQ q hg)
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have haq : a < q := mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1
  have hx : (a:ℝ)/q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hqR).mpr (Nat.cast_le.mpr haq.le)⟩
  have htI : t ∈ Set.Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self ht.1.1.1.1
  have hm : 0 < length n := by unfold length; omega
  have hh := (lt_div_iff₀ (Nat.cast_pos.mpr hm : 0 < (length n:ℝ))).mp ht.1.1.1.2.1.1.2
  have htHalf : (length n:ℝ)/2 < packet (length n) t := by linarith only [hh]
  refine ⟨(q,a),mem_filter.mpr ⟨hz,?_,?_⟩,hcell⟩
  · by_contra! h
    obtain ⟨b,hb,hd⟩ := crossing_mem_packetBoundary hm htI hx htHalf h (hcell.trans (hRad q hg))
    exact ht.2 (Set.mem_iUnion₂.mpr ⟨b,hb,hd⟩)
  · intro s b hs hsC hsM hb hcop
    by_contra! hd
    apply ht.1.2
    refine Set.mem_iUnion₂.mpr ⟨(s,b),GoldbachGRHArcs.mem_centers.mpr ⟨hs,hsC,hb,hcop⟩,?_⟩
    have hδ := hcell.trans (half_prefix_radius hn hq4 hs hsM)
    change |t-(b:ℝ)/s| ≤ exactDirichletRadius n.sqrt s
    have htri := abs_sub_le t ((a:ℝ)/q) ((b:ℝ)/s)
    linarith only [htri,hδ,hd]

theorem eventually_mask_energy_le_sharpGuardedCore {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        (∫ t in sharpGuardedCore n, ‖frozenCubePrimeLogSeries n t‖^2) + ε*n := by
  let e := ε/3
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventually_long_uncovered_energy_le he,
    eventually_frozen_energy_le_fullPrefix_remainder he,
    eventually_frozen_packet_boundary_energy_le he] with n hSmall hPrefix hBoundary
  let D := Set.Ioc (0:ℝ) 1 ∩ mask n
  let W := longCovered n
  let T := W \ dirichletPrefixSet n (denominatorCutoff n)
  let B := boundaryNeighborhood (packetBoundary (length n)) ((n:ℝ)^(-(7/4):ℝ))
  let V := fun t => ‖frozenCubePrimeLogSeries n t‖^2
  have hDI : D ⊆ Set.Icc 0 1 := Set.inter_subset_left.trans Set.Ioc_subset_Icc_self
  have hWD : W ⊆ D := Set.inter_subset_left
  have hWI := hWD.trans hDI
  have hD : MeasurableSet D := measurableSet_Ioc.inter (measurable_mask n)
  have hW : MeasurableSet W := hD.inter (measurable_reducedRowCover ..)
  have hT : MeasurableSet T := hW.diff (measurable_dirichletPrefixSet ..)
  have hB : MeasurableSet B := measurable_boundaryNeighborhood .. 
  have hc : Continuous V := by
    dsimp only [V]
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hInt : IntegrableOn V (Set.Icc (0:ℝ) 1) volume := hc.integrableOn_Icc
  have hSplit := setIntegral_sdiff hW (hInt.mono_set hDI) hWD
  have hCap : ∀ t ∈ W, t ∉ GoldbachGRHArcs.cap n (frozenQ n ^ 2) (frozenQ n ^ 2) := by
    intro t ht
    simpa only [GoldbachGRHArcs.cap, GoldbachFourthGeometry.wide, exclusion, frozenQ,
      cutoff, Nat.cast_pow] using ht.1.2.1.2
  have hHalf : ∀ t ∈ W, (length n:ℝ)/2 < packet (length n) t := by
    intro t ht
    have hm : 0 < (length n:ℝ) := Nat.cast_pos.mpr (by unfold length; omega)
    have hh := (lt_div_iff₀ hm).mp ht.1.2.1.1.2
    linarith only [hh]
  have HP := hPrefix W hW hWI hCap hHalf
  have TI : T ⊆ Set.Icc 0 1 := Set.sdiff_subset.trans hWI
  have HB := hBoundary (T ∩ B) (hT.inter hB) (Set.inter_subset_left.trans TI) Set.inter_subset_right
  have hSplitT := setIntegral_sdiff (hT.inter hB) (hInt.mono_set TI)
    (show T ∩ B ⊆ T from Set.inter_subset_left)
  have hEq : T \ (T ∩ B) = sharpGuardedCore n := by
    change T \ (T ∩ B) = T \ B
    ext x
    simp only [Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  rw [hEq] at hSplitT
  have hL : 1 ≤ (1+Real.log (n:ℝ))^2 := by nlinarith [Real.log_natCast_nonneg n,sq_nonneg (Real.log (n:ℝ))]
  have hErr := div_le_self (mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n)) hL
  change (∫ t in D \ W,V t) ≤ e*n/(1+Real.log n)^2 at hSmall
  change (∫ t in W,V t) ≤ e*n+∫ t in T,V t at HP
  change (∫ t in T ∩ B,V t) ≤ e*n/(1+Real.log n)^2 at HB
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator (measurable_mask n)]
  change (∫ t in D,V t) ≤ (∫ t in sharpGuardedCore n,V t)+ε*n
  have hEN : 3*(e*(n:ℝ)) = ε*n := by dsimp only [e]; ring
  linarith only [hSmall,hSplit,HP,HB,hSplitT,hErr,hEN]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_sharpGuardedCore_cover
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_sharpGuardedCore
