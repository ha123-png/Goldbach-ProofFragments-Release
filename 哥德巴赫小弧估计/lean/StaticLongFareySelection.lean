import LongDenominatorFareyReduction
import PacketCellScale
import LongDenominatorStaticDensity

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

/-- A fixed rational center test involving only its location, the dyadic packet,
and the frozen arc parameters. There is no prime spectrum in this predicate. -/
def centerTest (n q a : ℕ) : Prop :=
  (length n:ℝ)/2-1 < packet (length n) ((a:ℝ)/q) ∧
    (a:ℝ)/q ∉ exclusion n (enlargedCutoff n) ((enlargedCutoff n:ℝ)/2)

noncomputable def selectedNumerators (n q : ℕ) : Finset ℕ := by
  classical
  exact (reducedNumerators q).filter (centerTest n q)

noncomputable def selectedCenters (n : ℕ) : Finset (ℕ×ℕ) :=
  (longDenominators n).biUnion fun q => (selectedNumerators n q).image (Prod.mk q)

theorem mem_selectedCenters {n q a : ℕ} :
    (q,a) ∈ selectedCenters n ↔ q ∈ longDenominators n ∧ a ∈ selectedNumerators n q := by
  simp [selectedCenters]

theorem selectedCenters_sum (n : ℕ) (F : ℕ×ℕ → ℝ) :
    (∑ z ∈ selectedCenters n, F z) = ∑ q ∈ longDenominators n, ∑ a ∈ selectedNumerators n q, F (q,a) := by
  unfold selectedCenters
  rw [sum_biUnion (fun q _ r _ hqr => by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨a,_,hqa⟩ := mem_image.mp hz
    obtain ⟨b,_,hrb⟩ := mem_image.mp hz'
    exact hqr (congrArg Prod.fst (hqa.trans hrb.symm)))]
  apply sum_congr rfl
  intro q _
  exact sum_image (fun a _ b _ h => congrArg Prod.snd h)

theorem eventually_selectedNumerators_density :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ longDenominators n,
      ((selectedNumerators n q).card:ℝ)/q.totient ≤ (n:ℝ)^(-(7/100):ℝ) := by
  classical
  filter_upwards [eventually_long_denominator_static_primitive_density_le] with n h
  intro q hq
  have hP : 0 < enlargedCutoff n := by
    have hk : 1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by simp)
    exact pow_pos hk _
  have hqmul := (Nat.div_lt_iff_lt_mul hP).mp (mem_Ioc.mp hq).1
  apply h q (by simpa only [←pow_mul,enlargedCutoff] using hqmul) (mem_Ioc.mp hq).2 (selectedNumerators n q)
  · exact (filter_subset ..).trans (filter_subset ..)
  · intro a ha
    exact (mem_filter.mp ha).2.1

private theorem excluded_center_forces_excluded_point {n q a : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    {t : ℝ} (ht : t ∈ dirichletCell n (q,a))
    (hc : (a:ℝ)/q ∈ exclusion n (enlargedCutoff n) ((enlargedCutoff n:ℝ)/2)) :
    t ∈ exclusion n ((cutoff n)^2) ((cutoff n:ℝ)^2) := by
  obtain ⟨s,b,hs,hsp,hb,hcop,hclose⟩ := hc
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq2 : (2:ℝ) ≤ q := Nat.cast_le.mpr hq
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hP : enlargedCutoff n = (cutoff n)^2 := by simp only [enlargedCutoff,cutoff,←pow_mul]
  have hWidth : 1/(((n:ℝ)+1)*q) ≤ 1/(2*n) := one_div_le_one_div_of_le (by positivity)
    (by nlinarith only [hq2, mul_le_mul_of_nonneg_left hq2 hx.le])
  have hFrac : 1/(2*(n:ℝ)) ≤ ((enlargedCutoff n:ℝ)/2)/((s:ℝ)*n) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos hs0 hx)).mpr
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsp : (s:ℝ) ≤ enlargedCutoff n) hx.le
    nlinarith only [hh]
  refine ⟨s,b,hs,hP ▸ hsp,hb,hcop,?_⟩
  have hd : |t-(a:ℝ)/q| ≤ ((enlargedCutoff n:ℝ)/2)/((s:ℝ)*n) := ht.trans (hWidth.trans hFrac)
  calc
    _ ≤ |t-(a:ℝ)/q|+|(a:ℝ)/q-(b:ℝ)/s| := abs_sub_le .. 
    _ ≤ ((enlargedCutoff n:ℝ)/2)/((s:ℝ)*n)+((enlargedCutoff n:ℝ)/2)/((s:ℝ)*n) := add_le_add hd hclose
    _ = _ := by rw [hP]; push_cast; ring

/-- Every covered point of the literal frozen mask has a center satisfying
the fixed test. Only the height gate at the point is relaxed in this upper bound. -/
theorem eventually_longCovered_has_selected_center :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ longCovered n, ∃ z ∈ selectedCenters n, t ∈ dirichletCell n z := by
  classical
  filter_upwards [eventually_long_denominators_large,eventually_packet_cell_oscillation_le_one,
    eventually_ge_atTop (1:ℕ)] with n hG hOsc hn
  intro t ht
  obtain ⟨⟨q,a⟩,hz⟩ := Set.mem_iUnion.mp ht.2
  obtain ⟨hz,hcell⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hq,har,hcop⟩ := mem_completeReducedRows.mp hz
  have hg := (hG q hq).1
  have hnR : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hCut : ⌊(n:ℝ)^(21/40:ℝ)⌋₊ < n+1 := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    calc _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
         _ = _ := Real.rpow_one _
  have hW : |t-(a:ℝ)/q| ≤ 1/((n+1:ℕ):ℝ) := by
    push_cast
    apply hcell.trans (one_div_le_one_div_of_le (by positivity) _)
    exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (by omega))
  have hLip := (le_abs_self _).trans (hOsc (n+1) hCut t ((a:ℝ)/q) hW)
  have hlen : 0 < (length n:ℝ) := by exact_mod_cast (show 0<length n by unfold length; omega)
  have hh := (lt_div_iff₀ hlen).mp ht.1.2.1.1.2
  refine ⟨(q,a),mem_selectedCenters.mpr ⟨hq,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr har,hcop⟩,?_,?_⟩⟩,hcell⟩
  · linarith only [hLip,hh]
  · exact fun hc => ht.1.2.1.2 (excluded_center_forces_excluded_point hn hg hcell hc)

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_selectedNumerators_density
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_longCovered_has_selected_center
