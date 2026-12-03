import OddPrimeEvenCriterion
import OddPrimeSparseShiftBudget

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

noncomputable def weightedOddPrimeError (n M Q : ℕ) (J : Finset ℕ) (h : ℤ) : ℂ :=
  intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h *
    ((oddPrimeLogShift n h:ℂ)-((n:ℂ)-(↑|h|:ℂ))*smallDenominatorMangoldtCorrelation Q h)

theorem oddPrimeFejerEvenError_eq (n M Q : ℕ) (J : Finset ℕ) :
    oddPrimeFejerEvenError n M Q J =
      (∑ h ∈ (evenFejerShifts M).erase 0, weightedOddPrimeError n M Q J h).re := by
  unfold oddPrimeFejerEvenError weightedOddPrimeError weightedSmallCenterModel
  apply congrArg Complex.re
  apply sum_congr rfl
  intro h _
  ring

theorem eventually_oddPrime_even_error_remove_sparse {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : ℕ) (J : Finset ℕ), Q ≤ n →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      ∀ S ⊆ (evenFejerShifts (packetFejerMesh n)).erase 0,
        (S.card:ℝ) ≤ 3*(n:ℝ)^(11/100:ℝ) →
        oddPrimeFejerEvenError n (packetFejerMesh n) Q J ≤ ε*n/(1+Real.log n)^2 +
          (∑ h ∈ ((evenFejerShifts (packetFejerMesh n)).erase 0) \ S,
            weightedOddPrimeError n (packetFejerMesh n) Q J h).re := by
  filter_upwards [eventually_oddPrime_fejer_sparse_shift_error_le hε,
    eventually_packetFejer_bandwidth_le_rpow, eventually_ge_atTop (1:ℕ)] with n hSparse hB hn
  intro Q J hQ hMean S hS hCard
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hSize : 64*((packetFejerMesh n:ℤ)-1) ≤ (n:ℤ) := by
    have hx : (n:ℝ)^(13/25:ℝ) ≤ (n:ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (13/25:ℝ)≤1))
    exact_mod_cast hB.trans hx
  let w := shiftedFejerPowerSum (packetFejerMesh n) J 64
  let E := weightedOddPrimeError n (packetFejerMesh n) Q J
  let T := (evenFejerShifts (packetFejerMesh n)).erase 0
  have hSum := hSparse w Q S (fun t => (fejer_weight_between_zero_and_grid (packetFejerMesh_pos n) J t).1)
      hMean hQ hCard (fun h hh => (abs_le.mpr (mem_Icc.mp (mem_filter.mp (mem_erase.mp (hS hh)).2).1)).trans hSize)
  have hRe : (∑ h ∈ S, E h).re ≤ ε*n/(1+Real.log n)^2 :=
    (Complex.re_le_norm _).trans ((norm_sum_le S E).trans hSum)
  rw [oddPrimeFejerEvenError_eq]
  change (∑ h ∈ T, E h).re ≤ _ + (∑ h ∈ T \ S, E h).re
  rw [← sum_sdiff hS,Complex.add_re,add_comm]
  exact add_le_add hRe le_rfl

/-- The actual even-prime error can omit all the shifts in the central
interval |h|≤⌊n^.11⌋ at the same asymptotic cost. -/
theorem eventually_oddPrime_even_error_remove_short {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : ℕ) (J : Finset ℕ), Q ≤ n →
      (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      oddPrimeFejerEvenError n (packetFejerMesh n) Q J ≤ ε*n/(1+Real.log n)^2 +
        (∑ h ∈ ((evenFejerShifts (packetFejerMesh n)).erase 0).filter
          (fun h : ℤ => (n:ℝ)^(11/100:ℝ) < (|h|:ℝ)),
          weightedOddPrimeError n (packetFejerMesh n) Q J h).re := by
  filter_upwards [eventually_oddPrime_even_error_remove_sparse hε,eventually_ge_atTop (1:ℕ)]
    with n hE hn Q J hQ hMean
  let X := (n:ℝ)^(11/100:ℝ)
  let T := (evenFejerShifts (packetFejerMesh n)).erase 0
  let K : ℤ := ⌊X⌋
  let S := T.filter (fun h : ℤ => |h| ≤ K)
  have hX : 1 ≤ X := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hK : 0 ≤ K := Int.floor_nonneg.mpr (zero_le_one.trans hX)
  have hCard : (S.card:ℝ) ≤ 3*X := by
    have hSub : S ⊆ Icc (-K) K := fun h hh => mem_Icc.mpr (abs_le.mp (mem_filter.mp hh).2)
    have hi := card_le_card hSub
    rw [Int.card_Icc] at hi
    have hI : (S.card:ℤ) ≤ 2*K+1 := by omega
    have hR : (S.card:ℝ) ≤ 2*(K:ℝ)+1 := by exact_mod_cast hI
    linarith only [hR,Int.floor_le X,hX]
  have hCut : T \ S = T.filter (fun h : ℤ => X < (|h|:ℝ)) := by
    apply Finset.ext
    intro h
    rw [Finset.mem_sdiff,Finset.mem_filter]
    have hEquiv : |h| ≤ K ↔ (|h|:ℝ) ≤ X := by
      rw [← Int.cast_abs]
      exact Int.le_floor
    simp only [Finset.mem_filter,hEquiv,lt_iff_not_ge]
    tauto
  have h := hE Q J hQ hMean S (filter_subset _ _) hCard
  rwa [hCut] at h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_oddPrime_even_error_remove_sparse
#print axioms Goldbach.PrivateResearch.eventually_oddPrime_even_error_remove_short
