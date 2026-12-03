import TightGuardedDifferences

open Finset

namespace Goldbach.PrivateResearch.FrozenFarey

/-- Finite averaging after zero-extending the data on the integer lag axis. -/
noncomputable def zeroExtendedLagAverage {ι : Type*} (S : Finset ℤ) (V : Finset ι)
    (offset : ι → ℤ) (weight : ι → ℝ) (E : ℤ → ℝ) (h : ℤ) : ℝ :=
  ∑ v ∈ V, weight v * (if h-offset v ∈ S then E (h-offset v) else 0)

/-- Exact adjunction on the full output support, including the endpoint spill. -/
theorem sum_zeroExtendedLagAverage_mul_eq {ι : Type*} (S O : Finset ℤ) (V : Finset ι)
    (offset : ι → ℤ) (weight : ι → ℝ) (E K : ℤ → ℝ)
    (hOS : ∀ h ∈ S, ∀ v ∈ V, h+offset v ∈ O) :
    (∑ u ∈ O, zeroExtendedLagAverage S V offset weight E u * K u) =
      ∑ h ∈ S, E h * ∑ v ∈ V, weight v*K (h+offset v) := by
  classical
  unfold zeroExtendedLagAverage
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm, sum_comm (s := S)]
  apply sum_congr rfl
  intro v hv
  let δ := offset v
  change (∑ u ∈ O, weight v*(if u-δ ∈ S then E (u-δ) else 0)*K u) =
    ∑ h ∈ S, E h*(weight v*K (h+δ))
  simp only [mul_ite,ite_mul,mul_zero,zero_mul]
  rw [← sum_filter]
  apply sum_nbij' (fun u : ℤ => u-δ) (fun h : ℤ => h+δ)
  · exact fun u hu => (mem_filter.mp hu).2
  · intro h hh
    exact mem_filter.mpr ⟨hOS h hh v hv,by simpa only [add_sub_cancel_right] using hh⟩
  · intro u _
    exact sub_add_cancel _ _
  · intro h _
    exact add_sub_cancel_right _ _
  · intro u _
    rw [sub_add_cancel]
    ring

/-- The projected Fourier coefficient vanishes according to the output lag.
The translated samples require no gcd hypothesis. -/
theorem tightDifferenceRow_residual_eq_gcd_filter {n q : ℕ}
    (A : Finset ℕ) (hA : A ⊆ reducedNumerators q) (O : Finset ℤ) (Z : ℤ → ℝ) :
    (∑ u ∈ O, Z u * tightDifferenceRow n q A u) =
      ∑ u ∈ O.filter (fun u => q.gcd u.natAbs < (conductorLogScale n)^136),
        Z u * tightDifferenceRow n q A u := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  split_ifs with h
  · rfl
  · rw [tightDifferenceRow_eq_zero_of_gcd_ge hA (Nat.le_of_not_gt h),mul_zero]

/-- The original sum splits into an output residual and the translated-kernel
cost. The finite support and the overlap at zero are explicit inputs. -/
theorem tightDifferenceKernel_local_average_identity {ι : Type*}
    (n : ℕ) (A : ℕ → Finset ℕ) (S O : Finset ℤ) (V : Finset ι)
    (offset : ι → ℤ) (weight : ι → ℝ) (E : ℤ → ℝ)
    (hSO : S ⊆ O) (hOS : ∀ h ∈ S, ∀ v ∈ V, h+offset v ∈ O) :
    (∑ h ∈ S, E h * tightDifferenceKernel n A h) =
      (∑ u ∈ O, ((if u ∈ S then E u else 0)-zeroExtendedLagAverage S V offset weight E u)*
        tightDifferenceKernel n A u) +
      ∑ h ∈ S, E h*∑ v ∈ V, weight v*tightDifferenceKernel n A (h+offset v) := by
  classical
  rw [← sum_zeroExtendedLagAverage_mul_eq S O V offset weight E _ hOS]
  simp_rw [sub_mul]
  rw [sum_sub_distrib,sub_add_cancel]
  simp only [ite_mul,zero_mul,← sum_filter]
  have hf : O.filter (fun u => u ∈ S) = S := by
    ext u
    simp only [mem_filter]
    exact ⟨And.right,fun hu => ⟨hSO hu,hu⟩⟩
  rw [hf]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.sum_zeroExtendedLagAverage_mul_eq
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightDifferenceRow_residual_eq_gcd_filter
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightDifferenceKernel_local_average_identity
