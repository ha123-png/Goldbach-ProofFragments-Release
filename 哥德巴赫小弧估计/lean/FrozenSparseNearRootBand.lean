import FrozenSparseRationalArcs
import SparseNearRootGridCount
import SparseNearRootVaughanTransport
import DyadicPrefixTailSplit

open Filter Finset MeasureTheory
namespace Goldbach.PrivateResearch
open ImprovedPacketTail (length packet)

/-- A polynomially sparse family of near-square-root denominators contributes
arbitrarily little true frozen energy on either half-high packet. The selected
points may depend on the prime spectrum as well as on the arc centers. -/
theorem eventually_weighted_near_root_true_energy (hVaughan : SparseNearRootMangoldtVaughanInput)
    {ε Csize : ℝ} (hε : 0 < ε) (hSize : 0 ≤ Csize) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ) (Q : Finset ℕ) (D : Set ℝ) (w : ℕ → ℝ),
      j ≤ length n → (j:ℝ) ≤ 56*Real.log (1+Real.log n)+2 →
      (∀ q ∈ Q, 0 ≤ w q ∧ w q ≤ 1) →
      (∑ q ∈ Q, w q) ≤ Csize*(n:ℝ)^(1/50:ℝ)*(1+Real.log n)^d →
      (∀ q ∈ Q, (n:ℝ)^(49/100:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ Real.sqrt n) →
      MeasurableSet D → D ⊆ Set.Icc 0 1 → D ⊆ latePacketSet (length n) j →
      (∀ t ∈ D, ∃ q ∈ Q, ∃ a : ℕ, a < q ∧ a.Coprime q ∧
        |t-(a:ℝ)/q| ≤ w q/((q:ℝ)*Real.sqrt n)) →
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ ε*n := by
  let C := sparseNearRootGridConstant
  have hC : 0 ≤ C := sparseNearRootGridConstant_nonneg
  have hRows : 0 ≤ 2*C*(48603:ℝ)^2 := by positivity
  filter_upwards [eventually_sparseNearRoot_shifted_grid_count,
    eventually_sparseNearRoot_frozen_pointwise hVaughan, eventually_ge_atTop (2:ℕ),
    eventually_weightedNearRoot_sum_le hRows hSize hε d] with n hGrid hPoint hn hSum
  intro j Q D w hj hlog hw hMass hQ hD hI hDH hCover
  let H := latePacketSet (length n) j
  let A (q : ℕ) := (range q).filter (fun a => a.Coprime q)
  let r (q : ℕ) := w q/((q:ℝ)*Real.sqrt n)
  let L := 1+Real.log (n:ℝ)
  let K (q : ℕ) := C*(q:ℝ)*(n:ℝ)^(-(61/500):ℝ)*L^12
  let B := 48603*(n:ℝ)^(4/5:ℝ)*L^4
  let F (t : ℝ) := ‖frozenPrimeSpectrum n t‖^2
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hqpos (q : ℕ) (hq : q ∈ Q) : 0 < (q:ℝ) := (Real.rpow_pos_of_pos hp _).trans_le (hQ q hq).1
  have hF : Continuous F := by dsimp only [F]; simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]; fun_prop
  have hCover' (t : ℝ) (ht : t ∈ D) : ∃ q ∈ Q, ∃ a ∈ A q, t ∈ orbitArc q a (r q) := by
    obtain ⟨q,hq,a,ha,hcop,hbound⟩ := hCover t ht
    obtain ⟨hl,hr⟩ := abs_le.mp hbound
    refine ⟨q,hq,a,mem_filter.mpr ⟨mem_range.mpr ha,hcop⟩,?_⟩
    change (a:ℝ)/q-r q ≤ t ∧ t ≤ (a:ℝ)/q+r q
    dsimp [r]; exact ⟨by linarith only [hl],by linarith only [hr]⟩
  have hCount (q : ℕ) (hq : q ∈ Q) (β : ℝ) (_hb : β ∈ Set.Icc (-(r q)) (r q)) :
      (∑ a ∈ A q, H.indicator (fun _ => (1:ℝ)) ((a:ℝ)/q+β)) ≤ K q := by
    classical
    let S : Finset ℕ := (A q).filter (fun a : ℕ => (a:ℝ)/q+β ∈ H)
    have hs : S ⊆ range q := (filter_subset _ _).trans (filter_subset _ _)
    have hh := hGrid q j (hQ q hq).1 hj hlog β S hs (fun a ha => (mem_filter.mp ha).2)
    have hsEq : (∑ a ∈ A q, H.indicator (fun _ => (1:ℝ)) ((a:ℝ)/q+β)) = (S.card:ℝ) := by
      simp only [S, Set.indicator,Finset.sum_ite,Finset.sum_const_zero, Finset.sum_const,
        add_zero,nsmul_eq_mul,mul_one]
    exact hsEq.trans_le hh
  have hAmp (q : ℕ) (hq : q ∈ Q) (a : ℕ) (ha : a ∈ A q) (β : ℝ)
      (hb : β ∈ Set.Icc (-(r q)) (r q)) (_ : (a:ℝ)/q+β ∈ H) : F ((a:ℝ)/q+β) ≤ B^2 := by
    have hDist : |(a:ℝ)/q+β-(a:ℝ)/q| ≤ r q := by
      rw [add_sub_cancel_left]; exact abs_le.mpr hb
    exact pow_le_pow_left₀ (norm_nonneg _) (hPoint q a _ (hQ q hq).1 (hQ q hq).2
      (mem_filter.mp ha).2 (hDist.trans (div_le_div_of_nonneg_right (hw q hq).2 (by positivity)))) 2
  have h := integral_covered_rational_rows_le hD (latePacketSet_measurable (length n) j)
    hDH hI Q A r K (fun _ => B^2) F hF (fun _ => sq_nonneg _)
    (fun q hq => div_nonneg (hw q hq).1 (by positivity))
    (fun _ _ => sq_nonneg _) hCover' hCount hAmp
  apply h.trans (hSum Q w _ (fun q hq => (hw q hq).1) hMass ?_)
  intro q hq
  change 2*(w q/((q:ℝ)*Real.sqrt n))*(C*(q:ℝ)*(n:ℝ)^(-(61/500):ℝ)*L^12)*
    (48603*(n:ℝ)^(4/5:ℝ)*L^4)^2 ≤ _
  have hRow := sparseNearRoot_row_product hp (hqpos q hq) 48603 C L
  rw [← hRow]
  exact le_of_eq (by ring)

/-- Full standard half-width for any family satisfying the cardinality bound. -/
theorem eventually_sparse_near_root_true_energy (hVaughan : SparseNearRootMangoldtVaughanInput)
    {ε Csize : ℝ} (hε : 0 < ε) (hSize : 0 ≤ Csize) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ) (Q : Finset ℕ) (D : Set ℝ),
      j ≤ length n → (j:ℝ) ≤ 56*Real.log (1+Real.log n)+2 →
      (Q.card:ℝ) ≤ Csize*(n:ℝ)^(1/50:ℝ)*(1+Real.log n)^d →
      (∀ q ∈ Q, (n:ℝ)^(49/100:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ Real.sqrt n) →
      MeasurableSet D → D ⊆ Set.Icc 0 1 → D ⊆ latePacketSet (length n) j →
      (∀ t ∈ D, ∃ q ∈ Q, ∃ a : ℕ, a < q ∧ a.Coprime q ∧
        |t-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n)) →
      (∫ t in D, ‖frozenPrimeSpectrum n t‖^2) ≤ ε*n := by
  filter_upwards [eventually_weighted_near_root_true_energy hVaughan hε hSize d] with n h
  intro j Q D hj hJ hCard
  exact h j Q D (fun _ => 1) hj hJ (fun _ _ => ⟨zero_le_one,le_rfl⟩) (by simpa using hCard)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_sparse_near_root_true_energy
#print axioms Goldbach.PrivateResearch.eventually_weighted_near_root_true_energy
