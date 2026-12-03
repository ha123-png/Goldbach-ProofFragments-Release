import SieveBandIntersections
import ProductBlockCorrelationBudget
import ProductBandCorrelation
import SeparatedPrimeCorrelation

open MeasureTheory Filter Finset
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

noncomputable def distantPrimeBandCorrelation (n W : ℕ) (H : Set ℝ) : ℝ :=
  let R := packetBandRadius n
  let U := longBlockPrimes n ×ˢ range (n/R+1)
  let F (i : ℕ × ℕ) := jointBlock n W i.1 R i.2
  ∑ i ∈ U, ∑ j ∈ U.filter (fun j : ℕ × ℕ =>
    (sharpPrimeCorrelationRadius n : ℤ) < |(i.1 : ℤ) - (j.1 : ℤ)| ∧
      1 < |(i.2 : ℤ) - (j.2 : ℤ)|), realBlockGram (volume.restrict H) (F i) (F j)

/-- Both sorts of close pairs can be discarded simultaneously. The
remaining term is signed, and its indices are well separated in both the
prime divisor and the product-frequency band. -/
theorem eventually_energy_le_distantPrimeBandCorrelation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (H : Set ℝ), MeasurableSet H →
      H ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∫ t in H, ‖compositePrimeSpectrum n W t‖^2) ≤
        ε*n/(1+Real.log n)^2 + distantPrimeBandCorrelation n W H := by
  let η := ε/5
  have hη : 0 < η := by dsimp [η]; positivity
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<11/100)).comp hNat).eventually_ge_atTop 3
  filter_upwards [eventually_sparse_prime_correlations_le hη,
    eventually_adjacent_product_frequencyBand_correlation_le hη,
    eventually_jointBlock_packet_energy, eventually_asymmetricUnitLongPrime_diagonal_le
      (by norm_num : (0:ℝ)<1/100) hη, hGrow, eventually_ge_atTop (1:ℕ)] with
    n hRowBound hColBound hEnergy hMass hGrowN hn
  intro W H hHm hH
  let S := longBlockPrimes n
  let R := packetBandRadius n
  let T := range (n/R+1)
  let U := S ×ˢ T
  let F (i : ℕ × ℕ) := jointBlock n W i.1 R i.2
  let P (i j : ℕ) := |(i:ℤ)-(j:ℤ)| ≤ (sharpPrimeCorrelationRadius n : ℤ)
  let B (i j : ℕ) := |(i:ℤ)-(j:ℤ)| ≤ 1
  let d := 2*sharpPrimeCorrelationRadius n+1
  let M := ∑ k ∈ range (n+1), ‖(asymmetricUnitLongPrimeCoeff n W k : ℂ)‖^2
  let A := η*n/(1+Real.log n)^2
  let E := (n:ℝ)^(-(3/25):ℝ)*M
  have hPos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hSub : H ⊆ Set.Icc (0:ℝ) 1 := fun _ ht => Set.Ioc_subset_Icc_self (hH ht).1
  have hPeak := fun t (ht : t ∈ H) => (hH ht).2
  have hd : (d:ℝ) ≤ (n:ℝ)^(11/100:ℝ) := by
    have h := Nat.floor_le (show 0 ≤ (n:ℝ)^(11/100:ℝ)/3 by positivity)
    change (3:ℝ) ≤ (n:ℝ)^(11/100:ℝ) at hGrowN
    dsimp [d,sharpPrimeCorrelationRadius]
    push_cast
    linarith only [h,hGrowN]
  have hPO (p : ℕ) : (S.filter (P p)).card ≤ d := by
    let r := sharpPrimeCorrelationRadius n
    have hs : S.filter (P p) ⊆ Finset.Icc (p-r) (p+r) := by
      intro j hj
      obtain ⟨hl,hh⟩ := abs_le.mp (mem_filter.mp hj).2
      change -(r:ℤ) ≤ _ at hl
      change _ ≤ (r:ℤ) at hh
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    change _ ≤ 2*r+1
    omega
  have hPI (p : ℕ) : (S.filter (fun r => P r p)).card ≤ d := by
    simpa only [P, abs_sub_comm (p:ℤ)] using hPO p
  have hBO (b : ℕ) : (T.filter (B b)).card ≤ 3 := card_adjacent_frequency_bands_le_three T b
  have hBI (b : ℕ) : (T.filter (fun c => B c b)).card ≤ 3 := by
    simpa only [B, abs_sub_comm (b:ℤ)] using hBO b
  have hTotalE : (∑ i ∈ U, ∫ t in H, ‖F i t‖^2) ≤ E := by
    rw [show U = S ×ˢ T from rfl, Finset.sum_product]
    exact hEnergy W R H hSub hPeak
  have hRow := hRowBound W H P d hSub hPeak (fun p _ => hPO p) (fun p _ => hPI p) hd
  have hCol := hColBound W H hHm hH
  have hFc (i : ℕ × ℕ) : Continuous (F i) := continuous_jointBlock .. 
  have hBound := product_block_gram_le_of_near_budgets (volume.restrict H) S T P B d 3 F
    (fun p _ => hPO p) (fun p _ => hPI p) (fun b _ => hBO b) (fun b _ => hBI b)
    (fun i _ => ((hFc i).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hSub)
    (fun i _ j _ => ((hFc i).mul (Complex.continuous_conj.comp (hFc j))).continuousOn.integrableOn_Icc.mono_set hSub)
    (A := A) (D := A) (E := E)
    (by
      simp only [F,T,sum_jointBlock_over_bands]
      exact (sum_le_sum fun p _ => sum_le_sum fun r _ =>
        le_abs_self (primeBlockCorrelation n W H p r)).trans hRow)
    (by
      simp only [F,S,sum_jointBlock_over_primes]
      exact (sum_le_sum fun b _ => sum_le_sum fun c _ => le_abs_self _).trans hCol)
    hTotalE
  have hdE : (d:ℝ)*E ≤ A := by
    change (d:ℝ)*(_*M) ≤ _
    rw [← mul_assoc]
    apply hMass W _ (by positivity)
    calc
      _ ≤ (n:ℝ)^(11/100:ℝ)*(n:ℝ)^(-(3/25):ℝ) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by rw [← Real.rpow_add hPos]; norm_num
  have hBudget : A+A+(d:ℝ)*(3:ℝ)*E ≤ ε*n/(1+Real.log n)^2 := by
    have he : ε*n/(1+Real.log n)^2 = 5*A := by dsimp [A,η]; ring
    rw [he]
    linarith only [show (d:ℝ)*3*E = 3*((d:ℝ)*E) by ring, hdE]
  have hSum (t : ℝ) : (∑ i ∈ (S ×ˢ T), F i t) = compositePrimeSpectrum n W t := by
    rw [Finset.sum_product]
    simp only [F,T,sum_jointBlock_over_bands]
    exact (compositePrimeSpectrum_eq_sum_blocks n W t).symm
  simp_rw [hSum] at hBound
  apply hBound.trans
  apply add_le_add hBudget
  exact le_of_eq (by simp only [distantPrimeBandCorrelation, P, B, not_le]; rfl)

/-- Middle-height residual budget from the single remaining signed
correlation estimate on the selected mask. -/
theorem eventually_distantPrimeBandCorrelation_suffices :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (y : ℝ) (D H : Set ℝ),
      0 < W → (W : ℝ) ≤ (n:ℝ)^(1/1000 : ℝ) →
      (n:ℝ)^(1+2601/20000 : ℝ) ≤ y → MeasurableSet D → MeasurableSet H → D ⊆ H →
      H ⊆ halfPacketWindow (ImprovedPacketTail.length n) →
      (∀ t ∈ D, ∃ a q : ℕ, 0 < q ∧ Real.sqrt n/(1+Real.log n)^8 ≤ (q:ℝ) ∧
        (q:ℝ) ≤ Real.sqrt n ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n) ∧
        y/64 < ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
          nearRootRationalModel n q (t-(a:ℝ)/q)‖^2) →
      distantPrimeBandCorrelation n W H ≤ (n:ℝ)/(6553600000*(1+Real.log n)^2) →
      y*volume.real D ≤ (n:ℝ)/(6400000*(1+Real.log n)^2) := by
  filter_upwards [eventually_composite_offDiagonal_suffices,
    eventually_energy_le_distantPrimeBandCorrelation (by norm_num : (0:ℝ)<1/6553600000)] with n hOld hNew
  intro W y D H hW hWn hy hD hH hDH hWin hCover hFar
  have hSub : H ⊆ Set.Icc (0:ℝ) 1 := fun _ ht => Set.Ioc_subset_Icc_self (hWin ht).1
  apply hOld W y D H hW hWn hy hD hH hDH hSub (fun _ ht => (hWin ht).2) hCover
  calc
    _ ≤ _ := coeff_offDiagonal_le_energy n W H hSub
    _ ≤ _ := hNew W H hH hWin
    _ ≤ _ := add_le_add le_rfl hFar
    _ = _ := by simp only [div_mul_eq_div_div]; ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_energy_le_distantPrimeBandCorrelation
#print axioms Goldbach.PrivateResearch.eventually_distantPrimeBandCorrelation_suffices
