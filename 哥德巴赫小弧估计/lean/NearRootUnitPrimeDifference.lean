module

public import NearRootFullVaughan
public import NearRootNonunitVaughanTypeII
public import UniformLongPrimeReplacement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open Filter Finset MeasureTheory OAI.Problem337
open scoped ArithmeticFunction

namespace Goldbach.PrivateResearch

theorem filtered_range_eq_Ioc (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ArithmeticFunction ℝ) (t : ℝ) :
    residualPolynomial ((range (n+1)).filter P) (fun k => (f k : ℂ)) t =
    Vaughan.weightedSum ((Ioc 0 n).filter P) (fun k => RealPhase.phase (t*k)) f := by
  rw [vaughan_weightedSum_eq_residualPolynomial]
  simp only [residualPolynomial_eq_sum]
  symm
  apply sum_subset
  · exact Finset.filter_subset_filter P (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hk).2))
  · intro k hk hk'
    obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
    by_cases hz : k = 0
    · simp [hz]
    · exact (hk' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz,Nat.le_of_lt_succ (mem_range.mp hk₁)⟩,hk₂⟩)).elim

/-- Reduction of the actual sharp Mangoldt sum to the long primes with
product index coprime to the chosen near-root denominator. -/
theorem eventually_nearRoot_unit_prime_difference {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let U := ⌊(n : ℝ)^(1/40 : ℝ)⌋₊
      let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
      ∃ E : ℝ → ℝ, Continuous E ∧ (∀ t, 0 ≤ E t) ∧
        (∫ t in (0 : ℝ)..1, E t) ≤ ε * n/(1+Real.log n)^2 ∧
        ∀ (a q : ℕ) (t : ℝ), 0 < q → q ≤ n → a.Coprime q →
          Real.sqrt n/(1+Real.log n)^8 ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt n →
          |t - (a : ℝ)/q| ≤ 1/((q : ℝ)*Real.sqrt n) →
          ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
            residualPolynomial ((range (n+1)).filter (fun k => k.Coprime q))
              (fun k => (typeIILongCoeff U V k primeOnlyLog : ℂ)) t‖ ≤
                (n : ℝ)^(14/25 : ℝ) + (n : ℝ)^(281/500 : ℝ) + Real.sqrt (E t) := by
  filter_upwards [eventually_fullVaughan_typeII_difference,
    eventually_nearRoot_asymmetric_noncoprime_typeII, eventually_uniform_typeII_prime_replacement hε]
    with n hFull hNon hUnit
  let U := ⌊(n : ℝ)^(1/40 : ℝ)⌋₊
  let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
  obtain ⟨E,hEc,hEpos,hEpoint,hEint⟩ := hUnit
  refine ⟨E,hEc,hEpos,hEint,?_⟩
  intro a q t hq hqn ha hLo hHi hArc
  let w := fun k : ℕ => RealPhase.phase (t*k)
  let f := Vaughan.typeIICoefficient U * Vaughan.longPart V ArithmeticFunction.vonMangoldt
  let I := Ioc 0 n
  let J := (range (n+1)).filter (fun k => k.Coprime q)
  let A := Vaughan.weightedSum I w ArithmeticFunction.vonMangoldt
  let B := Vaughan.weightedSum I w f
  let D := Vaughan.weightedSum (I.filter (fun k => k.Coprime q)) w f
  let P := residualPolynomial J (fun k => (typeIILongCoeff U V k primeOnlyLog : ℂ)) t
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hOrd := hArc.trans (one_div_le_one_div_of_le (pow_pos hqR 2) (by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left hHi hqR.le))
  have hAB : ‖A-B‖ ≤ (n : ℝ)^(14/25 : ℝ) := hFull q a t hq hqn ha hOrd hLo hHi
  have hBD : ‖B-D‖ ≤ (n : ℝ)^(281/500 : ℝ) := by
    have hSplit : D + noncoprimeVaughanSum n q t f = B :=
      Finset.sum_filter_add_sum_filter_not I (fun k => k.Coprime q) _
    rw [← hSplit,add_sub_cancel_left]
    exact hNon a q t hLo hHi ha hArc
  have hJ : residualPolynomial J (fun k => (typeIILongCoeff U V k ArithmeticFunction.vonMangoldt : ℂ)) t = D := by
    simp_rw [typeIILongCoeff_eq_native]
    exact filtered_range_eq_Ioc n _ f t
  have hDP : ‖D-P‖ ≤ Real.sqrt (E t) := by
    rw [← hJ]
    exact Real.le_sqrt_of_sq_le (hEpoint t q hq hqn)
  have hA : residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t = A := by
    simpa only [filter_true_of_mem (fun _ _ => trivial)] using
      filtered_range_eq_Ioc n (fun _ => True) ArithmeticFunction.vonMangoldt t
  rw [hA]
  change ‖A - P‖ ≤ _
  calc
    _ = ‖(A-B) + (B-D) + (D-P)‖ := by congr 1; abel
    _ ≤ ‖(A-B)+(B-D)‖ + ‖D-P‖ := norm_add_le _ _
    _ ≤ (‖A-B‖+‖B-D‖)+‖D-P‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hAB hBD) hDP

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_unit_prime_difference
