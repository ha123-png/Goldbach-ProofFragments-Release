import NearRootCutoffOneVaughanError
import UniformSmallCutoffReplacement
import VaughanUnitLongPrimeCoeff
import VaughanUnitLongPrimeNested
import NearRootUnitPrimeDifference
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter Finset MeasureTheory OAI.Problem337

namespace Goldbach.PrivateResearch

/-- Signed Fourier sum on composite integers with a prime factor above the
long cutoff. The factor pair is unique for k ≤ n. -/
noncomputable def compositePrimeSpectrum (n Q : ℕ) (t : ℝ) : ℂ :=
  let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
  residualPolynomial (range (n+1))
    (fun k => ((∑ dm ∈ unitLongPrimePairs V k Q, -Real.log (dm.2 : ℝ) : ℝ) : ℂ)) t

theorem compositePrimeSpectrum_eq_cutoff_one (n Q : ℕ) (t : ℝ) :
    compositePrimeSpectrum n Q t = residualPolynomial ((range (n+1)).filter (fun k => k.Coprime Q))
      (fun k => (typeIILongCoeff 1 ⌊(n : ℝ)^(21/40 : ℝ)⌋₊ k primeOnlyLog : ℂ)) t := by
  simp only [compositePrimeSpectrum, residualPolynomial_eq_sum, sum_filter]
  apply sum_congr rfl
  intro k _
  rw [← unit_typeIILongCoeff_one_primeOnly]
  split_ifs <;> simp_all

theorem compositePrimeSpectrum_eq_nested {n Q : ℕ} (hQ : 0 < Q)
    (hQV : Q ≤ ⌊(n : ℝ)^(21/40 : ℝ)⌋₊) (t : ℝ) :
    compositePrimeSpectrum n Q t =
      -∑ d ∈ (Ioc 1 n).filter (fun d => d.Coprime Q),
        ∑ p ∈ (Ioc ⌊(n : ℝ)^(21/40 : ℝ)⌋₊ (n/d)).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (((d*p : ℕ) : ℝ)*t) : ℝ) : ℂ) * Complex.I) :=
  unitLongPrimePairSpectrum_eq_nested n _ Q hQ hQV t

/-- The same continuous error controls every permissible q and auxiliary W.
The short factor has constant coefficient, and the long factor is prime. -/
theorem eventually_nearRoot_composite_prime_difference {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ E : ℝ → ℝ, Continuous E ∧ (∀ t, 0 ≤ E t) ∧
      (∫ t in (0 : ℝ)..1, E t) ≤ ε * n/(1+Real.log n)^2 ∧
      ∀ (a q W : ℕ) (t : ℝ), 0 < q → 0 < W → (W : ℝ) ≤ (n : ℝ)^(1/1000 : ℝ) →
        Real.sqrt n/(1+Real.log n)^8 ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt n → a.Coprime q →
        |t - (a : ℝ)/q| ≤ 1/((q : ℝ)*Real.sqrt n) → ∀ Q : ℕ, Q = q*W ∨ Q = W →
        ‖residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t -
          compositePrimeSpectrum n Q t‖ ≤ (n : ℝ)^(139/250 : ℝ) + Real.sqrt (E t) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nearRoot_unit_vaughan_error_cutoff_one,
    eventually_nearRoot_unit_vaughan_error_cutoff_one_auxOnly,
    eventually_uniform_small_cutoff_typeII_prime_replacement hε] with n hn hNative hAux hReplacement
  obtain ⟨E,hEC,hEp,hEd,hEi⟩ := hReplacement 1 le_rfl (properPower_cutoffs hn).1
  refine ⟨E,hEC,hEp,hEi,?_⟩
  intro a q W t hq hW hWn hLo hHi ha hArc Q hChoice
  let V := ⌊(n : ℝ)^(21/40 : ℝ)⌋₊
  let f := Vaughan.typeIICoefficient 1 * Vaughan.longPart V ArithmeticFunction.vonMangoldt
  let w := fun k : ℕ => RealPhase.phase (t*k)
  let I := (range (n+1)).filter (fun k => k.Coprime Q)
  let A := residualPolynomial (range (n+1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) t
  let T := residualPolynomial I (fun k => (typeIILongCoeff 1 V k ArithmeticFunction.vonMangoldt : ℂ)) t
  let P := compositePrimeSpectrum n Q t
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : 0 < (n : ℝ) := zero_lt_one.trans_le h₁
  have hQpos : 0 < Q := hChoice.elim (fun h => h ▸ Nat.mul_pos hq hW) (fun h => h ▸ hW)
  have hQqW : Q ≤ q*W := hChoice.elim (fun h => h.le) (fun h => h.le.trans (Nat.le_mul_of_pos_left W hq))
  have hQn : Q ≤ n := hQqW.trans (by
    apply (Nat.cast_le (α := ℝ)).mp
    change ((q*W : ℕ) : ℝ) ≤ n
    rw [Nat.cast_mul]
    rw [Real.sqrt_eq_rpow] at hHi
    calc
      _ ≤ (n : ℝ)^(1/2 : ℝ) * (n : ℝ)^(1/1000 : ℝ) := mul_le_mul hHi hWn (Nat.cast_nonneg W) (by positivity)
      _ ≤ (n : ℝ)^(1 : ℝ) := by rw [← Real.rpow_add hnr]; exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
      _ = _ := Real.rpow_one _)
  have hA : A = Vaughan.weightedSum (Ioc 0 n) w ArithmeticFunction.vonMangoldt := by
    simpa only [filter_true_of_mem (fun _ _ => trivial)] using
      filtered_range_eq_Ioc n (fun _ => True) ArithmeticFunction.vonMangoldt t
  have hT : T = Vaughan.weightedSum ((Ioc 0 n).filter (fun k => k.Coprime Q)) w f := by
    dsimp only [T]
    simp_rw [typeIILongCoeff_eq_native]
    exact filtered_range_eq_Ioc n _ f t
  have hAT : ‖A-T‖ ≤ (n : ℝ)^(139/250 : ℝ) := by
    rw [hA,hT]
    rcases hChoice with h | h
    · rw [h]
      exact hNative a q W t hW hWn hLo hHi ha hArc
    · rw [h]
      exact hAux a q W t hW hWn hLo hHi ha hArc
  have hTP : ‖T-P‖ ≤ Real.sqrt (E t) := by
    dsimp only [P]
    rw [compositePrimeSpectrum_eq_cutoff_one]
    exact Real.le_sqrt_of_sq_le (hEd t Q hQpos hQn)
  change ‖A-P‖ ≤ _
  calc
    _ = ‖(A-T)+(T-P)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le (A-T) (T-P)
    _ ≤ _ := add_le_add hAT hTP

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_composite_prime_difference
