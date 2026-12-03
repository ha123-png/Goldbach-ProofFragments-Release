module

public import VaughanTypeIOriginalSections
public import VaughanLongPrimeEnergy

public section

open OAI.Problem337 Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Goldbach.PrivateResearch

theorem vaughanLongMu_eq_native (U d : ℕ) :
    vaughanLongMu U d = Vaughan.typeIICoefficient U d := by
  rw [vaughanLongMu_eq_convolution]
  rfl

/-- Exact coefficient equality, including at product index zero. -/
theorem typeIILongCoeff_eq_native (U V k : ℕ) (w : ArithmeticFunction ℝ) :
    typeIILongCoeff U V k w = (Vaughan.typeIICoefficient U * Vaughan.longPart V w) k := by
  rw [typeIILongCoeff, ArithmeticFunction.mul_apply, sum_filter]
  apply sum_congr rfl
  intro dm _
  rw [Vaughan.longPart_apply, vaughanLongMu_eq_native]
  by_cases hd : U < dm.1
  · by_cases hm : V < dm.2 <;> simp [hd,hm]
  · rw [Vaughan.typeIICoefficient_eq_zero U dm.1 (Nat.le_of_not_gt hd)]
    simp [hd]

noncomputable def primeOnlyLogAF : ArithmeticFunction ℝ :=
  ⟨primeOnlyLog, by simp [primeOnlyLog]⟩

theorem primeOnlyLogAF_coe : (primeOnlyLogAF : ℕ → ℝ) = primeOnlyLog := by
  unfold primeOnlyLogAF
  rfl

theorem native_typeII_sub_primeOnly (U V k : ℕ) :
    (Vaughan.typeIICoefficient U * Vaughan.longPart V ArithmeticFunction.vonMangoldt) k -
      (Vaughan.typeIICoefficient U * Vaughan.longPart V primeOnlyLogAF) k =
        vaughanProperPowerCoeff U V k := by
  rw [← typeIILongCoeff_eq_native, ← typeIILongCoeff_eq_native]
  exact longCoeff_sub_prime U V k

end Goldbach.PrivateResearch
