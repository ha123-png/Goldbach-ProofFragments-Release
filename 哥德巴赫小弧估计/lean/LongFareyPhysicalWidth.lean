import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace Goldbach.PrivateResearch

private theorem card_natCast_mem_interval_le (S : Finset ℕ) {l u : ℝ} (hlu : l ≤ u)
    (hS : ∀ a ∈ S, l ≤ (a : ℝ) ∧ (a : ℝ) ≤ u) :
    (S.card : ℝ) ≤ u - l + 1 := by
  let e : ℕ ↪ ℤ := ⟨fun a => (a : ℤ), Int.ofNat_injective⟩
  have hSub : S.map e ⊆ Icc (⌈l⌉ : ℤ) ⌊u⌋ := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    have h := hS a ha
    apply mem_Icc.mpr
    change (⌈l⌉ : ℤ) ≤ (a : ℤ) ∧ (a : ℤ) ≤ ⌊u⌋
    exact ⟨Int.ceil_le.mpr (by exact_mod_cast h.1),
      Int.le_floor.mpr (by exact_mod_cast h.2)⟩
  have hOrd : (⌈l⌉ : ℤ) ≤ ⌊u⌋ + 1 := by
    have hFloor := Int.floor_mono hlu
    have hCeil := Int.ceil_le_floor_add_one l
    omega
  have hCard : ((S.map e).card : ℤ) ≤ ((Icc (⌈l⌉ : ℤ) ⌊u⌋).card : ℤ) :=
    Int.ofNat_le.mpr (card_le_card hSub)
  rw [card_map, Int.card_Icc_of_le (⌈l⌉ : ℤ) ⌊u⌋ hOrd] at hCard
  have hReal : (S.card : ℝ) ≤ ((⌊u⌋ : ℤ) : ℝ) + 1 - ((⌈l⌉ : ℤ) : ℝ) := by
    exact_mod_cast hCard
  linarith only [hReal, Int.floor_le u, Int.le_ceil l]

/-- Count any finite selection from the rational grid in a physical interval. -/
theorem fareyPhysicalWindow_card_le {q : ℕ} (hq : 0 < q) (b : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (A : Finset ℕ) (hA : ∀ a ∈ A, |(a : ℝ) / q - b| ≤ r) :
    (A.card : ℝ) ≤ 2 * (q : ℝ) * r + 1 := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hLR : (q : ℝ) * (b - r) ≤ (q : ℝ) * (b + r) :=
    mul_le_mul_of_nonneg_left (by linarith only [hr]) hqR.le
  have hGrid (a : ℕ) (ha : a ∈ A) :
      (q : ℝ) * (b - r) ≤ (a : ℝ) ∧ (a : ℝ) ≤ (q : ℝ) * (b + r) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hA a ha)
    refine ⟨?_, ?_⟩
    · have hl' : b - r ≤ (a : ℝ) / q := by linarith only [hl]
      simpa only [mul_comm (b - r) (q : ℝ)] using (le_div_iff₀ hqR).mp hl'
    · have hu' : (a : ℝ) / q ≤ b + r := by linarith only [hu]
      simpa only [mul_comm (b + r) (q : ℝ)] using (div_le_iff₀ hqR).mp hu'
  calc
    _ ≤ (q : ℝ) * (b + r) - (q : ℝ) * (b - r) + 1 :=
      card_natCast_mem_interval_le A hLR hGrid
    _ = _ := by ring

/-- The grid count including the endpoint numerator `q`. -/
theorem fareyPhysicalWindow_range_card_le {q : ℕ} (hq : 0 < q)
    (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (((range (q + 1)).filter (fun a : ℕ => |(a : ℝ) / q - b| ≤ r)).card : ℝ) ≤
      2 * (q : ℝ) * r + 1 :=
  fareyPhysicalWindow_card_le hq b hr _ (fun _ ha => (mem_filter.mp ha).2)

private theorem longFareyPhysicalWidth_le_of_inv_bound {n : ℕ} {r U : ℝ} (hn : 1 ≤ n)
    (hr : 0 ≤ r) (hU : 0 ≤ U) (b : ℝ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 n)
    (hInv : ∀ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ U)
    (A : ℕ → Finset ℕ) (hA : ∀ q ∈ Q, ∀ a ∈ A q, |(a : ℝ) / q - b| ≤ r) :
    (∑ q ∈ Q, (2 / (((n : ℝ) + 1) * (q : ℝ))) * ((A q).card : ℝ)) ≤
      4 * r + 2 * U := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 0 < (n : ℝ) + 1 := add_pos hnR zero_lt_one
  let K := 4 * r + 2 * U
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hRow (q : ℕ) (hq : q ∈ Q) :
      (2 / (((n : ℝ) + 1) * (q : ℝ))) * ((A q).card : ℝ) ≤ K / ((n : ℝ) + 1) := by
    have hqpos : 0 < q := Nat.zero_lt_one.trans_le (mem_Icc.mp (hQ hq)).1
    have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hqpos
    calc
      _ ≤ (2 / (((n : ℝ) + 1) * (q : ℝ))) * (2 * (q : ℝ) * r + 1) :=
        mul_le_mul_of_nonneg_left (fareyPhysicalWindow_card_le hqpos b hr (A q) (hA q hq))
          (by positivity)
      _ = (4 * r + 2 * ((1 : ℝ) / (q : ℝ))) / ((n : ℝ) + 1) := by
        field_simp [hqR.ne', hn₁.ne']
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hn₁.le
        dsimp [K]
        linarith only [hInv q hq]
  have hCard : (Q.card : ℝ) ≤ (n : ℝ) := by
    have h := card_le_card hQ
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ _q ∈ Q, K / ((n : ℝ) + 1) := sum_le_sum hRow
    _ = (Q.card : ℝ) * (K / ((n : ℝ) + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * (K / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (hCard.trans (by linarith)) (div_nonneg hK hn₁.le)
    _ = K := by field_simp [hn₁.ne']

/-- The static width summed over any long denominators and any
selected numerators within one physical interval. -/
theorem longFareyPhysicalWidth_le {n : ℕ} {P r : ℝ} (hn : 1 ≤ n) (hP : 0 < P)
    (hr : 0 ≤ r) (b : ℝ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 n)
    (hLong : ∀ q ∈ Q, (n : ℝ) / P < (q : ℝ))
    (A : ℕ → Finset ℕ) (hA : ∀ q ∈ Q, ∀ a ∈ A q, |(a : ℝ) / q - b| ≤ r) :
    (∑ q ∈ Q, (2 / (((n : ℝ) + 1) * (q : ℝ))) * ((A q).card : ℝ)) ≤
      4 * r + 2 * P / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hInv (q : ℕ) (hq : q ∈ Q) : (1 : ℝ) / (q : ℝ) ≤ P / (n : ℝ) := by
    have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr
      (Nat.zero_lt_one.trans_le (mem_Icc.mp (hQ hq)).1)
    apply (div_le_div_iff₀ hqR hnR).mpr
    have h := (div_lt_iff₀ hP).mp (hLong q hq)
    linarith only [h]
  simpa only [mul_div_assoc] using
    longFareyPhysicalWidth_le_of_inv_bound hn hr (div_nonneg hP.le hnR.le) b Q hQ hInv A hA

/-- The original natural cutoff in `LongDenominatorFareyReduction` gives the
real lower bound required for the static-width estimate. -/
theorem longFareyPhysicalWidth_natCut_le {n P : ℕ} {r : ℝ} (hn : 1 ≤ n) (hP : 0 < P)
    (hr : 0 ≤ r) (b : ℝ) (Q : Finset ℕ) (hQ : Q ⊆ Ioc (n / P) n)
    (A : ℕ → Finset ℕ) (hA : ∀ q ∈ Q, ∀ a ∈ A q, |(a : ℝ) / q - b| ≤ r) :
    (∑ q ∈ Q, (2 / (((n : ℝ) + 1) * (q : ℝ))) * ((A q).card : ℝ)) ≤
      4 * r + 2 * (P : ℝ) / (n : ℝ) := by
  have hPR : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  apply longFareyPhysicalWidth_le hn hPR hr b Q _ _ A hA
  · intro q hq
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (hQ hq)
    exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hlo, hhi⟩
  · intro q hq
    apply (div_lt_iff₀ hPR).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hP).mp (mem_Ioc.mp (hQ hq)).1

/-- If the physical radius is at least the reciprocal of each selected
denominator, the static width is at most six times that radius. -/
theorem longFareyPhysicalWidth_le_of_inv_le {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r)
    (b : ℝ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 n)
    (hInv : ∀ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ r)
    (A : ℕ → Finset ℕ) (hA : ∀ q ∈ Q, ∀ a ∈ A q, |(a : ℝ) / q - b| ≤ r) :
    (∑ q ∈ Q, (2 / (((n : ℝ) + 1) * (q : ℝ))) * ((A q).card : ℝ)) ≤ 6 * r := by
  calc
    _ ≤ 4 * r + 2 * r := longFareyPhysicalWidth_le_of_inv_bound hn hr hr b Q hQ hInv A hA
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.fareyPhysicalWindow_range_card_le
#print axioms Goldbach.PrivateResearch.longFareyPhysicalWidth_le
#print axioms Goldbach.PrivateResearch.longFareyPhysicalWidth_natCut_le
#print axioms Goldbach.PrivateResearch.longFareyPhysicalWidth_le_of_inv_le

