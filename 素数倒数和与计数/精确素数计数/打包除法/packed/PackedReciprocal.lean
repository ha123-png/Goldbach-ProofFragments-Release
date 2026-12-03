import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Decide

namespace MertensPackedReciprocal

/-- Pack the first `n` values in `w`-bit lanes, with lane zero least significant. -/
def pack (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, values => values 0 + 2 ^ w * pack w n (fun i => values (i + 1))

def lane (w i value : Nat) : Nat := (value >>> (w * i)) &&& (2 ^ w - 1)

def mask (w k n : Nat) : Nat := pack w n fun _ => 2 ^ k - 1

/-- Supply a precomputed `mask w k n` to reuse it across sieve stages. -/
def applyMask (t m laneMask value : Nat) : Nat := ((value * m) >>> t) &&& laneMask

private theorem pack_mul (w n m : Nat) (values : Nat → Nat) :
    pack w n values * m = pack w n (fun i => values i * m) := by
  induction n generalizing values with
  | zero => simp [pack]
  | succ n ih => simp only [pack, Nat.add_mul, Nat.mul_assoc, ih]

theorem testBit_pack {w n i j : Nat} {values : Nat → Nat}
    (hvalues : ∀ i < n, values i < 2 ^ w) (hi : i < n) (hj : j < w) :
    (pack w n values).testBit (w * i + j) = (values i).testBit j := by
  induction n generalizing i values with
  | zero => omega
  | succ n ih =>
    have hv := hvalues 0 (Nat.zero_lt_succ n)
    rw [pack, Nat.add_comm (values 0), Nat.testBit_two_pow_mul_add _ hv]
    cases i with
    | zero => simp [hj]
    | succ i =>
      have hindex : w * (i + 1) + j = w + (w * i + j) := by
        rw [Nat.mul_succ]
        omega
      rw [hindex, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact ih (fun i h => hvalues (i + 1) (by omega)) (by omega)

theorem lane_pack {w n i : Nat} {values : Nat → Nat}
    (hvalues : ∀ i < n, values i < 2 ^ w) (hi : i < n) :
    lane w i (pack w n values) = values i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < w
  · simp only [hj, decide_true, Bool.and_true]
    exact testBit_pack hvalues hi hj
  · have h := Nat.lt_of_lt_of_le (hvalues i hi)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ j))
    simp [hj, Nat.testBit_lt_two_pow h]

/-- One scalar product and one masked shift evaluate all the lane products without carry. -/
theorem lane_applyMask {w k t m n i : Nat} {values : Nat → Nat}
    (htw : k + t ≤ w) (hm : m ≤ 2 ^ t) (hi : i < n)
    (hvalues : ∀ i < n, values i < 2 ^ k) :
    lane w i (applyMask t m (mask w k n) (pack w n values)) = values i * m / 2 ^ t := by
  have hproduct : ∀ i < n, values i * m < 2 ^ (k + t) := by
    intro i hi
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hm)
      (Nat.mul_lt_mul_of_pos_right (hvalues i hi) (Nat.two_pow_pos t))
  have hproductWide : ∀ i < n, values i * m < 2 ^ w := by
    intro i hi
    exact Nat.lt_of_lt_of_le (hproduct i hi) (Nat.pow_le_pow_right (by decide) htw)
  have hmask : ∀ i < n, (2 ^ k : Nat) - 1 < 2 ^ w := by
    intro _ _
    have h := Nat.two_pow_pos k
    exact Nat.lt_of_lt_of_le (show (2 ^ k : Nat) - 1 < 2 ^ k by omega)
      (Nat.pow_le_pow_right (by decide) (by omega : k ≤ w))
  have hquot : values i * m / 2 ^ t < 2 ^ k := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).2
    simpa only [Nat.pow_add] using hproduct i hi
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, applyMask, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, mask, pack_mul]
  by_cases hjw : j < w
  · have htest := testBit_pack (j := j) hmask hi hjw
    rw [htest, Nat.testBit_two_pow_sub_one]
    by_cases hjk : j < k
    · have hjt : t + j < w := by omega
      rw [show t + (w * i + j) = w * i + (t + j) by omega,
        testBit_pack hproductWide hi hjt, Nat.testBit_div_two_pow]
      simp [hjw, hjk, Nat.add_comm]
    · have h := Nat.lt_of_lt_of_le hquot
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ j))
      simp [hjk, Nat.testBit_lt_two_pow h]
  · have h := Nat.lt_of_lt_of_le hquot
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ j))
    simp [hjw, Nat.testBit_lt_two_pow h]

/-- Rounding the inverse down loses at most one from the integer quotient. -/
theorem reciprocal_bounds {x p t : Nat} (hx : x < 2 ^ t) (hp : 0 < p) :
    let q := x * (2 ^ t / p) / 2 ^ t
    q ≤ x / p ∧ x / p ≤ q + 1 := by
  let A := 2 ^ t
  let m := A / p
  let q := x * m / A
  change q ≤ x / p ∧ x / p ≤ q + 1
  have hA : 0 < A := Nat.two_pow_pos _
  have hm : m * p ≤ A := Nat.div_mul_le_self ..
  have hm' : A < (m + 1) * p := (Nat.div_lt_iff_lt_mul hp).1 (Nat.lt_succ_self _)
  have hq : q * A ≤ x * m := Nat.div_mul_le_self ..
  have hq' : x * m < (q + 1) * A := (Nat.div_lt_iff_lt_mul hA).1 (Nat.lt_succ_self _)
  constructor
  · apply (Nat.le_div_iff_mul_le hp).2
    apply (Nat.mul_le_mul_right_iff hA).1
    calc
      q * p * A = q * A * p := by rw [Nat.mul_assoc, Nat.mul_comm p A, ← Nat.mul_assoc]
      _ ≤ x * m * p := Nat.mul_le_mul_right _ hq
      _ ≤ x * A := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).2
    apply Nat.lt_of_mul_lt_mul_right (a := A)
    have hxp : x * p < A * p := Nat.mul_lt_mul_of_pos_right hx hp
    calc
      x * A ≤ x * ((m + 1) * p) := Nat.mul_le_mul_left _ (Nat.le_of_lt hm')
      _ = x * m * p + x * p := by simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      _ < ((q + 1) * A) * p + A * p :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hq' hp) hxp
      _ = ((q + 1) * A + 1 * A) * p := by
        simpa only [Nat.one_mul] using (Nat.add_mul ((q + 1) * A) A p).symm
      _ = (q + 1 + 1) * p * A := by
        rw [← Nat.add_mul, Nat.mul_assoc, Nat.mul_comm A p, ← Nat.mul_assoc]

theorem lane_division_bounds {w k t n i p : Nat} {values : Nat → Nat}
    (ht : k ≤ t) (hw : k + t ≤ w) (hp : 0 < p) (hi : i < n)
    (hvalues : ∀ i < n, values i < 2 ^ k) :
    let q := lane w i (applyMask t (2 ^ t / p) (mask w k n) (pack w n values))
    q ≤ values i / p ∧ values i / p ≤ q + 1 := by
  dsimp only
  rw [lane_applyMask hw (Nat.div_le_self ..) hi hvalues]
  exact reciprocal_bounds (Nat.lt_of_lt_of_le (hvalues i hi)
    (Nat.pow_le_pow_right (by decide) ht)) hp

/-- The single missing quotient unit is determined by the nonnegative residual. -/
theorem add_correction {x p q : Nat} (hp : 0 < p)
    (hl : q ≤ x / p) (hu : x / p ≤ q + 1) :
    x / p = q + if p ≤ x - q * p then 1 else 0 := by
  have hqp := (Nat.le_div_iff_mul_le hp).1 hl
  by_cases h : p ≤ x - q * p
  · have h' : q * p + p ≤ x := by omega
    have hle := (Nat.le_div_iff_mul_le hp).2
      (show (q + 1) * p ≤ x by simpa only [Nat.add_mul, Nat.one_mul] using h')
    simp only [h, ite_true]
    omega
  · have h' : x < q * p + p := by omega
    have hlt := (Nat.div_lt_iff_lt_mul hp).2
      (show x < (q + 1) * p by simpa only [Nat.add_mul, Nat.one_mul] using h')
    simp only [h, ite_false, Nat.add_zero]
    omega

/-- A guard bit tests the residual against the divisor, with no borrow from the next lane. -/
theorem guard_testBit {r p g : Nat} (hp : p ≤ 2 ^ g) (hr : r < 2 ^ g) :
    (2 ^ g + r - p).testBit g = decide (p ≤ r) := by
  by_cases h : p ≤ r
  · have hlo : 2 ^ g ≤ 2 ^ g + r - p := by omega
    have hhi : 2 ^ g + r - p < 2 ^ (g + 1) := by
      rw [Nat.pow_succ]
      omega
    simp [h, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hlo hhi]
  · have hl : 2 ^ g + r - p < 2 ^ g := by
      have hpos := Nat.two_pow_pos g
      omega
    simp [h, Nat.testBit_lt_two_pow hl]

end MertensPackedReciprocal

#print axioms MertensPackedReciprocal.lane_applyMask
#print axioms MertensPackedReciprocal.lane_division_bounds
