import PackedReciprocal

namespace MertensPackedReciprocal

private theorem pack_congr {w n : Nat} {a b : Nat → Nat} (h : ∀ i < n, a i = b i) :
    pack w n a = pack w n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (by omega), ih (fun i hi => h (i + 1) (by omega))]

private theorem pack_add (w n : Nat) (a b : Nat → Nat) :
    pack w n a + pack w n b = pack w n (fun i => a i + b i) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [pack, ← ih (fun i => a (i + 1)) (fun i => b (i + 1)), Nat.mul_add]
    omega

private theorem pack_scale (w n p : Nat) (a : Nat → Nat) :
    pack w n a * p = pack w n (fun i => a i * p) := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih => simp only [pack, Nat.add_mul, Nat.mul_assoc, ih]

/-- If every subtraction is nonnegative, packed subtraction has no inter-lane borrow. -/
theorem pack_sub {w n : Nat} {a b : Nat → Nat} (h : ∀ i < n, b i ≤ a i) :
    pack w n a - pack w n b = pack w n (fun i => a i - b i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  apply pack_congr
  intro i hi
  have := h i hi
  omega

private theorem pack_lt {w n : Nat} {a : Nat → Nat} (h : ∀ i < n, a i < 2 ^ w) :
    pack w n a < 2 ^ (w * n) := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih =>
    have h0 := h 0 (by omega)
    have hs := ih (fun i hi => h (i + 1) (by omega))
    rw [pack]
    calc
      _ < 2 ^ w * (pack w n (fun i => a (i + 1)) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (w * (n + 1)) := by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

/-- Masked right shift of a whole word equals packing the individual lane shifts. -/
theorem shift_mask_pack {w k t n : Nat} {values : Nat → Nat}
    (hw : 0 < w) (hwidth : k + t ≤ w)
    (hvalues : ∀ i < n, values i < 2 ^ w)
    (hquot : ∀ i < n, values i / 2 ^ t < 2 ^ k) :
    ((pack w n values >>> t) &&& mask w k n) = pack w n (fun i => values i / 2 ^ t) := by
  have hpow : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : ∀ i < n, (2 ^ k : Nat) - 1 < 2 ^ w := by
    intro i hi
    have := Nat.two_pow_pos k
    omega
  have hq : ∀ i < n, values i / 2 ^ t < 2 ^ w := fun i hi =>
    Nat.lt_of_lt_of_le (hquot i hi) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  let i := j / w
  let r := j % w
  have hr : r < w := Nat.mod_lt _ hw
  have hindex : w * i + r = j := Nat.div_add_mod _ _
  by_cases hi : i < n
  · rw [← hindex, Nat.testBit_and, Nat.testBit_shiftRight, mask,
      testBit_pack hm hi hr, Nat.testBit_two_pow_sub_one, testBit_pack hq hi hr]
    by_cases hrk : r < k
    · have hrt : t + r < w := by omega
      rw [show t + (w * i + r) = w * i + (t + r) by omega, testBit_pack hvalues hi hrt,
        Nat.testBit_div_two_pow]
      simp [hrk, Nat.add_comm]
    · have hzero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hquot i hi)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ r)))
      simp [hrk, hzero]
  · have hni : n ≤ i := by omega
    have hz : w * n ≤ j := Nat.le_trans (Nat.mul_le_mul_left w hni) (by omega)
    have hbound : 2 ^ (w * n) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hz
    have hleft : ((pack w n values >>> t) &&& mask w k n) < 2 ^ j :=
      Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_of_lt_of_le (pack_lt hm) hbound)
    have hright : pack w n (fun i => values i / 2 ^ t) < 2 ^ j :=
      Nat.lt_of_lt_of_le (pack_lt hq) hbound
    rw [Nat.testBit_lt_two_pow hleft, Nat.testBit_lt_two_pow hright]

/-- Exact packed correction using precomputed lane-one and guard words. -/
def repair (g p values lower ones guards : Nat) : Nat :=
  lower + (((values - lower * p + guards - ones * p) >>> g) &&& ones)

theorem repair_pack {w g p n : Nat} {values lower : Nat → Nat}
    (hw : g + 1 ≤ w) (hp : 0 < p) (hpfit : p ≤ 2 ^ g)
    (hvalues : ∀ i < n, values i < 2 ^ g)
    (hlo : ∀ i < n, lower i ≤ values i / p)
    (hhi : ∀ i < n, values i / p ≤ lower i + 1) :
    repair g p (pack w n values) (pack w n lower) (mask w 1 n) (pack w n fun _ => 2 ^ g) =
      pack w n (fun i => values i / p) := by
  let r (i : Nat) := values i - lower i * p
  let c (i : Nat) := r i + 2 ^ g - p
  have hres : pack w n values - pack w n lower * p = pack w n r := by
    rw [pack_scale, pack_sub (fun i hi => (Nat.le_div_iff_mul_le hp).1 (hlo i hi))]
  have hdiv : mask w 1 n * p = pack w n (fun _ => p) := by
    simp [mask, pack_scale]
  have hcompare : pack w n r + (pack w n fun _ => 2 ^ g) - mask w 1 n * p = pack w n c := by
    rw [hdiv, pack_add, pack_sub (by intro _ _; omega)]
  have hc : ∀ i < n, c i < 2 ^ (g + 1) := by
    intro i hi
    have hr : r i < 2 ^ g := Nat.lt_of_le_of_lt (Nat.sub_le ..) (hvalues i hi)
    unfold c
    rw [Nat.pow_succ]
    omega
  have hq : ∀ i < n, c i / 2 ^ g < 2 ^ 1 := by
    intro i hi
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).2
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_comm _ 2] using hc i hi
  have hcw : ∀ i < n, c i < 2 ^ w := fun i hi =>
    Nat.lt_of_lt_of_le (hc i hi) (Nat.pow_le_pow_right (by decide) hw)
  have hwidth : 1 + g ≤ w := by omega
  rw [repair, hres, hcompare, shift_mask_pack (by omega) hwidth hcw hq, pack_add]
  apply pack_congr
  intro i hi
  have hcorrect := add_correction hp (hlo i hi) (hhi i hi)
  have haux : c i / 2 ^ g = if p ≤ r i then 1 else 0 := by
    by_cases h : p ≤ r i
    · have hl : 2 ^ g ≤ c i := by unfold c; omega
      have hh : 1 ≤ c i / 2 ^ g := (Nat.le_div_iff_mul_le (Nat.two_pow_pos g)).2 (by simpa using hl)
      simp only [h, ite_true]
      have := hq i hi
      omega
    · have hl : c i < 2 ^ g := by
        have := Nat.two_pow_pos g
        unfold c
        omega
      simp [h, Nat.div_eq_of_lt hl]
  rw [haux, hcorrect]

theorem applyMask_pack {w k t m n : Nat} {values : Nat → Nat}
    (hw : 0 < w) (hwidth : k + t ≤ w) (hm : m ≤ 2 ^ t)
    (hvalues : ∀ i < n, values i < 2 ^ k) :
    applyMask t m (mask w k n) (pack w n values) = pack w n (fun i => values i * m / 2 ^ t) := by
  have hproduct : ∀ i < n, values i * m < 2 ^ (k + t) := by
    intro i hi
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hm)
      (Nat.mul_lt_mul_of_pos_right (hvalues i hi) (Nat.two_pow_pos t))
  rw [applyMask, pack_scale]
  exact shift_mask_pack hw hwidth
    (fun i hi => Nat.lt_of_lt_of_le (hproduct i hi) (Nat.pow_le_pow_right (by decide) hwidth))
    (fun i hi => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).2 (by
      simpa only [Nat.pow_add] using hproduct i hi))

/-- Whole-word exact division, with one bitwise correction after rounded reciprocal division. -/
theorem divide_pack_eq {w k t g p n : Nat} {values : Nat → Nat}
    (hkt : k ≤ t) (hkw : k + t ≤ w) (hkg : k ≤ g) (hgw : g + 1 ≤ w)
    (hp : 0 < p) (hpfit : p ≤ 2 ^ g) (hvalues : ∀ i < n, values i < 2 ^ k) :
    repair g p (pack w n values) (applyMask t (2 ^ t / p) (mask w k n) (pack w n values))
        (mask w 1 n) (pack w n fun _ => 2 ^ g) = pack w n (fun i => values i / p) := by
  rw [applyMask_pack (by omega) hkw (Nat.div_le_self ..) hvalues]
  have ht : ∀ i < n, values i < 2 ^ t := fun i hi =>
    Nat.lt_of_lt_of_le (hvalues i hi) (Nat.pow_le_pow_right (by decide) hkt)
  exact repair_pack hgw hp hpfit
    (fun i hi => Nat.lt_of_lt_of_le (hvalues i hi) (Nat.pow_le_pow_right (by decide) hkg))
    (fun i hi => (reciprocal_bounds (ht i hi) hp).1)
    (fun i hi => (reciprocal_bounds (ht i hi) hp).2)

end MertensPackedReciprocal

#print axioms MertensPackedReciprocal.shift_mask_pack
#print axioms MertensPackedReciprocal.repair_pack
#print axioms MertensPackedReciprocal.divide_pack_eq
