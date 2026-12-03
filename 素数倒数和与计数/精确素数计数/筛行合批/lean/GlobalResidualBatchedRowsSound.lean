import GlobalResidualBatchedRows

namespace MertensGather

open MertensBucketBitmap MertensHighBitmap MertensPackedReciprocal

private theorem repeatBatchMask (stride size mask : ℕ) (hs : 0 < stride) :
    mask * repeatWord stride size 1 = pack stride size (fun _ => mask) := by
  rw [mul_comm, repeat_word_pack _ _ _ hs, vector_scale]
  simp only [one_mul]

private theorem trimLow_lt {m d stride : ℕ} (hm : m < 2^stride) :
    (m >>> d) <<< d < 2^stride := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact (Nat.div_mul_le_self _ _).trans_lt hm

private theorem scatterStep_lt {s : Switch} {z stride : ℕ}
    (hz : z < 2^stride) (hm : s.mask < 2^stride) :
    scatterStep s z < 2^stride :=
  Nat.or_lt_two_pow
    (Nat.xor_lt_two_pow hz (Nat.and_le_left.trans_lt hz))
    (Nat.and_le_right.trans_lt hm)

private theorem batchScatterStep_pack {stride size : ℕ} (hs : 0 < stride)
    {s : Switch} (hm : s.mask < 2^stride) {f : ℕ → ℕ} (hf : ∀ i < size, f i < 2^stride) :
    let z := pack stride size f
    let stay := pack stride size (fun _ => s.mask)
    let move := pack stride size (fun _ => (s.mask >>> s.shift) <<< s.shift)
    (z ^^^ (z &&& stay)) ||| ((z <<< s.shift) &&& move) =
      pack stride size (fun i => scatterStep s (f i)) := by
  dsimp only
  have hstay : ∀ i < size, (fun _ : ℕ => s.mask) i < 2^stride := fun _ _ => hm
  have hmove : ∀ i < size, (fun _ : ℕ => (s.mask >>> s.shift) <<< s.shift) i < 2^stride :=
    fun _ _ => trimLow_lt hm
  apply vector_ext hs
    (Nat.or_lt_two_pow
      (Nat.xor_lt_two_pow (vector_size hf) (Nat.and_le_left.trans_lt (vector_size hf)))
      (Nat.and_le_right.trans_lt (vector_size hmove)))
    (fun i hi => scatterStep_lt (hf i hi) hm)
  intro i hi p hp
  rw [step_bit]
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_pack hf hi hp,
    testBit_pack hstay hi hp, testBit_pack hmove hi hp, Nat.testBit_shiftLeft]
  by_cases ht : s.shift ≤ p
  · have hg : s.shift ≤ stride * i + p := by omega
    have hx : stride * i + p - s.shift = stride * i + (p - s.shift) := by omega
    have ht' : p - s.shift < stride := by omega
    rw [hx, testBit_pack hf hi ht', Nat.testBit_shiftRight, show s.shift + (p - s.shift) = p by omega]
    cases s.mask.testBit p <;> cases (f i).testBit p <;>
      cases (f i).testBit (p - s.shift) <;> simp [ht, hg]
  · cases s.mask.testBit p <;> cases (f i).testBit p <;> simp [ht]

theorem batchRoute_lt {stride : ℕ} {sw : List Switch}
    (hm : ∀ s ∈ sw, s.mask < 2^stride) {z : ℕ} (hz : z < 2^stride) :
    route sw z < 2^stride := by
  induction sw with
  | nil => exact hz
  | cons s tail ih =>
    rw [route, forceNat_eq]
    exact scatterStep_lt (ih (fun op hop => hm op (by simp [hop])))
      (hm s (by simp))

theorem batchRoute_pack {stride size : ℕ} (hs : 0 < stride) (sw : List Switch)
    (hm : ∀ op ∈ sw, op.mask < 2^stride) {f : ℕ → ℕ} (hf : ∀ i < size, f i < 2^stride) :
    batchRoute (batchScatterPlan (repeatWord stride size 1) sw) (pack stride size f) =
      pack stride size (fun i => route sw (f i)) := by
  induction sw with
  | nil => rfl
  | cons s tail ih =>
    have htail : ∀ op ∈ tail, op.mask < 2^stride := fun op hop => hm op (by simp [hop])
    simp only [batchScatterPlan, forceNat_eq, batchRoute, ih htail, route]
    rw [repeatBatchMask _ _ _ hs, repeatBatchMask _ _ _ hs]
    exact batchScatterStep_pack hs (hm s (by simp)) (fun i hi => batchRoute_lt htail (hf i hi))

private theorem lowBits_bit (w p : ℕ) : (lowBits w).testBit p = decide (p < w) := by
  simp [lowBits, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

private theorem batchRead_pack {stride size d m : ℕ} (hs : 0 < stride)
    (hm : m < 2^stride) {f : ℕ → ℕ} (hf : ∀ i < size, f i < 2^stride) :
    ((pack stride size f >>> d) &&& pack stride size (fun _ => m &&& lowBits (stride - d))) =
      pack stride size (fun i => (f i >>> d) &&& m) := by
  have hread : ∀ i < size, (fun _ : ℕ => m &&& lowBits (stride - d)) i < 2^stride :=
    fun _ _ => Nat.and_le_left.trans_lt hm
  apply vector_ext hs (Nat.and_le_right.trans_lt (vector_size hread))
    (fun _ _ => Nat.and_le_right.trans_lt hm)
  intro i hi p hp
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pack hread hi hp, lowBits_bit]
  by_cases ht : d + p < stride
  · rw [show d + (stride * i + p) = stride * i + (d + p) by omega, testBit_pack hf hi ht]
    simp [show p < stride - d by omega]
  · have hzero : (f i).testBit (d + p) = false :=
      Nat.testBit_lt_two_pow ((hf i hi).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt ht)))
    simp [hzero, show ¬ p < stride - d by omega]

private theorem fieldMask_lt {a : FieldOp} {stride : ℕ}
    (ha : a.mask + (a.mask <<< a.dest) < 2^stride) : a.mask < 2^stride :=
  (Nat.le_add_right _ _).trans_lt ha

theorem batchFieldStep_lt {a : FieldOp} {stride : ℕ}
    (ha : a.mask + (a.mask <<< a.dest) < 2^stride) (z : ℕ) :
    (z &&& a.mask) + (((z >>> a.off) &&& a.mask) <<< a.dest) < 2^stride := by
  apply Nat.lt_of_le_of_lt _ ha
  simp only [Nat.shiftLeft_eq]
  exact Nat.add_le_add Nat.and_le_right (Nat.mul_le_mul_right _ Nat.and_le_right)

theorem batchFields_pack {stride size : ℕ} (hs : 0 < stride) (ops : List FieldOp)
    (hm : ∀ a ∈ ops, a.mask + (a.mask <<< a.dest) < 2^stride)
    {f : ℕ → ℕ} (hf : ∀ i < size, f i < 2^stride) :
    batchFields (batchFieldPlan stride (repeatWord stride size 1) ops) (pack stride size f) =
      pack stride size (fun i => runFields ops (f i)) := by
  induction ops generalizing f with
  | nil => rfl
  | cons a tail ih =>
    have ha := hm a (by simp)
    have htail : ∀ op ∈ tail, op.mask + (op.mask <<< op.dest) < 2^stride :=
      fun op hop => hm op (by simp [hop])
    simp only [batchFieldPlan, forceNat_eq, batchFields, runFields]
    rw [repeatBatchMask _ _ _ hs, repeatBatchMask _ _ _ hs,
      vector_and hs hf (fun _ _ => fieldMask_lt ha), batchRead_pack hs (fieldMask_lt ha) hf]
    simp only [Nat.shiftLeft_eq, vector_scale, vector_add]
    simpa only [Nat.shiftLeft_eq] using ih htail
      (f := fun i => (f i &&& a.mask) + (((f i >>> a.off) &&& a.mask) <<< a.dest))
      (fun i _ => batchFieldStep_lt ha (f i))

#print axioms batchRoute_pack
#print axioms batchFields_pack

end MertensGather

