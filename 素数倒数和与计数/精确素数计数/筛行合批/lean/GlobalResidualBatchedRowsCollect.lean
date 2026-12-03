import GlobalResidualBatchedRowsSound

namespace MertensGather

open MertensBucketBitmap MertensHighBitmap MertensPackedReciprocal

private theorem packBatchRows_eq (stride offset mask size : ℕ) (rows : List ℕ)
    (hsize : rows.length ≤ size) :
    packBatchRows stride offset mask rows =
      pack stride size (fun i => (rows.getD i 0 >>> offset) &&& mask) := by
  induction size generalizing rows with
  | zero =>
    cases rows with
    | nil => rfl
    | cons a t => simp at hsize
  | succ size ih =>
    cases rows with
    | nil =>
      have hzero : pack stride size (fun _ => 0) = 0 := by
        simpa only [packBatchRows, List.getD_nil, Nat.zero_shiftRight, Nat.zero_and] using
          (ih [] (by simp)).symm
      simp only [pack, List.getD_nil, Nat.zero_shiftRight, Nat.zero_and,
        packBatchRows, hzero, mul_zero, zero_add]
    | cons a t =>
      have ht : t.length ≤ size := by simpa using hsize
      simp only [packBatchRows, forceNat_eq, pack, List.getD_cons_zero, List.getD_cons_succ,
        ih t ht, Nat.shiftLeft_eq]
      rw [Nat.mul_comm]

private theorem fieldRun_lt {stride : ℕ} {ops : List FieldOp}
    (hm : ∀ a ∈ ops, a.mask + (a.mask <<< a.dest) < 2^stride)
    {z : ℕ} (hz : z < 2^stride) :
    runFields ops z < 2^stride := by
  induction ops generalizing z with
  | nil => exact hz
  | cons a tail ih =>
    rw [runFields, forceNat_eq]
    apply ih (fun a ha => hm a (by simp [ha]))
    exact batchFieldStep_lt (hm a (by simp)) z

private theorem unpackBatchRows_pack {stride outputMask size : ℕ}
    (hm : outputMask < 2^stride) (f : ℕ → ℕ)
    (rows : List ℕ) (hsize : rows.length ≤ size)
    (hf : ∀ i < size, f (rows.getD i 0) < 2^stride) :
    unpackBatchRows stride outputMask rows.length (pack stride size (fun i => f (rows.getD i 0))) =
      rows.map (fun x => f x &&& outputMask) := by
  induction rows generalizing size with
  | nil => rfl
  | cons x tail ih =>
    cases size with
    | zero => simp at hsize
    | succ size =>
      have ht : tail.length ≤ size := by simpa using hsize
      have hlow : f x < 2^stride := by simpa only [List.getD_cons_zero] using hf 0 (by omega)
      have htail (i : ℕ) (hi : i < size) : f (tail.getD i 0) < 2^stride := by
        simpa only [List.getD_cons_succ] using hf (i+1) (by omega)
      let rest := pack stride size (fun i => f (tail.getD i 0))
      have hmod (word : ℕ) : word % 2^stride &&& outputMask = word &&& outputMask := by
        rw [←Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
          Nat.and_comm (2^stride-1) outputMask, Nat.and_two_pow_sub_one_of_lt_two_pow hm]
      simp only [List.length_cons, unpackBatchRows, forceNat_eq, pack, List.getD_cons_zero,
        List.getD_cons_succ, List.map_cons]
      change ((f x + 2^stride * rest) &&& outputMask) ::
        unpackBatchRows stride outputMask tail.length ((f x + 2^stride * rest) >>> stride) = _
      rw [← hmod (f x + 2^stride * rest), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow,
        Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlow, zero_add]
      exact congrArg (fun t => (f x &&& outputMask) :: t) (ih ht htail)

theorem collectBatch_eq {stride size outputMask active offset inputMask : ℕ}
    (hs : 0 < stride) (ho : outputMask < 2^stride) (ha : active < 2^stride)
    (hi : inputMask < 2^stride) (switches : List Switch) (finishes : List FieldOp)
    (hroute : ∀ op ∈ switches, op.mask < 2^stride)
    (hfinish : ∀ op ∈ finishes, op.mask + (op.mask <<< op.dest) < 2^stride)
    (rows : List ℕ) (hrows : rows.length ≤ size) :
    collectBatch (preparedBatch stride size outputMask active switches finishes) offset inputMask rows =
      rows.map (fun x => runFields finishes (route switches ((x >>> offset) &&& inputMask) &&& active)
        &&& outputMask) := by
  have hinput (i : ℕ) (_ : i < size) : (rows.getD i 0 >>> offset) &&& inputMask < 2^stride :=
    Nat.and_le_right.trans_lt hi
  have hactive (i : ℕ) (_ : i < size) : (fun _ : ℕ => active) i < 2^stride := ha
  have hm : active * repeatWord stride size 1 = pack stride size (fun _ => active) := by
    rw [mul_comm, repeat_word_pack _ _ _ hs, vector_scale]
    simp only [one_mul]
  have hrouted (i : ℕ) (hir : i < size) :
      route switches ((rows.getD i 0 >>> offset) &&& inputMask) < 2^stride := by
    exact batchRoute_lt hroute (hinput i hir)
  simp only [collectBatch, preparedBatch, forceNat_eq]
  rw [packBatchRows_eq _ _ _ _ _ hrows, batchRoute_pack hs switches hroute hinput, hm,
    vector_and hs hrouted hactive, batchFields_pack hs finishes hfinish
      (fun i h => Nat.and_le_right.trans_lt (hactive i h))]
  exact unpackBatchRows_pack ho
    (fun x => runFields finishes (route switches ((x >>> offset) &&& inputMask) &&& active))
    rows hrows (fun i h => fieldRun_lt hfinish (Nat.and_le_right.trans_lt (hactive i h)))

#print axioms collectBatch_eq

theorem groupedBatchRows_eq {stride size outputMask active offset inputMask : ℕ}
    (hs : 0 < stride) (hb : 0 < size) (ho : outputMask < 2^stride) (ha : active < 2^stride)
    (hi : inputMask < 2^stride) (switches : List Switch) (finishes : List FieldOp)
    (hroute : ∀ op ∈ switches, op.mask < 2^stride)
    (hfinish : ∀ op ∈ finishes, op.mask + (op.mask <<< op.dest) < 2^stride)
    (fuel : ℕ) (rows : List ℕ) (hrows : rows.length ≤ fuel) :
    groupedBatchRows size offset inputMask
      (preparedBatch stride size outputMask active switches finishes) fuel rows =
      rows.map (fun x => runFields finishes (route switches ((x >>> offset) &&& inputMask) &&& active)
        &&& outputMask) := by
  induction fuel generalizing rows with
  | zero => cases rows <;> simp_all [groupedBatchRows]
  | succ fuel ih =>
    cases rows with
    | nil => rfl
    | cons hd tail =>
      rw [groupedBatchRows,
        collectBatch_eq hs ho ha hi switches finishes hroute hfinish _ (List.length_take_le _ _)]
      · have hdrop : ((hd :: tail).drop size).length ≤ fuel := by
          simp only [List.length_drop, List.length_cons] at hrows ⊢
          omega
        rw [ih _ hdrop, ←List.map_append, List.take_append_drop]
      · simp

#print axioms groupedBatchRows_eq


end MertensGather

