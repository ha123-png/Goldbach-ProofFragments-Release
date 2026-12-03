import SieveRoot

namespace MertensPhysicalPages

open MertensHighBitmap MertensLmoPage MertensBucketBitmap MertensLmo

private theorem applyMaskListRoot_empty (w base root seed fuel first bits : Nat)
    (hFirst : root < 2 * first + 1) :
    applyMaskListRoot w base root (maskList w seed fuel first) bits = bits := by
  induction fuel generalizing first with
  | zero => rfl
  | succ fuel ih =>
    rw [maskList]
    split
    · rw [forceNat_eq, applyMaskListRoot, ite_eq_left hFirst]
    · exact ih (first + 1) (by omega)

theorem applyMaskListRoot_eq (w base root seed fuel first bits : Nat) :
    applyMaskListRoot w base root (maskList w seed fuel first) bits =
      applyMaskList w base (maskList w seed (min fuel ((root + 1) / 2 - first)) first) bits := by
  induction fuel generalizing first bits with
  | zero => simp only [Nat.zero_min, maskList, applyMaskListRoot, applyMaskList]
  | succ fuel ih =>
    by_cases hFirst : first < (root + 1) / 2
    · have hLen : min (fuel + 1) ((root + 1) / 2 - first) =
          min fuel ((root + 1) / 2 - (first + 1)) + 1 := by omega
      have hDivisor : ¬ root < 2 * first + 1 := by omega
      rw [hLen]
      simp only [maskList, forceNat_eq]
      split
      · rw [applyMaskListRoot, applyMaskList, ite_eq_right hDivisor, forceNat_eq, forceNat_eq]
        exact ih ..
      · exact ih ..
    · have hLen : min (fuel + 1) ((root + 1) / 2 - first) = 0 := by omega
      rw [hLen, maskList, applyMaskList]
      exact applyMaskListRoot_empty w base root seed (fuel + 1) first bits (by omega)

private theorem cap_sqrt_le : cap.sqrt ≤ 10000 := by decide +kernel

private theorem pageSieveRoot_le (w base : Nat) : pageSieveRoot w base ≤ 10000 :=
  (Nat.sqrt_le_sqrt (Nat.min_le_left cap (2 * (base + w)))).trans cap_sqrt_le

private theorem clipPage_bit (w base low high bits i : Nat) :
    (clipPage w base low high bits).testBit i = true ↔
      bits.testBit i = true ∧ low ≤ 2 * (base + i) + 1 ∧ 2 * (base + i) + 1 ≤ high ∧ i < w := by
  have hBits : lowBits w = 2 ^ w - 1 := by simp [lowBits, Nat.shiftLeft_eq]
  simp only [clipPage_eq, Nat.testBit_and, Bool.and_eq_true, clipOdd_bit, hBits,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  tauto

private theorem rawMarks_prime {w base t i : Nat}
    (ht0 : 1 ≤ t) (ht1 : t ≤ 5000) (htRoot : (pageSieveRoot w base + 1) / 2 ≤ t)
    (hi : i < w) (hLow : 10001 ≤ 2 * (base + i) + 1) (hHigh : 2 * (base + i) + 1 ≤ cap) :
    (rawMarks w base t).testBit i = true ↔ Nat.Prime (2 * (base + i) + 1) := by
  let n := 2 * (base + i) + 1
  have hSeed (j : Nat) (hj : j < t) :
      (primeSeed 10000).testBit j = true ↔ Nat.Prime (2 * j + 1) :=
    primeSeed_test (by omega)
  have hStart : (lowBits w).testBit i = true := by
    simp [lowBits, Nat.shiftLeft_eq, hi]
  rw [rawMarks, seededMarks_bit _ _ _ _ _ _ _ hi le_rfl, hStart]
  simp only [eq_self, true_and]
  change (∀ j, 1 ≤ j → j < 1 + (t - 1) → (primeSeed 10000).testBit j = true →
    ¬(2 * j + 1) ∣ n) ↔ n.Prime
  have hLowN : 10001 ≤ n := hLow
  have hHighN : n ≤ cap := hHigh
  constructor
  · intro hMarks
    by_contra hNotPrime
    let q := n.minFac
    have hqPrime : q.Prime := Nat.minFac_prime (by omega)
    have hqDiv : q ∣ n := Nat.minFac_dvd n
    have hqNotTwo : q ≠ 2 := by
      intro hq
      rw [hq] at hqDiv
      obtain ⟨m, hm⟩ := hqDiv
      dsimp only [n] at hm
      omega
    obtain ⟨j, hj⟩ := hqPrime.odd_of_ne_two hqNotTwo
    have hPage : n ≤ 2 * (base + w) := by dsimp only [n]; omega
    have hSqrt : n.sqrt ≤ pageSieveRoot w base := Nat.sqrt_le_sqrt (le_min hHighN hPage)
    have hqSqrt : q ≤ n.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hNotPrime)
    have hqRoot := hqSqrt.trans hSqrt
    have hqLarge := hqPrime.two_le
    have hjBound : j < t := by omega
    have hjPrime : Nat.Prime (2 * j + 1) := by simpa only [hj] using hqPrime
    exact hMarks j (by omega) (by omega) ((hSeed j hjBound).mpr hjPrime) (by simpa only [hj] using hqDiv)
  · intro hPrime j _ hj hFlag hDiv
    have hjBound : j < t := by omega
    have hjPrime := (hSeed j hjBound).mp hFlag
    have hEqual := (Nat.prime_dvd_prime_iff_eq hjPrime hPrime).mp hDiv
    omega

private theorem final_stage_root_eq (w base first : Nat) (hf : 1 ≤ first) (hStop : first ≤ 5000) :
    clipPage w base 10001 cap (applyMaskListRoot w base (pageSieveRoot w base)
      (maskList w (primeSeed 10000) (5000 - first) first) (rawMarks w base first)) =
    clipPage w base 10001 cap (finishPrimes w base (primeSeed 10000)
      (applyMaskList w base (maskList w (primeSeed 10000) (5000 - first) first) (rawMarks w base first))) := by
  let t := max first ((pageSieveRoot w base + 1) / 2)
  have hRoot := pageSieveRoot_le w base
  have ht0 : 1 ≤ t := hf.trans (Nat.le_max_left _ _)
  have ht1 : t ≤ 5000 := by dsimp only [t]; omega
  have htRoot : (pageSieveRoot w base + 1) / 2 ≤ t := Nat.le_max_right _ _
  have hLen : min (5000 - first) ((pageSieveRoot w base + 1) / 2 - first) = t - first := by
    dsimp only [t]
    omega
  rw [applyMaskListRoot_eq, hLen, applyMaskList_eq, applyMaskList_eq,
    advance hf (Nat.le_max_left _ _ : first ≤ t), advance hf hStop]
  change clipPage w base 10001 cap (rawMarks w base t) =
    clipPage w base 10001 cap (primePage w base (primeSeed 10000) 10000 1 (lowBits w))
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [clipPage_bit, clipPage_bit]
  by_cases hRange : 10001 ≤ 2 * (base + i) + 1 ∧ 2 * (base + i) + 1 ≤ cap ∧ i < w
  · obtain ⟨hLow, hHigh, hi⟩ := hRange
    have hSqrt : (2 * (base + i) + 1).sqrt ≤ 10000 :=
      (Nat.sqrt_le_sqrt hHigh).trans cap_sqrt_le
    have hOriginal := primePage_test (seed := primeSeed 10000) hi le_rfl
      (by decide : 1 ≤ (10000 + 1) / 2) hSqrt
      (fun _ hj => primeSeed_test hj)
    simp only [Nat.sub_self, seededMarks] at hOriginal
    rw [rawMarks_prime ht0 ht1 htRoot hi hLow hHigh, hOriginal]
  · tauto

private theorem applyStagesRoot_eq_of_ordered (w base : Nat) (ps : List Nat) (first : Nat)
    (hf : 1 ≤ first) (hOrd : orderedSplits first ps) :
    applyStagesRoot w base (buildSieveStages w (primeSeed 10000) ps first) (rawMarks w base first) =
    applyStages w base (primeSeed 10000) (buildSieveStages w (primeSeed 10000) ps first)
      (rawMarks w base first) := by
  induction ps generalizing first with
  | nil =>
    simp only [buildSieveStages, applyStagesRoot, applyStages, forceNat_eq]
    rw [final_stage_root_eq w base first hf hOrd]
  | cons p ps ih =>
    obtain ⟨hp, hTail⟩ := hOrd
    have hNext := ih (p / 2) (hf.trans hp) hTail
    rw [buildSieveStages]
    cases hList : buildSieveStages w (primeSeed 10000) ps (p / 2) with
    | nil => exact False.elim (stages_nonempty w (primeSeed 10000) (p / 2) ps hList)
    | cons ms ss =>
      rw [hList] at hNext
      rw [applyStagesRoot, applyStages]
      simp only [forceNat_eq, applyMaskList_eq]
      rw [advance hf hp, hNext]

theorem applyStagesRoot_eq (w base : Nat) :
    applyStagesRoot w base (buildSieveStages w (primeSeed 10000) factors 1) (lowBits w) =
    applyStages w base (primeSeed 10000) (buildSieveStages w (primeSeed 10000) factors 1) (lowBits w) := by
  simpa only [rawMarks, Nat.sub_self, seededMarks] using
    applyStagesRoot_eq_of_ordered w base factors 1 le_rfl factors_ordered

theorem sieveRowsRoot_eq (w base : Nat) : sieveRowsRoot w base = sieveRows w base := by
  simp only [sieveRowsRoot, sieveRows, forceNat_eq, applyStagesRoot_eq]

end MertensPhysicalPages

#print axioms MertensPhysicalPages.applyMaskListRoot_eq
#print axioms MertensPhysicalPages.applyStagesRoot_eq
#print axioms MertensPhysicalPages.sieveRowsRoot_eq
