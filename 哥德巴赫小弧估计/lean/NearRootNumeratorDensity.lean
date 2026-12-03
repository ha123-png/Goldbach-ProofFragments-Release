import FejerPacketCells
import NearRootFejerSeparation
import NearRootRationalModel

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem same_denominator_mod_one_gap {a b q : ℕ} (hq : 0 < q)
    (ha : a < q) (hb : b < q) (hab : a ≠ b) (z : ℤ) :
    1 / (q : ℝ) ≤ |(a : ℝ) / q - (b : ℝ) / q - (z : ℝ)| := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hNe : (a : ℤ) - (b : ℤ) - z * (q : ℤ) ≠ 0 := by
    intro he
    have hDvd : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
      ⟨z, (sub_eq_zero.mp he).trans (mul_comm _ _)⟩
    have hSmall : |(a : ℤ) - (b : ℤ)| < (q : ℤ) := by
      apply abs_lt.mpr
      omega
    have hZero := Int.eq_zero_of_abs_lt_dvd hDvd hSmall
    omega
  have hInt : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ) - (z : ℝ) * (q : ℝ)| := by
    exact_mod_cast Int.one_le_abs hNe
  have hScale : (a : ℝ) - (b : ℝ) - (z : ℝ) * (q : ℝ) =
      ((a : ℝ) / q - (b : ℝ) / q - (z : ℝ)) * (q : ℝ) := by
    field_simp [hqR.ne']
  rw [hScale, abs_mul, abs_of_pos hqR] at hInt
  exact (div_le_iff₀ hqR).mpr hInt

/-- At a common displacement, distinct numerators with a near-root
denominator occupy distinct cells of the mesh covering the half-height packet. -/
theorem eventually_nearRoot_selectedNumerator_card :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) (β : ℝ) (A : Finset ℕ),
      0 < q → (q : ℝ) ≤ Real.sqrt n →
      (∀ a ∈ A, a < q ∧ (a : ℝ) / q + β ∈ halfPacketWindow (ImprovedPacketTail.length n)) →
      (A.card : ℝ) ≤ 4 * (n : ℝ)^(39 / 100 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_packetFejerMesh_scale,
    eventually_relaxedHalfPacket_measure_le] with n hn hScale hVol
  intro q β A hq hqHi hA
  classical
  let M := packetFejerMesh n
  let t (a : ℕ) : ℝ := (a : ℝ) / q + β
  let D := t '' (A : Set ℕ)
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (packetFejerMesh_pos n)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqM : (q : ℝ) < M := by
    apply hqHi.trans_lt
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)).trans_lt (rpow_lt_packetFejerMesh n)
  have hSub : D ⊆ halfPacketWindow (ImprovedPacketTail.length n) := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hA a ha).2
  obtain ⟨J, _, hCover, _, hCount⟩ := exists_fejer_packet_cells_of_scale
    (ImprovedPacketTail.length n) M (packetFejerMesh_pos n) hScale.1 D
    (fun u hu => ⟨(hSub hu).1.1.le, (hSub hu).1.2⟩) (fun u hu => (hSub hu).2)
  have hCover' (a : {a // a ∈ A}) := hCover (t a.val) ⟨a.val, a.property, rfl⟩
  choose j hj z hz using hCover'
  let assign (a : {a // a ∈ A}) : {j // j ∈ J} := ⟨j a, hj a⟩
  have hInjective : Function.Injective assign := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hEqual : j a = j b := congrArg Subtype.val hab
    have hTri := abs_sub_le (t a.val - ((j a : ℝ) / M + (z a : ℝ))) 0
      (t b.val - ((j b : ℝ) / M + (z b : ℝ)))
    rw [sub_zero, zero_sub, abs_neg] at hTri
    have hError : |(a.val : ℝ) / q - (b.val : ℝ) / q - ((z a - z b : ℤ) : ℝ)| ≤ 1 / (M : ℝ) := by
      have he : (a.val : ℝ) / q - (b.val : ℝ) / q - ((z a - z b : ℤ) : ℝ) =
          (t a.val - ((j a : ℝ) / M + (z a : ℝ))) - (t b.val - ((j b : ℝ) / M + (z b : ℝ))) := by
        rw [hEqual, Int.cast_sub]
        dsimp only [t]
        ring
      rw [he]
      exact hTri.trans ((add_le_add (hz a) (hz b)).trans_eq (by ring))
    have hGap := same_denominator_mod_one_gap hq (hA a.val a.property).1 (hA b.val b.property).1
      hne (z a - z b)
    exact (not_lt_of_ge (hGap.trans hError)) (one_div_lt_one_div_of_lt hqR hqM)
  have hCard : A.card ≤ J.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective assign hInjective
  have hJ : (J.card : ℝ) ≤ 2 * volume.real (relaxedHalfPacketWindow (ImprovedPacketTail.length n) 1) * M :=
    (div_le_iff₀ hM).mp hCount
  calc
    _ ≤ (J.card : ℝ) := by exact_mod_cast hCard
    _ ≤ 2 * (n : ℝ)^(-(3 / 25) : ℝ) * (M : ℝ) :=
      hJ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVol (by norm_num)) hM.le)
    _ ≤ 2 * (n : ℝ)^(-(3 / 25) : ℝ) * (2 * (n : ℝ)^(51 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hScale.2.2 (by positivity)
    _ = _ := by
      rw [mul_comm (2 : ℝ) ((n : ℝ)^(-(3 / 25) : ℝ)), mul_assoc, ← mul_assoc (2 : ℝ) 2,
        ← mul_assoc, mul_comm _ ((2 : ℝ) * 2), mul_assoc, ← Real.rpow_add hn₀]
      norm_num

/-- The same bound divided by the number of possible reduced numerators. -/
theorem eventually_nearRoot_selectedNumerator_density :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) (β : ℝ) (A : Finset ℕ),
      0 < q → Real.sqrt n / (1 + Real.log n)^8 ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt n →
      (∀ a ∈ A, a < q ∧ (a : ℝ) / q + β ∈ halfPacketWindow (ImprovedPacketTail.length n)) →
      (A.card : ℝ) / (q.totient : ℝ) ≤ (n : ℝ)^(-(2 / 25) : ℝ) := by
  obtain ⟨K, _, hTau⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (ε := 1 / 200) (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hTauGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp hNat).eventually_ge_atTop K
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp hNat).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nearRoot_selectedNumerator_card,
    hTauGrow, hGrow, eventually_logScale_le_rpow (ε := 1 / 800) (a := 1) (by norm_num) (by norm_num)]
    with n hn hAcard hK hLarge hLog
  intro q β A hq hLo hHi hA
  let x : ℝ := n
  let L : ℝ := 1 + Real.log n
  have hx₁ : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hL : 0 < L := by positivity
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hqN : (q : ℝ) ≤ x := hHi.trans (by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hTauBound : (q.divisors.card : ℝ) ≤ x^(1 / 100 : ℝ) := calc
    _ ≤ K * (q : ℝ)^(1 / 200 : ℝ) := hTau q hq.ne'
    _ ≤ x^(1 / 200 : ℝ) * x^(1 / 200 : ℝ) :=
      mul_le_mul hK (Real.rpow_le_rpow hqR.le hqN (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hLPow : L^8 ≤ x^(1 / 100 : ℝ) := calc
    _ ≤ (x^(1 / 800 : ℝ))^8 :=
      pow_le_pow_left₀ hL.le (by simpa only [one_mul] using hLog) 8
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hPhiInv : 1 / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
    apply (div_le_div_iff₀ hφ hqR).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast le_totient_mul_divisorCard hq
  have hQInv : 1 / (q : ℝ) ≤ L^8 / Real.sqrt n := calc
    _ ≤ 1 / (Real.sqrt n / L^8) := one_div_le_one_div_of_le (by positivity) hLo
    _ = _ := one_div_div _ _
  have hPhiBound : 1 / (q.totient : ℝ) ≤ (x^(1 / 100 : ℝ))^2 / Real.sqrt n := calc
    _ ≤ (q.divisors.card : ℝ) * (L^8 / Real.sqrt n) :=
      hPhiInv.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hQInv (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [pow_two, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul hTauBound hLPow (by positivity) (by positivity))
        (Real.sqrt_nonneg _)
  calc
    _ ≤ (4 * x^(39 / 100 : ℝ)) * ((x^(1 / 100 : ℝ))^2 / Real.sqrt n) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (hAcard q β A hq hHi hA) hPhiBound (by positivity) (by positivity)
    _ ≤ (x^(1 / 100 : ℝ) * x^(39 / 100 : ℝ)) * ((x^(1 / 100 : ℝ))^2 / Real.sqrt n) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge (by positivity)) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, pow_two, ← Real.rpow_add hx, ← Real.rpow_add hx,
        ← mul_div_assoc, ← Real.rpow_add hx, ← Real.rpow_sub hx]
      norm_num [x]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_nearRoot_selectedNumerator_card
#print axioms Goldbach.PrivateResearch.eventually_nearRoot_selectedNumerator_density
