import StaticLongConductorBudget

open Filter Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- An odd factor of the cofactor gives cancellation inside each primitive
fiber. The Euler factor is that of the actual row denominator. -/
theorem primitiveFiberSelectionRatio_le_of_odd_cofactor {n q s u r : ℕ}
    [NeZero q] [NeZero s] (hs : s ∣ q) (hu : 0 < u) (hr : 2^48 ≤ r)
    (hrn : r ≤ n) (hOdd : r.Coprime 2) (hDiv : q/s = u*r)
    (D : Set ℝ) (hD : ∀ t ∈ D, (length n : ℝ)/2-2 < packet (length n) t)
    (β : ℝ) (b : (ZMod s)ˣ) :
    primitiveFiberSelectionRatio hs D β b ≤
      24 * Real.exp 1 * ((q : ℝ)/q.totient) * (r : ℝ)^(-(1/12000) : ℝ) := by
  classical
  let d := q/s
  let U := univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b)
  let A := univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b ∧
      ((a : ZMod q).val : ℝ)/q+β ∈ D)
  have hU : 0 < (U.card : ℝ) := by
    obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective hs b
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hSize : (U.card : ℝ) * (s.totient : ℝ) = (q.totient : ℝ) := by
    exact_mod_cast primitiveUnitFiber_card_mul_totient hs b
  have hDSize : (d : ℝ) * (s : ℝ) = (q : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_cancel' hs
  have hFiber : (d : ℝ) ≤ ((q : ℝ)/q.totient) * U.card := by
    apply (mul_le_mul_iff_of_pos_right hsR).mp
    calc
      _ = (q : ℝ) := hDSize
      _ = ((q : ℝ)/q.totient) * ((U.card : ℝ) * (s.totient : ℝ)) := by
        rw [hSize, div_mul_cancel₀ _ hφ.ne']
      _ ≤ ((q : ℝ)/q.totient) * ((U.card : ℝ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.totient_le s)) (by positivity)) (by positivity)
      _ = _ := by ring
  let w (t : ℝ) : ℝ := if t ∈ D then 1 else 0
  have hw (t : ℝ) : w t ≤ 1 := by dsimp only [w]; split <;> norm_num
  have hLow (t : ℝ) (ht : packet (length n) t ≤ (length n : ℝ)/2-2) : w t ≤ 0 := by
    simp only [w, ite_eq_right (fun h => (not_lt_of_ge ht) (hD t h)), le_refl]
  let γ := ((b : ZMod s).val : ℝ) / q + β
  let C := 24 * Real.exp 1 * (r : ℝ)^(-(1/12000) : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hGrid := shifted_packet_grid_count_le_of_odd_factor hu hr hrn hOdd w hw hLow γ
  rw [← hDiv] at hGrid
  have hA : (A.card : ℝ) ≤ (d : ℝ)*C := by
    refine (Nat.cast_le.mpr (primitiveUnitFiber_filter_card_le_grid hs b β (· ∈ D))).trans ?_
    simp only [add_assoc]
    simpa only [w,← sum_filter,sum_const,nsmul_eq_mul,mul_one,one_mul,γ,C,d,mul_assoc,mul_left_comm,mul_comm]
      using hGrid
  change (A.card : ℝ)/(U.card : ℝ) ≤ _
  apply (div_le_iff₀ hU).mpr
  calc
    _ ≤ (d : ℝ)*C := hA
    _ ≤ (((q : ℝ)/q.totient)*U.card)*C := mul_le_mul_of_nonneg_right hFiber hC
    _ = _ := by dsimp only [C]; ring

/-- This estimate uses the number of divisors of the actual modulus twice,
once in conductor inversion and once in summing the retained conductors. -/
theorem staticShortConductorWeight_le_of_fiber_budget {m q : ℕ} [NeZero q]
    (S : Finset ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hFiber : ∀ s : ℕ, (hs : s ∣ q) → (s : ℝ) ≤ (m : ℝ)^(1/2 : ℝ) →
      ∀ [NeZero s] (b : (ZMod s)ˣ), primitiveFiberSelectionRatio hs
        (staticNumeratorPointSet q S) 0 b ≤ η) (a : ℕ) :
    |staticLongShortConductorWeight m q S a| ≤ (q.divisors.card : ℝ)^2 * η := by
  classical
  let D := staticNumeratorPointSet q S
  let C := q.divisors.filter (fun c : ℕ => 1 < c ∧ (c : ℝ) ≤ (m : ℝ)^(1/2 : ℝ))
  let τ := (q.divisors.card : ℝ)
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hCount : (C.card : ℝ) ≤ τ := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  by_cases ha : a.Coprime q
  · have hOne (c : {c // c ∈ C}) :
        |primitiveConductorSelectionWeight c.val
          (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) D 0
          (ZMod.unitOfCoprime a ha)| ≤ τ*η := by
      have hcq := Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1
      have hcBound := (mem_filter.mp c.property).2.2
      have hDivCard : (c.val.divisors.card : ℝ) ≤ τ := by
        apply Nat.cast_le.mpr
        apply card_le_card
        intro s hs
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hs).trans hcq, NeZero.ne q⟩
      unfold primitiveConductorSelectionWeight
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _s ∈ c.val.divisors.attach, η := by
          apply sum_le_sum
          intro s _
          let : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
          have hsc := Nat.dvd_of_mem_divisors s.property
          have hs := hsc.trans hcq
          have hLower := Nat.le_of_dvd (Nat.pos_of_mem_divisors (mem_filter.mp c.property).1) hsc
          have hb := hFiber s.val hs ((Nat.cast_le.mpr hLower).trans hcBound) (ZMod.unitsMap hs (ZMod.unitOfCoprime a ha))
          have hμ : |(μ (c.val / s.val) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c.val / s.val)
          change |(μ (c.val / s.val) : ℝ) *
            primitiveFiberSelectionRatio hs D 0 (ZMod.unitsMap hs (ZMod.unitOfCoprime a ha))| ≤ η
          rw [abs_mul, abs_of_nonneg (primitiveFiberSelectionRatio_nonneg _ _ _ _)]
          exact (mul_le_mul hμ hb (primitiveFiberSelectionRatio_nonneg _ _ _ _) zero_le_one).trans_eq (one_mul _)
        _ = (c.val.divisors.card : ℝ)*η := by rw [sum_const,card_attach,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hDivCard hη
    simp only [staticLongShortConductorWeight, dite_eq_left (NeZero.pos q), dite_eq_left ha,
      primitiveShortConductorMean]
    change |(∑ c ∈ C.attach, primitiveExactConductorMean c.val
      (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) (primitiveUnitSelection D 0)
        (ZMod.unitOfCoprime a ha)).re| ≤ _
    simp_rw [← ofReal_primitiveConductorSelectionWeight_eq]
    rw [← Complex.ofReal_sum,Complex.ofReal_re]
    calc
      _ ≤ ∑ c ∈ C.attach, |primitiveConductorSelectionWeight c.val
          (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) D 0 (ZMod.unitOfCoprime a ha)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ C.attach, τ*η := sum_le_sum fun c _ => hOne c
      _ = (C.card : ℝ)*(τ*η) := by rw [sum_const,card_attach,nsmul_eq_mul]
      _ ≤ τ*(τ*η) := mul_le_mul_of_nonneg_right hCount (mul_nonneg hτ hη)
      _ = _ := by dsimp only [τ]; ring
  · simp only [staticLongShortConductorWeight,dite_eq_left (NeZero.pos q),dite_eq_right ha,abs_zero]
    positivity

/-- At a row with bounded two-part, every fiber below q/(B R) has an odd
factor at least R. Here the square in the parameter merely encodes the
integer cutoff in the existing square-root projection. -/
theorem staticShortConductorWeight_le_of_bounded_two_part {n q B R : ℕ} [NeZero q]
    (hqn : q ≤ n) (hB : 0 < B) (hR : 2^48 ≤ R)
    (hTwo : ∀ k : ℕ, 2^k ∣ q → 2^k ≤ B)
    (S : Finset ℕ) (hS : ∀ a ∈ S, (length n : ℝ)/2-2 < packet (length n) ((a : ℝ)/q))
    (a : ℕ) :
    |staticLongShortConductorWeight ((q/(B*R))^2) q S a| ≤
      (q.divisors.card : ℝ)^2 * (24 * Real.exp 1 * ((q : ℝ)/q.totient) *
        (R : ℝ)^(-(1/12000) : ℝ)) := by
  have hR0 : 0 < R := by omega
  have hRoot (H : ℕ) : (↑(H^2 : ℕ) : ℝ)^(1/2 : ℝ) = H := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) H)]
    norm_num
  apply staticShortConductorWeight_le_of_fiber_budget S (by positivity)
  intro s hs hCut hs₀ b
  rw [hRoot] at hCut
  have hsK : s ≤ q/(B*R) := by exact_mod_cast hCut
  have hSize : B*R ≤ q/s := by
    apply (Nat.le_div_iff_mul_le (NeZero.pos s)).mpr
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le (Nat.mul_pos hB hR0)).mp hsK
  have hdPos : 0 < q/s := lt_of_lt_of_le (Nat.mul_pos hB hR0) hSize
  obtain ⟨k,r,hrOdd,he⟩ := Nat.exists_eq_two_pow_mul_odd hdPos.ne'
  have hdq : q/s ∣ q := Nat.div_dvd_of_dvd hs
  have hkq : 2^k ∣ q := dvd_trans (Dvd.intro r he.symm) hdq
  have hRr : R ≤ r := by
    apply Nat.le_of_mul_le_mul_left (Nat.le_trans (he ▸ hSize) (Nat.mul_le_mul_right r (hTwo k hkq))) hB
  have hrn : r ≤ n :=
    ((Nat.le_of_dvd hdPos (by rw [he]; exact dvd_mul_left r _)).trans
      (Nat.le_of_dvd (NeZero.pos q) hdq)).trans hqn
  have hD (t : ℝ) (ht : t ∈ staticNumeratorPointSet q S) :
      (length n : ℝ)/2-2 < packet (length n) t := by
    obtain ⟨z,hz,rfl⟩ := ht
    exact hS z hz
  have hRatio := primitiveFiberSelectionRatio_le_of_odd_cofactor hs (by positivity : 0 < 2^k)
    (hR.trans hRr) hrn (Nat.coprime_two_right.mpr hrOdd) he _ hD 0 b
  exact hRatio.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hR0) (Nat.cast_le.mpr hRr) (by norm_num)) (by positivity))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.primitiveFiberSelectionRatio_le_of_odd_cofactor
#print axioms Goldbach.PrivateResearch.staticShortConductorWeight_le_of_fiber_budget
#print axioms Goldbach.PrivateResearch.staticShortConductorWeight_le_of_bounded_two_part
