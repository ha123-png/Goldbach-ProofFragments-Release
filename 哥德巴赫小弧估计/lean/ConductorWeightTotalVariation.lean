import StaticLongConductorBudget

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

/-- Pulling a finite-fiber average back to its domain contracts the sum of norms. -/
theorem sum_norm_finiteFiberMean_le {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (V : α → ℂ) :
    (∑ a : α, ‖finiteFiberMean f V (f a)‖) ≤ ∑ a : α, ‖V a‖ := by
  classical
  have hOne (a : α) : finiteFiberMean f (fun _ => (1 : ℝ)) (f a) = 1 := by
    have hp : 0 < (univ.filter (fun b => f b = f a)).card :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hc : ((univ.filter (fun b => f b = f a)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hp.ne'
    simp [finiteFiberMean, nsmul_eq_mul, hc]
  calc
    _ ≤ ∑ a : α, finiteFiberMean f (fun b => ‖V b‖) (f a) := by
      apply sum_le_sum
      intro a _
      simp only [finiteFiberMean, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
    _ = _ := by
      simpa only [mul_one, hOne] using
        sum_finiteFiberMean_mul_eq f (fun b => ‖V b‖) (fun _ => (1 : ℝ))

theorem sum_norm_primitiveExactConductorMean_le {q : ℕ} [NeZero q]
    (c : ℕ) (hc : c ∣ q) (V : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖primitiveExactConductorMean c hc V a‖) ≤
      (c.divisors.card : ℝ) * ∑ a : (ZMod q)ˣ, ‖V a‖ := by
  classical
  let F (s : {s // s ∈ c.divisors}) (a : (ZMod q)ˣ) : ℂ :=
    letI : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
    let hs := (Nat.dvd_of_mem_divisors s.property).trans hc
    (μ (c / s.val) : ℂ) * finiteFiberMean (ZMod.unitsMap hs) V (ZMod.unitsMap hs a)
  change (∑ a : (ZMod q)ˣ, ‖∑ s ∈ c.divisors.attach, F s a‖) ≤ _
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, ∑ s ∈ c.divisors.attach, ‖F s a‖ :=
      sum_le_sum fun a _ => norm_sum_le _ _
    _ = ∑ s ∈ c.divisors.attach, ∑ a : (ZMod q)ˣ, ‖F s a‖ := sum_comm
    _ ≤ ∑ _s ∈ c.divisors.attach, ∑ a : (ZMod q)ˣ, ‖V a‖ := by
      apply sum_le_sum
      intro s _
      let _ : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
      let hs := (Nat.dvd_of_mem_divisors s.property).trans hc
      have hμ : ‖(μ (c / s.val) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c / s.val)
      calc
        _ ≤ ∑ a : (ZMod q)ˣ, ‖finiteFiberMean (ZMod.unitsMap hs) V (ZMod.unitsMap hs a)‖ := by
          apply sum_le_sum
          intro a _
          dsimp only [F, hs]
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans_eq (one_mul _)
        _ ≤ _ := sum_norm_finiteFiberMean_le (ZMod.unitsMap hs) V
    _ = _ := by rw [sum_const, card_attach, nsmul_eq_mul]

theorem sum_norm_primitiveShortConductorMean_le {q : ℕ} [NeZero q]
    (R : ℝ) (V : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖primitiveShortConductorMean R V a‖) ≤
      (q.divisors.card : ℝ)^2 * ∑ a : (ZMod q)ˣ, ‖V a‖ := by
  classical
  let B := q.divisors.filter (fun c : ℕ => 1 < c ∧ (c : ℝ) ≤ R)
  let F (c : {c // c ∈ B}) :=
    primitiveExactConductorMean c.val (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) V
  change (∑ a : (ZMod q)ˣ, ‖∑ c ∈ B.attach, F c a‖) ≤ _
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, ∑ c ∈ B.attach, ‖F c a‖ :=
      sum_le_sum fun a _ => norm_sum_le _ _
    _ = ∑ c ∈ B.attach, ∑ a : (ZMod q)ˣ, ‖F c a‖ := sum_comm
    _ ≤ ∑ _c ∈ B.attach, (q.divisors.card : ℝ) * ∑ a : (ZMod q)ˣ, ‖V a‖ := by
      apply sum_le_sum
      intro c _
      have hd := Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1
      exact (sum_norm_primitiveExactConductorMean_le c.val hd V).trans
        (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hd)))
          (sum_nonneg (fun a _ => norm_nonneg (V a))))
    _ ≤ _ := by
      rw [sum_const, card_attach, nsmul_eq_mul, pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
        (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun a _ => norm_nonneg (V a))))

private theorem reducedNumeratorSum_eq_unitSum {q : ℕ} [NeZero q] {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) :
    (∑ a ∈ reducedNumerators q, f a) = ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  classical
  let e : (ZMod q)ˣ ≃ {a // a ∈ reducedNumerators q} :=
    { toFun a := ⟨(a : ZMod q).val, mem_filter.mpr
        ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime a⟩⟩
      invFun a := ZMod.unitOfCoprime a.val (mem_filter.mp a.property).2
      left_inv a := Units.ext (by
        change ((ZMod.unitOfCoprime (n := q) (a : ZMod q).val _ : (ZMod q)ˣ) : ZMod q) = a
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val])
      right_inv a := Subtype.ext (by
        change ((ZMod.unitOfCoprime (n := q) a.val _ : (ZMod q)ˣ) : ZMod q).val = a.val
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp a.property).1)]) }
  rw [Finset.sum_subtype _ (fun _ => Iff.rfl)]
  exact (Equiv.sum_comp e (fun a : {a // a ∈ reducedNumerators q} => f a.val)).symm

theorem sum_abs_staticLongShortConductorWeight_le {n q : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, |staticLongShortConductorWeight n q S a|) ≤
      (q.divisors.card : ℝ)^2 * S.card := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let V := primitiveUnitSelection (q := q) (staticNumeratorPointSet q S) 0
  let R : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  have hSelection : (∑ a : (ZMod q)ˣ, ‖V a‖) = (S.card : ℝ) := by
    simp_rw [V, primitiveUnitSelection_staticNumeratorPointSet, apply_ite norm, norm_one, norm_zero]
    rw [← reducedNumeratorSum_eq_unitSum (fun a => if a ∈ S then (1 : ℝ) else 0), ← sum_filter]
    have hFilter : (reducedNumerators q).filter (fun a => a ∈ S) = S := by
      ext a
      simp only [mem_filter]
      exact ⟨And.right, fun ha => ⟨hS ha, ha⟩⟩
    simp only [hFilter, sum_const, nsmul_eq_mul, mul_one]
  rw [reducedNumeratorSum_eq_unitSum]
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, ‖primitiveShortConductorMean R V a‖ := by
      apply sum_le_sum
      intro a _
      have hc := ZMod.val_coe_unit_coprime a
      have he : ZMod.unitOfCoprime (a : ZMod q).val hc = a := Units.ext (by simp)
      simpa only [staticLongShortConductorWeight, dite_eq_left hq, dite_eq_left hc, he, R, V]
        using Complex.abs_re_le_norm (primitiveShortConductorMean R V a)
    _ ≤ _ := by
      rw [← hSelection]
      exact sum_norm_primitiveShortConductorMean_le R V

/-- The full high-conductor selection weight has controlled total variation. -/
theorem sum_abs_staticLongHighConductorWeight_le {n q : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, |staticLongHighConductorWeight n q S a|) ≤
      (2 + (q.divisors.card : ℝ)^2) * S.card := by
  classical
  let s (a : ℕ) : ℝ := if a ∈ S then 1 else 0
  let ρ := staticPrimitiveRatio q S
  have hρ : 0 ≤ ρ := by unfold ρ staticPrimitiveRatio; positivity
  have hMass : (∑ a ∈ reducedNumerators q, s a) = (S.card : ℝ) := by
    have hFilter : (reducedNumerators q).filter (fun a => a ∈ S) = S := by
      ext a
      simp only [mem_filter]
      exact ⟨And.right, fun ha => ⟨hS ha, ha⟩⟩
    simp only [s, ← sum_filter, hFilter, sum_const, nsmul_eq_mul, mul_one]
  have hMean : (∑ _a ∈ reducedNumerators q, ρ) = (S.card : ℝ) := by
    rw [sum_const, nsmul_eq_mul, reducedNumerators_card, mul_comm]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne')
  calc
    _ ≤ ∑ a ∈ reducedNumerators q, (s a + ρ + |staticLongShortConductorWeight n q S a|) := by
      apply sum_le_sum
      intro a _
      have hs : 0 ≤ s a := by unfold s; split <;> positivity
      unfold staticLongHighConductorWeight
      change |s a - ρ - staticLongShortConductorWeight n q S a| ≤ _
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      simpa only [abs_of_nonneg hs, abs_of_nonneg hρ] using abs_sub (s a) ρ
    _ ≤ _ := by
      simp only [sum_add_distrib, hMass, hMean, add_mul, two_mul]
      exact add_le_add le_rfl (sum_abs_staticLongShortConductorWeight_le hq S hS)

theorem abs_signedPrimitiveLag_staticLongHighConductorWeight_le {n q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) (h : ℤ) :
    |(signedPrimitiveLag (q := q) (reducedNumerators q)
      (staticLongHighConductorWeight n q S) h).re| ≤ (2 + (q.divisors.card : ℝ)^2) * S.card := by
  unfold signedPrimitiveLag
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simpa only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs] using sum_abs_staticLongHighConductorWeight_le (n := n) (NeZero.pos q) S hS

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_norm_finiteFiberMean_le
#print axioms Goldbach.PrivateResearch.sum_abs_staticLongHighConductorWeight_le
#print axioms Goldbach.PrivateResearch.abs_signedPrimitiveLag_staticLongHighConductorWeight_le
