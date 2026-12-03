import StaticFrozenPeakLayers
import FrozenPrimitiveConductorIdentification
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic

open Filter Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private theorem eventually_largeCofactor_fiberRatio_le :
    ∀ᶠ n : ℕ in atTop, ∀ (q s : ℕ) [NeZero q] [NeZero s] (hs : s ∣ q),
      q ≤ n → (n : ℝ) ^ (49 / 100 : ℝ) ≤ ((q / s : ℕ) : ℝ) →
      ∀ (D : Set ℝ), (∀ t ∈ D, (length n : ℝ) / 2 - 1 < packet (length n) t) →
      ∀ (β : ℝ) (b : (ZMod s)ˣ),
        primitiveFiberSelectionRatio hs D β b ≤ (n : ℝ) ^ (-(13 / 200) : ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_near_root_full_grid_density_le,
    eventually_divisorCard_le_ambient_rpow (κ := 1 / 100) (by norm_num)] with n hn hGrid hTau
  intro q s hq hs₀ hs hqn hLower D hD β b
  let d := q / s
  let U := univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b)
  let A := univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b ∧
    ((a : ZMod q).val : ℝ) / q + β ∈ D)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hdR : 0 < (d : ℝ) := (Real.rpow_pos_of_pos hnR _).trans_le hLower
  have hU : 0 < (U.card : ℝ) := by
    obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective hs b
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
  have hSize : (U.card : ℝ) * (s.totient : ℝ) = (q.totient : ℝ) := by
    exact_mod_cast primitiveUnitFiber_card_mul_totient hs b
  have hDSize : (d : ℝ) * (s : ℝ) = (q : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_cancel' hs
  have hRatio : (q : ℝ) / (q.totient : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
    apply le_trans _ (hTau q (NeZero.pos q) hqn)
    apply (div_le_iff₀ hφ).mpr
    rw [mul_comm]
    exact_mod_cast le_totient_mul_divisorCard (NeZero.pos q)
  have hFiber : (d : ℝ) / (U.card : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
    apply le_trans _ hRatio
    apply (div_le_iff₀ hU).mpr
    apply (mul_le_mul_iff_of_pos_right hsR).mp
    calc
      _ = (q : ℝ) := hDSize
      _ = ((q : ℝ) / q.totient) * ((U.card : ℝ) * (s.totient : ℝ)) := by
        rw [hSize, div_mul_cancel₀ _ hφ.ne']
      _ ≤ ((q : ℝ) / q.totient) * ((U.card : ℝ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.totient_le s)) (by positivity)) (by positivity)
      _ = _ := by ring
  let γ := ((b : ZMod s).val : ℝ) / q + β
  let f (t : ℝ) : ℝ := if t ∈ D then 1 else 0
  have hf (t : ℝ) : f t ≤ 1 := by dsimp [f]; split <;> norm_num
  have hLow (t : ℝ) (ht : packet (length n) t ≤ (length n : ℝ) / 2 - 2) : f t ≤ 0 := by
    have hNo : t ∉ D := fun h => by linarith only [hD t h, ht]
    simp [f, hNo]
  have hA : (A.card : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (-(3 / 40) : ℝ) := by
    refine (Nat.cast_le.mpr (primitiveUnitFiber_filter_card_le_grid hs b β (· ∈ D))).trans ?_
    simp only [add_assoc]
    have hg := (div_le_iff₀ hdR).mp (hGrid d hLower γ f hf hLow)
    rw [mul_comm ((n : ℝ) ^ (-(3 / 40) : ℝ))] at hg
    simpa only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, γ] using hg
  change (A.card : ℝ) / (U.card : ℝ) ≤ _
  calc
    _ ≤ ((d : ℝ) * (n : ℝ) ^ (-(3 / 40) : ℝ)) / (U.card : ℝ) :=
      div_le_div_of_nonneg_right hA hU.le
    _ = ((d : ℝ) / (U.card : ℝ)) * (n : ℝ) ^ (-(3 / 40) : ℝ) := by ring
    _ ≤ (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (-(3 / 40) : ℝ) :=
      mul_le_mul_of_nonneg_right hFiber (by positivity)
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num

noncomputable def staticNumeratorPointSet (q : ℕ) (S : Finset ℕ) : Set ℝ :=
  (fun a : ℕ => (a : ℝ) / q) '' (S : Set ℕ)

/-- The short nonprincipal multiplicative-conductor projection of a static
numerator selection, with cutoff sqrt n. -/
noncomputable def staticLongShortConductorWeight (n q : ℕ) (S : Finset ℕ) (a : ℕ) : ℝ :=
  if hq : 0 < q then
    if ha : a.Coprime q then
      letI : NeZero q := ⟨hq.ne'⟩
      (primitiveShortConductorMean ((n : ℝ) ^ (1 / 2 : ℝ))
        (primitiveUnitSelection (staticNumeratorPointSet q S) 0)
        (ZMod.unitOfCoprime a ha)).re
    else 0
  else 0

theorem primitiveUnitSelection_staticNumeratorPointSet {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) (S : Finset ℕ) :
    primitiveUnitSelection (staticNumeratorPointSet q S) 0 a =
      if (a : ZMod q).val ∈ S then 1 else 0 := by
  classical
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hh : ((a : ZMod q).val : ℝ) / q ∈ staticNumeratorPointSet q S ↔ (a : ZMod q).val ∈ S := by
    constructor
    · rintro ⟨b,hb,he⟩
      have h : (b : ℝ) = ((a : ZMod q).val : ℝ) := (div_left_inj₀ hq).mp he
      have hn : b = (a : ZMod q).val := by exact_mod_cast h
      exact hn ▸ hb
    · intro h
      exact ⟨(a : ZMod q).val,h,rfl⟩
  simp only [primitiveUnitSelection, add_zero, hh]

/-- Every short-conductor projection weight has a power saving uniformly in
the selected high-packet subfamily, including spectrum-dependent subsets. -/
theorem eventually_staticLongShortConductorWeight_abs_le :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) (S : Finset ℕ),
      (n : ℝ) ^ (99 / 100 : ℝ) ≤ (q : ℝ) → q ≤ n →
      (∀ a ∈ S, (length n : ℝ) / 2 - 1 < packet (length n) ((a : ℝ) / q)) →
      ∀ a : ℕ, |staticLongShortConductorWeight n q S a| ≤ (n : ℝ) ^ (-(9 / 200) : ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_largeCofactor_fiberRatio_le,
    eventually_divisorCard_le_ambient_rpow (κ := 1 / 100) (by norm_num)]
    with n hn hFiber hTau
  intro q S hlo hqn hS a
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hnR _).trans_le hlo)
  by_cases ha : a.Coprime q
  · let : NeZero q := ⟨hq.ne'⟩
    let D := staticNumeratorPointSet q S
    let C := q.divisors.filter (fun c : ℕ => 1 < c ∧ (c : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    let τ := (n : ℝ) ^ (1 / 100 : ℝ)
    let η := (n : ℝ) ^ (-(13 / 200) : ℝ)
    have hη : 0 ≤ η := by dsimp [η]; positivity
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    have hD (t : ℝ) (ht : t ∈ D) : (length n : ℝ) / 2 - 1 < packet (length n) t := by
      obtain ⟨b,hb,rfl⟩ := ht
      exact hS b hb
    have hCount : (C.card : ℝ) ≤ τ :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (hTau q hq hqn)
    have hOne (c : {c // c ∈ C}) :
        |primitiveConductorSelectionWeight c.val
          (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) D 0
          (ZMod.unitOfCoprime a ha)| ≤ τ * η := by
      have hcq := Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1
      have hcBound : (c.val : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := (mem_filter.mp c.property).2.2
      have hcPos : 0 < c.val := lt_trans zero_lt_one (mem_filter.mp c.property).2.1
      have hDivCard : (c.val.divisors.card : ℝ) ≤ τ := hTau c.val hcPos ((Nat.le_of_dvd hq hcq).trans hqn)
      unfold primitiveConductorSelectionWeight
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _s ∈ c.val.divisors.attach, η := by
          apply sum_le_sum
          intro s _
          have hsPos := Nat.pos_of_mem_divisors s.property
          let : NeZero s.val := ⟨hsPos.ne'⟩
          have hsc := Nat.dvd_of_mem_divisors s.property
          have hs := hsc.trans hcq
          have hsR : 0 < (s.val : ℝ) := Nat.cast_pos.mpr hsPos
          have hScaled : (n : ℝ) ^ (49 / 100 : ℝ) ≤ ((q / s.val : ℕ) : ℝ) := by
            apply (mul_le_mul_iff_of_pos_left hsR).mp
            calc
              _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.le_of_dvd hcPos hsc)).trans hcBound) (by positivity)
              _ = (n : ℝ) ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
              _ ≤ (q : ℝ) := hlo
              _ = _ := by exact_mod_cast (Nat.mul_div_cancel' hs).symm
          have hb := hFiber q s.val hs hqn hScaled D hD 0 (ZMod.unitsMap hs (ZMod.unitOfCoprime a ha))
          have hpos := primitiveFiberSelectionRatio_nonneg hs D 0 (ZMod.unitsMap hs (ZMod.unitOfCoprime a ha))
          have hμ : |(μ (c.val / s.val) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c.val / s.val)
          change |(μ (c.val / s.val) : ℝ) *
            primitiveFiberSelectionRatio hs D 0 (ZMod.unitsMap hs (ZMod.unitOfCoprime a ha))| ≤ η
          rw [abs_mul, abs_of_nonneg hpos]
          exact (mul_le_mul hμ hb hpos zero_le_one).trans_eq (one_mul _)
        _ = (c.val.divisors.card : ℝ) * η := by rw [sum_const, card_attach, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hDivCard hη
    simp only [staticLongShortConductorWeight, dite_eq_left hq, dite_eq_left ha,
      primitiveShortConductorMean]
    change |(∑ c ∈ C.attach, primitiveExactConductorMean c.val
        (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) (primitiveUnitSelection D 0)
          (ZMod.unitOfCoprime a ha)).re| ≤ _
    simp_rw [← ofReal_primitiveConductorSelectionWeight_eq]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
    calc
      _ ≤ ∑ c ∈ C.attach, |primitiveConductorSelectionWeight c.val
          (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) D 0 (ZMod.unitOfCoprime a ha)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ C.attach, τ * η := sum_le_sum fun c _ => hOne c
      _ = (C.card : ℝ) * (τ * η) := by rw [sum_const, card_attach, nsmul_eq_mul]
      _ ≤ τ * (τ * η) := mul_le_mul_of_nonneg_right hCount (mul_nonneg hτ hη)
      _ = _ := by dsimp [τ, η]; rw [← Real.rpow_add hnR, ← Real.rpow_add hnR]; norm_num
  · simp only [staticLongShortConductorWeight, dite_eq_left hq, dite_eq_right ha, abs_zero]
    positivity



private theorem finiteFiberMean_const_complex {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (z : ℂ) (a : α) :
    finiteFiberMean f (fun _ => z) (f a) = z := by
  have hp : 0 < (univ.filter (fun b => f b = f a)).card :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hn : (((univ.filter (fun b => f b = f a)).card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hp.ne'
  rw [finiteFiberMean, sum_const, nsmul_eq_mul, mul_comm]
  field_simp [hn]

private theorem sum_finiteFiberMean_complex {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (V : α → ℂ) :
    (∑ a : α, finiteFiberMean f V (f a)) = ∑ a : α, V a := by
  simpa only [mul_one, finiteFiberMean_const_complex] using
    sum_finiteFiberMean_mul_eq f V (fun _ => (1 : ℂ))

private theorem sum_primitiveExactConductorMean_eq_zero {q : ℕ} [NeZero q]
    (c : ℕ) (hc : c ∣ q) (hc₁ : 1 < c) (V : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, primitiveExactConductorMean c hc V a) = 0 := by
  classical
  have hCoeff : (∑ s ∈ c.divisors.attach, (μ (c / s.val) : ℂ)) = 0 := by
    have h := primitiveExactConductorMean_dirichletCharacter c hc (1 : DirichletCharacter ℂ q) 1
    simp only [DirichletCharacter.conductor_one, ite_eq_right (Nat.ne_of_lt hc₁),
      MulChar.one_apply_coe] at h
    simpa only [primitiveExactConductorMean, finiteFiberMean_const_complex, mul_one] using h
  unfold primitiveExactConductorMean
  rw [sum_comm]
  calc
    _ = (∑ s ∈ c.divisors.attach, (μ (c / s.val) : ℂ)) * ∑ a : (ZMod q)ˣ, V a := by
      rw [sum_mul]
      apply sum_congr rfl
      intro s _
      rw [← mul_sum, sum_finiteFiberMean_complex]
    _ = _ := by rw [hCoeff, zero_mul]

private theorem sum_primitiveShortConductorMean_eq_zero {q : ℕ} [NeZero q]
    (R : ℝ) (V : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, primitiveShortConductorMean R V a) = 0 := by
  classical
  unfold primitiveShortConductorMean
  rw [sum_comm]
  apply sum_eq_zero
  intro c _
  exact sum_primitiveExactConductorMean_eq_zero c.val
    (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) (mem_filter.mp c.property).2.1 V

private def unitsEquivReducedNumerators (q : ℕ) [NeZero q] :
    (ZMod q)ˣ ≃ {a // a ∈ reducedNumerators q} where
  toFun a := ⟨(a : ZMod q).val, mem_filter.mpr
    ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime a⟩⟩
  invFun a := ZMod.unitOfCoprime a.val (mem_filter.mp a.property).2
  left_inv a := Units.ext (by
    change ((ZMod.unitOfCoprime (n := q) (a : ZMod q).val _ : (ZMod q)ˣ) : ZMod q) = a
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val])
  right_inv a := Subtype.ext (by
    change ((ZMod.unitOfCoprime (n := q) a.val _ : (ZMod q)ˣ) : ZMod q).val = a.val
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp a.property).1)])

theorem staticLongShortConductorWeight_sum {n q : ℕ} (hq : 0 < q) (S : Finset ℕ) :
    (∑ a ∈ reducedNumerators q, staticLongShortConductorWeight n q S a) = 0 := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let P : (ZMod q)ˣ → ℂ := primitiveShortConductorMean ((n : ℝ) ^ (1 / 2 : ℝ))
    (primitiveUnitSelection (staticNumeratorPointSet q S) 0)
  let w := staticLongShortConductorWeight n q S
  have hValue (a : (ZMod q)ˣ) : w (a : ZMod q).val = (P a).re := by
    have hc := ZMod.val_coe_unit_coprime a
    have he : ZMod.unitOfCoprime (a : ZMod q).val hc = a := Units.ext (by simp)
    simp only [w, staticLongShortConductorWeight, dite_eq_left hq, dite_eq_left hc, he, P]
  change (∑ a ∈ reducedNumerators q, w a) = 0
  calc
    _ = ∑ a : {a // a ∈ reducedNumerators q}, w a.val :=
      Finset.sum_subtype _ (fun _ => Iff.rfl) _
    _ = ∑ a : (ZMod q)ˣ, w (a : ZMod q).val :=
      (Equiv.sum_comp (unitsEquivReducedNumerators q)
        (fun a : {a // a ∈ reducedNumerators q} => w a.val)).symm
    _ = (∑ a : (ZMod q)ˣ, P a).re := by simp only [hValue, Complex.re_sum]
    _ = _ := by rw [sum_primitiveShortConductorMean_eq_zero, Complex.zero_re]

noncomputable def staticLongHighConductorWeight (n q : ℕ) (S : Finset ℕ) (a : ℕ) : ℝ :=
  staticPrimitiveWeight q S a - staticLongShortConductorWeight n q S a

theorem staticLongHighConductorWeight_sum {n q : ℕ} (hq : 0 < q) {S : Finset ℕ}
    (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, staticLongHighConductorWeight n q S a) = 0 := by
  simp only [staticLongHighConductorWeight, sum_sub_distrib, staticPrimitiveWeight_sum hq hS,
    staticLongShortConductorWeight_sum hq S, sub_self]


private theorem primitiveExactConductor_bilinear_comm {q : ℕ} [NeZero q]
    (c : ℕ) (hc : c ∣ q) (V W : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, primitiveExactConductorMean c hc V a * W a) =
      ∑ a : (ZMod q)ˣ, primitiveExactConductorMean c hc W a * V a := by
  classical
  let M (s : {s // s ∈ c.divisors}) (f : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) :=
    letI : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
    let hs := (Nat.dvd_of_mem_divisors s.property).trans hc
    finiteFiberMean (ZMod.unitsMap hs) f (ZMod.unitsMap hs a)
  have hExpand (f g : (ZMod q)ˣ → ℂ) :
      (∑ a : (ZMod q)ˣ, primitiveExactConductorMean c hc f a * g a) =
        ∑ s ∈ c.divisors.attach, (μ (c / s.val) : ℂ) * ∑ a : (ZMod q)ˣ, M s f a * g a := by
    unfold primitiveExactConductorMean
    simp only [sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [hExpand, hExpand]
  apply sum_congr rfl
  intro s _
  let _ : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
  let hs := (Nat.dvd_of_mem_divisors s.property).trans hc
  have he := sum_finiteFiberMean_mul_eq (ZMod.unitsMap hs) V W
  have hflip : (∑ a : (ZMod q)ˣ, V a * M s W a) =
      ∑ a : (ZMod q)ˣ, M s W a * V a := by
    exact sum_congr rfl (fun a _ => mul_comm _ _)
  exact congrArg ((μ (c / s.val) : ℂ) * ·) (he.trans hflip)

private theorem primitiveShortConductor_bilinear_comm {q : ℕ} [NeZero q]
    (R : ℝ) (V W : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, primitiveShortConductorMean R V a * W a) =
      ∑ a : (ZMod q)ˣ, primitiveShortConductorMean R W a * V a := by
  classical
  let C := (q.divisors.filter (fun c : ℕ => 1 < c ∧ (c : ℝ) ≤ R)).attach
  have hExpand (f g : (ZMod q)ˣ → ℂ) :
      (∑ a : (ZMod q)ˣ, primitiveShortConductorMean R f a * g a) =
        ∑ c ∈ C, ∑ a : (ZMod q)ˣ, primitiveExactConductorMean c.val
          (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) f a * g a := by
    unfold primitiveShortConductorMean
    simp_rw [sum_mul]
    exact sum_comm
  rw [hExpand, hExpand]
  exact sum_congr rfl fun c _ => primitiveExactConductor_bilinear_comm c.val
    (Nat.dvd_of_mem_divisors (mem_filter.mp c.property).1) V W

private theorem sum_dirichletCharacter_units_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    (∑ a : (ZMod q)ˣ, χ (a : ZMod q)) = 0 := by
  obtain ⟨b, hb⟩ := MulChar.ne_one_iff.mp hχ
  refine eq_zero_of_mul_eq_self_left hb ?_
  simpa only [Finset.mul_sum, ← map_mul, ← Units.val_mul] using
    (Group.mulLeft_bijective b).sum_comp (fun a : (ZMod q)ˣ => χ (a : ZMod q))

private theorem ofReal_shortWeight_on_unit {n q : ℕ} [NeZero q] (S : Finset ℕ) (a : (ZMod q)ˣ) :
    (staticLongShortConductorWeight n q S (a : ZMod q).val : ℂ) =
      primitiveShortConductorMean ((n : ℝ) ^ (1 / 2 : ℝ))
        (primitiveUnitSelection (staticNumeratorPointSet q S) 0) a := by
  classical
  have hc := ZMod.val_coe_unit_coprime a
  have he : ZMod.unitOfCoprime (a : ZMod q).val hc = a := Units.ext (by simp)
  simp only [staticLongShortConductorWeight, dite_eq_left (NeZero.pos q), dite_eq_left hc, he,
    primitiveShortConductorMean]
  simp_rw [← ofReal_primitiveConductorSelectionWeight_eq]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

private theorem sum_reducedNumerators_eq_units {q : ℕ} [NeZero q] {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) :
    (∑ a ∈ reducedNumerators q, f a) = ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  classical
  calc
    _ = ∑ a : {a // a ∈ reducedNumerators q}, f a.val :=
      Finset.sum_subtype _ (fun _ => Iff.rfl) _
    _ = _ := (Equiv.sum_comp (unitsEquivReducedNumerators q)
      (fun a : {a // a ∈ reducedNumerators q} => f a.val)).symm

private theorem staticLongHighConductorWeight_orthogonal {n q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) (χ : DirichletCharacter ℂ q)
    (hχ : (χ.conductor : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)) :
    (∑ a : (ZMod q)ˣ, (staticLongHighConductorWeight n q S (a : ZMod q).val : ℂ) *
      χ (a : ZMod q)) = 0 := by
  classical
  by_cases hOne : χ = 1
  · subst χ
    simp only [MulChar.one_apply_coe, mul_one]
    rw [← sum_reducedNumerators_eq_units (q := q) (fun a =>
      (staticLongHighConductorWeight n q S a : ℂ)), ← Complex.ofReal_sum,
      staticLongHighConductorWeight_sum (NeZero.pos q) hS, Complex.ofReal_zero]
  · let F := primitiveUnitSelection (q := q) (staticNumeratorPointSet q S) 0
    let R := (n : ℝ) ^ (1 / 2 : ℝ)
    let θ := (staticPrimitiveRatio q S : ℂ)
    have hc : 1 < χ.conductor := by
      have h₁ := χ.conductor_ne_zero
      have h₂ := (DirichletCharacter.eq_one_iff_conductor_eq_one.not.mp hOne)
      omega
    have hForm (a : (ZMod q)ˣ) :
        (staticLongHighConductorWeight n q S (a : ZMod q).val : ℂ) =
          F a - θ - primitiveShortConductorMean R F a := by
      simp only [staticLongHighConductorWeight, Complex.ofReal_sub, ofReal_shortWeight_on_unit,
        staticPrimitiveWeight, F, θ, R, primitiveUnitSelection_staticNumeratorPointSet]
      by_cases ha : (a : ZMod q).val ∈ S
      · simp only [ite_eq_left ha, Complex.ofReal_one]
      · simp only [ite_eq_right ha, Complex.ofReal_zero]
    have hProjection : (∑ a : (ZMod q)ˣ, primitiveShortConductorMean R F a * χ a) =
        ∑ a : (ZMod q)ˣ, F a * χ a := by
      rw [primitiveShortConductor_bilinear_comm]
      have ht : 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ R := ⟨hc,hχ⟩
      simp only [primitiveShortConductorMean_dirichletCharacter, ite_eq_left ht]
      exact sum_congr rfl (fun a _ => mul_comm _ _)
    simp_rw [hForm, sub_mul]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_dirichletCharacter_units_eq_zero hOne,
      mul_zero, sub_zero, hProjection, sub_self]


private theorem sum_weight_mul_pullback_eq_zero {n q s : ℕ} [NeZero q] [NeZero s]
    (hs : s ∣ q) (hR : (s : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) (f : (ZMod s)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, (staticLongHighConductorWeight n q S (a : ZMod q).val : ℂ) *
      f (ZMod.unitsMap hs a)) = 0 := by
  classical
  let U := ZMod.unitsMap hs
  let W (a : (ZMod q)ˣ) := (staticLongHighConductorWeight n q S (a : ZMod q).val : ℂ)
  let X (χ : DirichletCharacter ℂ s) (b : (ZMod s)ˣ) := χ (b : ZMod s)
  have hTest (χ : DirichletCharacter ℂ s) : (∑ a : (ZMod q)ˣ, W a * X χ (U a)) = 0 := by
    let χ' := DirichletCharacter.changeLevel hs χ
    have hc : χ'.conductor ∣ s := DirichletCharacter.conductor_dvd_of_mem_conductorSet χ'
      (DirichletCharacter.changeLevel_factorsThrough χ hs)
    have hχ : (χ'.conductor : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos s) hc)).trans hR
    have h := staticLongHighConductorWeight_orthogonal S hS χ' hχ
    simpa only [W,X,U,χ',DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val] using h
  have hInv (b v : (ZMod s)ˣ) :
      (∑ χ : DirichletCharacter ℂ s, X χ b⁻¹ * X χ v) =
        if b = v then (s.totient : ℂ) else 0 := by
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit (v : ZMod s)
    simpa only [X, ZMod.inv_coe_unit, Units.val_inj] using h
  have hExpand (v : (ZMod s)ˣ) : f v * (s.totient : ℂ) =
      ∑ b : (ZMod s)ˣ, ∑ χ : DirichletCharacter ℂ s, (f b * X χ b⁻¹) * X χ v := by
    symm
    simp only [mul_assoc, ← mul_sum, hInv, mul_ite, mul_zero]
    simp
  have hSpos : (s.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos s)).ne'
  apply (mul_eq_zero.mp ?_).resolve_right hSpos
  calc
    _ = ∑ a : (ZMod q)ˣ, W a * (f (U a) * (s.totient : ℂ)) := by
      rw [sum_mul]
      simp only [mul_assoc, W, U]
    _ = ∑ b : (ZMod s)ˣ, ∑ χ : DirichletCharacter ℂ s,
        (f b * X χ b⁻¹) * (∑ a : (ZMod q)ˣ, W a * X χ (U a)) := by
      simp only [hExpand, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      apply sum_congr rfl
      intro χ _
      apply sum_congr rfl
      intro a _
      ring
    _ = 0 := by simp only [hTest, mul_zero, sum_const_zero]

/-- The reduced additive denominator of a signed integer lag. -/
def staticLagAdditiveConductor (q : ℕ) (h : ℤ) : ℕ :=
  q / Int.gcd (q : ℤ) h

private theorem standardPhase_factors_mul {q s g : ℕ} [NeZero q] [NeZero s]
    (hq : q = s * g) (hg : 0 < g) (hd : s ∣ q) (a : (ZMod q)ˣ) (k : ℤ) :
    ZMod.stdAddChar ((a : ZMod q) * (((g : ℤ) * k : ℤ) : ZMod q)) =
      ZMod.stdAddChar (((ZMod.unitsMap hd a : (ZMod s)ˣ) : ZMod s) * (k : ZMod s)) := by
  let b := (a : ZMod q).val
  have hq₀ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hs₀ : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hg₀ : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hbq : (a : ZMod q) = ((b : ℤ) : ZMod q) := by
    simpa only [b, Int.cast_natCast] using (ZMod.natCast_zmod_val (a : ZMod q)).symm
  have hbs : ((ZMod.unitsMap hd a : (ZMod s)ˣ) : ZMod s) = ((b : ℤ) : ZMod s) := by
    rw [ZMod.unitsMap_val, hbq, ZMod.cast_intCast hd]
  rw [hbq, hbs, ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [hq, Nat.cast_mul]
  field_simp [hs₀, hg₀]

/-- On an exact high-conductor primitive row the coefficient of every lag
whose additive denominator is at most sqrt n vanishes. -/
theorem signedPrimitiveLag_staticLongHighConductor_eq_zero {n q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) (h : ℤ)
    (hR : (staticLagAdditiveConductor q h : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)) :
    signedPrimitiveLag (q := q) (reducedNumerators q) (staticLongHighConductorWeight n q S) h = 0 := by
  let g := Int.gcd (q : ℤ) h
  let s := staticLagAdditiveConductor q h
  have hgd : g ∣ q := by exact_mod_cast Int.gcd_dvd_left (q : ℤ) h
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgd (NeZero.pos q)
  have hq : q = s * g := (Nat.div_mul_cancel hgd).symm
  have hsd : s ∣ q := ⟨g,hq⟩
  let _ : NeZero s := ⟨(Nat.pos_of_dvd_of_pos hsd (NeZero.pos q)).ne'⟩
  obtain ⟨k,hk⟩ := Int.gcd_dvd_right (q : ℤ) h
  change h = (g : ℤ) * k at hk
  unfold signedPrimitiveLag
  rw [sum_reducedNumerators_eq_units]
  have hPhase (a : (ZMod q)ˣ) :
      ZMod.stdAddChar (((a : ZMod q).val : ZMod q) * (h : ZMod q)) =
      ZMod.stdAddChar (((ZMod.unitsMap hsd a : (ZMod s)ˣ) : ZMod s) * (k : ZMod s)) := by
    rw [ZMod.natCast_zmod_val, hk]
    exact standardPhase_factors_mul hq hg hsd a k
  simp_rw [hPhase]
  exact sum_weight_mul_pullback_eq_zero hsd hR S hS (fun a => ZMod.stdAddChar ((a : ZMod s) * (k : ZMod s)))

/-- The high-conductor row is a signed sum over the actual retained prime
pairs whose doubled lag is nonzero modulo the row denominator. -/
noncomputable def staticLongHighConductorPrimePairRow (n q : ℕ) (S : Finset ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ (cubeRetainedPrimes n).filter
      (fun l : ℕ => 2 * ((p : ZMod q) - (l : ZMod q)) ≠ 0),
      ((Real.log p : ℂ) * (Real.log l : ℂ)) *
        signedPrimitiveLag (q := q) (reducedNumerators q)
          (staticLongHighConductorWeight n q S) ((p : ℤ) - l)).re


/-- The same row with only lags whose reduced additive denominator exceeds
the static short-conductor cutoff. -/
noncomputable def staticLongHighAdditiveConductorPairRow (n q : ℕ) (S : Finset ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ (cubeRetainedPrimes n).filter (fun l : ℕ =>
      (n : ℝ) ^ (1 / 2 : ℝ) < (staticLagAdditiveConductor q ((p : ℤ) - (l : ℤ)) : ℝ)),
      ((Real.log p : ℂ) * (Real.log l : ℂ)) *
        signedPrimitiveLag (q := q) (reducedNumerators q)
          (staticLongHighConductorWeight n q S) ((p : ℤ) - l)).re

theorem staticLongHighConductorPrimePairRow_eq_highAdditiveConductor {n q : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) :
    staticLongHighConductorPrimePairRow n q S = staticLongHighAdditiveConductorPairRow n q S := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  unfold staticLongHighConductorPrimePairRow staticLongHighAdditiveConductorPairRow
  simp only [dite_eq_right hq.ne']
  apply congrArg Complex.re
  apply sum_congr rfl
  intro p _
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro l _
  by_cases hc : (n : ℝ) ^ (1 / 2 : ℝ) <
      (staticLagAdditiveConductor q ((p : ℤ) - (l : ℤ)) : ℝ)
  · by_cases hd : 2 * ((p : ZMod q) - (l : ZMod q)) ≠ 0
    · simp only [ite_eq_left hc, ite_eq_left hd]
    · have hz := signedPrimitiveLag_eq_zero (reducedNumerators q)
        (fun a ha => (mem_filter.mp ha).2) (staticLongHighConductorWeight n q S)
        (staticLongHighConductorWeight_sum hq hS) ((p : ℤ) - l) (by
          simpa only [Int.cast_sub, Int.cast_natCast, not_ne_iff] using hd)
      simp only [ite_eq_left hc, ite_eq_right hd, hz, mul_zero]
  · have hz := signedPrimitiveLag_staticLongHighConductor_eq_zero S hS ((p : ℤ) - l) (le_of_not_gt hc)
    simp only [ite_eq_right hc, hz, mul_zero, ite_self]

namespace FrozenFarey

/-- All of the degree-n tail denominators are at least n^(99/100). -/
theorem eventually_longDenominators_ge_rpow :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ longDenominators n,
      (n : ℝ) ^ (99 / 100 : ℝ) ≤ (q : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_logScale_le_rpow (ε := 1 / 400) (a := 1 / 4) (by norm_num) (by norm_num)]
    with n hn hScale
  intro q hq
  let k := Nat.log 2 (n + 2)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpow : (2 : ℝ) ^ k ≤ (n : ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hLog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hLog
  have hLog2 := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2)
    (show (n : ℝ) + 2 ≤ 2 * n by linarith only [h2])
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnR.ne'] at hLog2
  have hloglo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hloghi : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hk : (k : ℝ) ≤ (n : ℝ) ^ (1 / 400 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hloglo (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hLog, hLog2, hloghi, h, hScale]
  have hP : (enlargedCutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
    have h : (enlargedCutoff n : ℝ) = (k : ℝ) ^ 4 := by
      exact_mod_cast (show enlargedCutoff n = k ^ 4 from rfl)
    rw [h]
    calc
      _ ≤ ((n : ℝ) ^ (1 / 400 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 4
      _ = _ := by rw [← Real.rpow_mul_natCast hnR.le]; norm_num
  have hP0 : 0 < enlargedCutoff n := by
    have hk0 : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by dsimp [k]; simp)
    exact pow_pos hk0 4
  have hqP : (n : ℝ) ≤ (q : ℝ) * (enlargedCutoff n : ℝ) := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hP0).mp (mem_Ioc.mp hq).1).le
  apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hnR (1 / 100 : ℝ))).mp
  calc
    _ = (n : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
    _ ≤ (q : ℝ) * (enlargedCutoff n : ℝ) := hqP
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg q)

noncomputable def staticLongShortConductorEnergy (n : ℕ) (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ longDenominators n, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q,
    staticLongShortConductorWeight n q (A q) a * ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2

noncomputable def staticLongHighConductorRemainder (n : ℕ) (A : ℕ → Finset ℕ) : ℝ :=
  staticPrimitiveSignedPrimePairs n (longDenominators n) A - staticLongShortConductorEnergy n A

theorem staticLongHighConductorRemainder_eq_pairs (n : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ longDenominators n, A q ⊆ reducedNumerators q) :
    staticLongHighConductorRemainder n A =
      ∑ q ∈ longDenominators n, staticDirichletWidth n q *
        staticLongHighConductorPrimePairRow n q (A q) := by
  let G := longDenominators n
  have hG (q : ℕ) (hq : q ∈ G) : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1
  rw [staticLongHighConductorRemainder, staticPrimitiveSignedPrimePairs_eq_covariance G A hG hA]
  unfold staticLongShortConductorEnergy
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← mul_sub, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  have hq₀ := hG q hq
  let _ : NeZero q := ⟨hq₀.ne'⟩
  have he := frozen_primitive_covariance_eq_retained_prime_pairs (q := q)
    (reducedNumerators q) (fun a ha => (mem_filter.mp ha).2)
    (staticLongHighConductorWeight n q (A q)) (staticLongHighConductorWeight_sum hq₀ (hA q hq)) n 0
  have hPhase (k : ℤ) : integerFourierPhase k 0 = 1 := by simp [integerFourierPhase]
  unfold staticLongHighConductorPrimePairRow
  rw [dite_eq_right hq₀.ne']
  change staticDirichletWidth n q * (∑ a ∈ reducedNumerators q,
    staticLongHighConductorWeight n q (A q) a *
      ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2) = _
  exact congrArg (staticDirichletWidth n q * ·) (by simpa only [add_zero,hPhase,mul_one] using he)



theorem staticLongHighConductorRemainder_eq_highAdditiveConductorPairs (n : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ longDenominators n, A q ⊆ reducedNumerators q) :
    staticLongHighConductorRemainder n A =
      ∑ q ∈ longDenominators n, staticDirichletWidth n q *
        staticLongHighAdditiveConductorPairRow n q (A q) := by
  rw [staticLongHighConductorRemainder_eq_pairs n A hA]
  apply sum_congr rfl
  intro q hq
  have hq₀ : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1
  rw [staticLongHighConductorPrimePairRow_eq_highAdditiveConductor hq₀ (A q) (hA q hq)]

/-- The uniform fiber saving makes the short-conductor part negligible for
every family of static high-packet selections on the whole long tail. -/
theorem eventually_staticLongShortConductorEnergy_abs_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ longDenominators n, ∀ a ∈ A q,
        (length n : ℝ) / 2 - 1 < packet (length n) ((a : ℝ) / q)) →
      |staticLongShortConductorEnergy n A| ≤ ε * n / (1 + Real.log n) ^ 2 := by
  let C : ℝ := 2 * Real.log 4 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_longDenominators_ge_rpow,
    eventually_long_denominators_large, eventually_staticLongShortConductorWeight_abs_le,
    eventually_staticCompleteCenterEnergy_le,
    eventually_logScale_le_rpow (ε := 1 / 200) (a := 1) (by norm_num) zero_lt_one,
    eventually_const_rpow_le_log_budget (K := C) (β := 24 / 25) hC (by norm_num) hε]
    with n hn hRange hDen hShort hCenter hLog hBudget
  intro A hA
  let G := longDenominators n
  let w := staticDirichletWidth n
  let V (q a : ℕ) := ‖frozenCubePrimeLogSeries n ((a : ℝ) / q)‖ ^ 2
  let S (q a : ℕ) := staticLongShortConductorWeight n q (A q) a
  let δ := (n : ℝ) ^ (-(9 / 200) : ℝ)
  let L := 1 + Real.log (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hL : L ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by simpa only [one_mul] using hLog
  have hBand : staticPrimitiveSelectedEnergy n G reducedNumerators ≤ C * n * L :=
    hCenter G (fun q hq => ⟨(hDen q hq).1, (mem_Ioc.mp hq).1, (hDen q hq).2.1⟩)
  have hBase : |staticLongShortConductorEnergy n A| ≤
      δ * staticPrimitiveSelectedEnergy n G reducedNumerators := by
    change |∑ q ∈ G, w q * ∑ a ∈ reducedNumerators q, S q a * V q a| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold staticPrimitiveSelectedEnergy
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hw : 0 ≤ w q := by dsimp [w,staticDirichletWidth]; positivity
    rw [abs_mul, abs_of_nonneg hw, mul_left_comm δ]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro a _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ V q a from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hShort q (A q) (hRange q hq) (hDen q hq).2.1 (hA q hq) a)
      (sq_nonneg _)
  calc
    _ ≤ δ * staticPrimitiveSelectedEnergy n G reducedNumerators := hBase
    _ ≤ δ * (C * n * L) := mul_le_mul_of_nonneg_left hBand hδ
    _ ≤ δ * (C * n * (n : ℝ) ^ (1 / 200 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity)) hδ
    _ = C * (n : ℝ) ^ (24 / 25 : ℝ) := by
      calc
        _ = C * ((n : ℝ) ^ (-(9 / 200) : ℝ) * (n : ℝ) ^ (1 / 200 : ℝ) *
            (n : ℝ) ^ (1 : ℝ)) := by dsimp [δ]; rw [Real.rpow_one]; ring
        _ = C * (n : ℝ) ^ (-(9 / 200) + 1 / 200 + 1 : ℝ) := by
          rw [Real.rpow_add hnR, Real.rpow_add hnR]
        _ = _ := by norm_num
    _ ≤ _ := hBudget

/-- The static high centers may be tested using only the signed covariance
remaining after the nonprincipal short-conductor part has been paid. -/
theorem eventually_mask_energy_le_highStatic_highConductor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 0 ≤ B →
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticLongHighConductorRemainder n (staticHighPeakNumerators n B) +
          (2 * (n : ℝ) ^ (-(3 / 25) : ℝ)) * B + ε * n / (1 + Real.log n) ^ 2 := by
  classical
  filter_upwards [eventually_mask_energy_le_highStatic_prime_pairs (half_pos hε),
    eventually_staticLongShortConductorEnergy_abs_le (half_pos hε)] with n hStatic hShort
  intro B hB
  let A := staticHighPeakNumerators n B
  have hPaid := hShort A (by
    intro q _ a ha
    have ha' := mem_filter.mp (mem_filter.mp ha).1
    exact ha'.2.1)
  have he := hStatic B hB
  have hp := (le_abs_self _).trans hPaid
  unfold staticLongHighConductorRemainder
  calc
    _ ≤ _ := he
    _ ≤ (staticPrimitiveSignedPrimePairs n (longDenominators n) A -
        staticLongShortConductorEnergy n A) + staticLongShortConductorEnergy n A +
        2 * (n : ℝ) ^ (-(3 / 25) : ℝ) * B + (ε / 2) * n / (1 + Real.log n) ^ 2 := by
      rw [sub_add_cancel]
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_right hp _) _) _
    _ = _ := by ring

theorem eventually_mask_energy_le_highStatic_highConductor_explicit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticLongHighConductorRemainder n
          (staticHighPeakNumerators n ((n : ℝ) ^ (28 / 25 : ℝ) / 18432)) +
          (n : ℝ) / 9216 + ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mask_energy_le_highStatic_highConductor hε]
    with n hn h
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) * ((n : ℝ) ^ (28 / 25 : ℝ) / 18432) =
        (n : ℝ) / 9216 := by
    calc
      _ = (2 / 18432) * ((n : ℝ) ^ (-(3 / 25) : ℝ) * (n : ℝ) ^ (28 / 25 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hnR]; norm_num; ring
  simpa only [hh] using h ((n : ℝ) ^ (28 / 25 : ℝ) / 18432) (by positivity)

theorem frozenTargetOfHighStaticHighConductorExplicit {ε : ℝ} (hε : 0 < ε)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6 * k) →
      staticLongHighConductorRemainder n
        (staticHighPeakNumerators n ((n : ℝ) ^ (28 / 25 : ℝ) / 18432)) ≤
          (n : ℝ) / 3072 - ε * n / (1 + Real.log n) ^ 2) : leasedStatement := by
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_highStatic_highConductor_explicit hε, hRows]
    with n hEnergy hSigned
  intro he h6
  linarith only [hEnergy, hSigned he h6]


/-- A logarithmically smaller height cutoff retains the full n/2304
arithmetic budget, up to an arbitrarily small log-squared error. -/
theorem eventually_mask_energy_le_highStatic_highConductor_logHeight {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖ ^ 2) t) ≤
        staticLongHighConductorRemainder n
          (staticHighPeakNumerators n ((n : ℝ) ^ (28 / 25 : ℝ) / (1 + Real.log n) ^ 3)) +
          ε * n / (1 + Real.log n) ^ 2 := by
  have hLarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (4 / ε)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLarge,
    eventually_mask_energy_le_highStatic_highConductor (half_pos hε)] with n hn hSize h
  let L := 1 + Real.log (n : ℝ)
  let B := (n : ℝ) ^ (28 / 25 : ℝ) / L ^ 3
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hSize' : 2 ≤ (ε / 2) * L := by
    change 4 / ε ≤ Real.log (n : ℝ) at hSize
    have hG := (div_le_iff₀ hε).mp hSize
    have hg := mul_le_mul_of_nonneg_right (show Real.log n ≤ L from le_add_of_nonneg_left zero_le_one) hε.le
    linarith only [hG, hg]
  have hCut : 2 * (n : ℝ) ^ (-(3 / 25) : ℝ) * B ≤ (ε / 2) * n / L ^ 2 := by
    calc
      _ = (2 / L ^ 3) * ((n : ℝ) ^ (-(3 / 25) : ℝ) * (n : ℝ) ^ (28 / 25 : ℝ)) := by
        dsimp [B]; ring
      _ = ((n : ℝ) / L ^ 3) * 2 := by rw [← Real.rpow_add hnR]; norm_num; ring
      _ ≤ ((n : ℝ) / L ^ 3) * ((ε / 2) * L) := mul_le_mul_of_nonneg_left hSize' (by positivity)
      _ = _ := by field_simp [hL.ne']
  refine (h B hB).trans ?_
  calc
    _ ≤ (staticLongHighConductorRemainder n (staticHighPeakNumerators n B) +
        (ε / 2) * n / L ^ 2) + (ε / 2) * n / L ^ 2 := add_le_add_left (add_le_add_right hCut _) _
    _ = _ := by ring

theorem frozenTargetOfHighStaticHighConductorLogHeight {ε : ℝ} (hε : 0 < ε)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6 * k) →
      staticLongHighConductorRemainder n
        (staticHighPeakNumerators n ((n : ℝ) ^ (28 / 25 : ℝ) / (1 + Real.log n) ^ 3)) ≤
          (n : ℝ) / 2304 - ε * n / (1 + Real.log n) ^ 2) : leasedStatement := by
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_highStatic_highConductor_logHeight hε, hRows]
    with n hEnergy hSigned
  intro he h6
  linarith only [hEnergy, hSigned he h6]

end FrozenFarey

theorem sum_primitiveShortConductorMean_mul_comm {q : ℕ} [NeZero q]
    (R : ℝ) (V W : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, primitiveShortConductorMean R V a * W a) =
      ∑ a : (ZMod q)ˣ, primitiveShortConductorMean R W a * V a :=
  primitiveShortConductor_bilinear_comm R V W

theorem staticLongShortConductorWeight_ofReal_eq_primitiveMean {n q : ℕ} [NeZero q]
    (S : Finset ℕ) (a : (ZMod q)ˣ) :
    (staticLongShortConductorWeight n q S (a : ZMod q).val : ℂ) =
      primitiveShortConductorMean ((n : ℝ) ^ (1 / 2 : ℝ))
        (primitiveUnitSelection (staticNumeratorPointSet q S) 0) a :=
  ofReal_shortWeight_on_unit S a

theorem sum_reducedNumerators_eq_sum_units {q : ℕ} [NeZero q] {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) :
    (∑ a ∈ reducedNumerators q, f a) = ∑ a : (ZMod q)ˣ, f (a : ZMod q).val :=
  sum_reducedNumerators_eq_units f

theorem sum_staticLongHighConductorWeight_mul_shortCharacter_eq_zero {n q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) (χ : DirichletCharacter ℂ q)
    (hχ : (χ.conductor : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)) :
    (∑ a : (ZMod q)ˣ, (staticLongHighConductorWeight n q S (a : ZMod q).val : ℂ) *
      χ (a : ZMod q)) = 0 :=
  staticLongHighConductorWeight_orthogonal S hS χ hχ

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_staticLongShortConductorWeight_abs_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_staticLongShortConductorEnergy_abs_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.staticLongHighConductorRemainder_eq_pairs
#print axioms Goldbach.PrivateResearch.signedPrimitiveLag_staticLongHighConductor_eq_zero
#print axioms Goldbach.PrivateResearch.FrozenFarey.staticLongHighConductorRemainder_eq_highAdditiveConductorPairs
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfHighStaticHighConductorExplicit
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfHighStaticHighConductorLogHeight

