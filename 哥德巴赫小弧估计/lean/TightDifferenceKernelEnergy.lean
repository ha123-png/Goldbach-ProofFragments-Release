import TightGuardedSingularSeries
import RationalGridIntervalSampling

open Finset

namespace Goldbach.PrivateResearch

private theorem dirichletUnits_eq_zero_of_fourier_coefficients {q : ℕ} [NeZero q]
    (V : (ZMod q)ˣ → ℂ)
    (hV : ∀ χ : DirichletCharacter ℂ q, (∑ b : (ZMod q)ˣ, V b * χ (b : ZMod q)) = 0)
    (a : (ZMod q)ˣ) : V a = 0 := by
  classical
  let X (χ : DirichletCharacter ℂ q) (b : (ZMod q)ˣ) := χ (b : ZMod q)
  have hInv (b : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ q, X χ a⁻¹ * X χ b) =
        if a = b then (q.totient : ℂ) else 0 := by
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b : ZMod q)
    simpa only [X, ZMod.inv_coe_unit, Units.val_inj] using h
  have hq : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (mul_eq_zero.mp ?_).resolve_right hq
  calc
    V a * (q.totient : ℂ) =
        ∑ b : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, V b * (X χ a⁻¹ * X χ b) := by
      symm
      simp only [← mul_sum, hInv, mul_ite, mul_zero]
      simp
    _ = ∑ χ : DirichletCharacter ℂ q, X χ a⁻¹ * ∑ b : (ZMod q)ˣ, V b * X χ b := by
      rw [sum_comm]
      apply sum_congr rfl
      intro χ _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      ring
    _ = 0 := by simp only [X, hV, mul_zero, sum_const_zero]

/-- Removing the principal character and the short-conductor projection
can only decrease the squared norm of the primitive selection. -/
theorem sum_sq_staticLongHighConductorWeight_le_card {m q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, (staticLongHighConductorWeight m q S a)^2) ≤ (S.card : ℝ) := by
  classical
  let R := (m : ℝ)^(1/2 : ℝ)
  let F := primitiveUnitSelection (q := q) (staticNumeratorPointSet q S) 0
  let θ := (staticPrimitiveRatio q S : ℂ)
  let W := staticLongHighConductorWeight m q S
  let U (a : (ZMod q)ˣ) := (W (a : ZMod q).val : ℂ)
  let ind (a : ℕ) : ℝ := if a ∈ S then 1 else 0
  have hInd (a : (ZMod q)ˣ) : (ind (a : ZMod q).val : ℂ) = F a := by
    by_cases ha : (a : ZMod q).val ∈ S <;>
      simp [F, primitiveUnitSelection_staticNumeratorPointSet, ind, ha]
  have hForm (a : (ZMod q)ˣ) :
      U a = F a - θ - primitiveShortConductorMean R F a := by
    unfold U W staticLongHighConductorWeight
    rw [Complex.ofReal_sub, staticLongShortConductorWeight_ofReal_eq_primitiveMean]
    change ((ind (a : ZMod q).val - staticPrimitiveRatio q S : ℝ) : ℂ) -
      primitiveShortConductorMean R F a = _
    rw [Complex.ofReal_sub, hInd]
  have hU : (∑ a : (ZMod q)ˣ, U a) = 0 := by
    change (∑ a : (ZMod q)ˣ, (W (a : ZMod q).val : ℂ)) = 0
    rw [← sum_reducedNumerators_eq_sum_units (q := q) (fun a => (W a : ℂ)),
      ← Complex.ofReal_sum, staticLongHighConductorWeight_sum (n := m) (NeZero.pos q) hS,
      Complex.ofReal_zero]
  have hProjected (a : (ZMod q)ˣ) : primitiveShortConductorMean R U a = 0 := by
    refine dirichletUnits_eq_zero_of_fourier_coefficients _ ?_ a
    intro χ
    rw [sum_primitiveShortConductorMean_mul_comm]
    simp only [primitiveShortConductorMean_dirichletCharacter]
    by_cases hχ : 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ R
    · simp only [ite_eq_left hχ]
      have h := sum_staticLongHighConductorWeight_mul_shortCharacter_eq_zero (n := m) S hS χ hχ.2
      simpa only [U,W,mul_comm] using h
    · simp only [ite_eq_right hχ,zero_mul,sum_const_zero]
  have hShort : (∑ a : (ZMod q)ˣ, U a * primitiveShortConductorMean R F a) = 0 := by
    calc
      _ = ∑ a : (ZMod q)ˣ, primitiveShortConductorMean R F a * U a :=
        sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = ∑ a : (ZMod q)ˣ, primitiveShortConductorMean R U a * F a :=
        sum_primitiveShortConductorMean_mul_comm R F U
      _ = _ := by simp only [hProjected,zero_mul,sum_const_zero]
  have hCrossUnits : (∑ a : (ZMod q)ˣ, U a * (F a - U a)) = 0 := by
    have hDiff (a : (ZMod q)ˣ) : F a - U a = θ + primitiveShortConductorMean R F a := by
      rw [hForm]
      ring
    simp_rw [hDiff,mul_add]
    rw [sum_add_distrib,← sum_mul,hU,zero_mul,zero_add,hShort]
  have hCross : (∑ a ∈ reducedNumerators q, W a * (ind a - W a)) = 0 := by
    have h : (∑ a ∈ reducedNumerators q, ((W a * (ind a - W a) : ℝ) : ℂ)) = 0 := by
      rw [sum_reducedNumerators_eq_sum_units]
      simp only [Complex.ofReal_mul,Complex.ofReal_sub,hInd]
      exact hCrossUnits
    rw [← Complex.ofReal_sum] at h
    exact_mod_cast h
  have hPythagoras :
      (∑ a ∈ reducedNumerators q, (ind a)^2) =
        (∑ a ∈ reducedNumerators q, (W a)^2) +
          ∑ a ∈ reducedNumerators q, (ind a - W a)^2 := by
    have hPoint (a : ℕ) : (ind a)^2 =
        (W a)^2 + (ind a - W a)^2 + 2*(W a * (ind a - W a)) := by ring
    simp_rw [hPoint,sum_add_distrib,← mul_sum,hCross,mul_zero,add_zero]
  have hCount : (∑ a ∈ reducedNumerators q, (ind a)^2) = (S.card : ℝ) := by
    have hFilter : (reducedNumerators q).filter (· ∈ S) = S := by
      ext a
      exact ⟨fun ha => (mem_filter.mp ha).2, fun ha => mem_filter.mpr ⟨hS ha,ha⟩⟩
    have hSq (a : ℕ) : ind a ^ 2 = if a ∈ S then 1 else 0 := by
      unfold ind
      split <;> norm_num
    simp_rw [hSq]
    rw [← sum_filter,hFilter,sum_const,nsmul_eq_mul,mul_one]
  calc
    _ ≤ (∑ a ∈ reducedNumerators q, (W a)^2) +
        ∑ a ∈ reducedNumerators q, (ind a - W a)^2 :=
      le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := hPythagoras.symm.trans hCount

private theorem modCard_Icc_le (q N b : ℕ) :
    ((Icc 1 N).filter (fun h => h%q = b)).card ≤ N/q+1 := by
  rw [← card_range (N/q+1)]
  apply card_le_card_of_injOn (fun h : ℕ => h/q)
  · intro h hh
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hh).1).2))
  · intro h hh k hk hEq
    change h/q = k/q at hEq
    have hhmod := (mem_filter.mp hh).2
    have hkmod := (mem_filter.mp hk).2
    calc
      h = h%q+q*(h/q) := (Nat.mod_add_div h q).symm
      _ = k%q+q*(k/q) := by rw [hhmod,hkmod,hEq]
      _ = k := Nat.mod_add_div k q

private theorem sum_mod_Icc_le {q : ℕ} (hq : 0 < q) (N : ℕ)
    (F : ℕ → ℝ) (hF : ∀ a, 0 ≤ F a) :
    (∑ h ∈ Icc 1 N, F (h%q)) ≤ ((N/q+1 : ℕ) : ℝ)*∑ b ∈ range q, F b := by
  have hMaps (h : ℕ) (_ : h ∈ Icc 1 N) : h%q ∈ range q :=
    mem_range.mpr (Nat.mod_lt h hq)
  calc
    _ = ∑ b ∈ range q, ∑ _h ∈ (Icc 1 N).filter (fun h => h%q = b), F b :=
      (sum_fiberwise_of_maps_to' hMaps F).symm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro b _
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (modCard_Icc_le q N b)) (hF b)

private theorem signedPrimitiveLag_nat_mod_eq {q : ℕ} [NeZero q] (I : Finset ℕ)
    (w : ℕ → ℝ) (h : ℕ) :
    signedPrimitiveLag (q := q) I w (h%q : ℕ) = signedPrimitiveLag (q := q) I w h := by
  simp only [signedPrimitiveLag,Int.cast_natCast,ZMod.natCast_mod]

private theorem signedPrimitiveLag_eq_residualPolynomial {q : ℕ} [NeZero q] (I : Finset ℕ)
    (w : ℕ → ℝ) (h : ℕ) :
    signedPrimitiveLag (q := q) I w h =
      residualPolynomial I (fun a => (w a : ℂ)) ((h : ℝ)/q) := by
  simp only [signedPrimitiveLag,residualPolynomial_eq_sum]
  apply sum_congr rfl
  intro a _
  congr 1
  have hp := ZMod.stdAddChar_coe (N := q) ((a : ℤ)*(h : ℤ))
  push_cast at hp
  simp only [Int.cast_natCast, hp]
  congr 1
  push_cast
  ring

namespace FrozenFarey

noncomputable def tightRowSquaredWeight (n q : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ a ∈ reducedNumerators q,
    (staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2) q S a)^2

noncomputable def tightKernelRowMass (n N : ℕ) : ℝ :=
  ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q * ((q : ℝ)+N)

private theorem regularLongDenominator_pos {n q : ℕ} (hq : q ∈ regularLongDenominators n) :
    0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1

/-- Additive Parseval on each complete period, with the maximum number of
occurrences of each residue in the positive lag interval. -/
theorem tightDifferenceRow_sq_sum_le (n N q : ℕ) (hq : 0 < q) (S : Finset ℕ) :
    (∑ h ∈ Icc 1 N, (tightDifferenceRow n q S h)^2) ≤
      ((q : ℝ)+N) * tightRowSquaredWeight n q S := by
  let : NeZero q := ⟨hq.ne'⟩
  let I := reducedNumerators q
  let W := staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2) q S
  let F (h : ℕ) := ‖signedPrimitiveLag (q := q) I W h‖^2
  have hRow (h : ℕ) : (tightDifferenceRow n q S h)^2 ≤ F (h%q) := by
    simp only [F,signedPrimitiveLag_nat_mod_eq,tightDifferenceRow,dite_eq_right hq.ne']
    exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans_eq
      (abs_of_nonneg (norm_nonneg _)).symm)
  have hPeriod : (∑ a ∈ range q, F a) = (q : ℝ) * tightRowSquaredWeight n q S := by
    have h := residualPolynomial_shifted_grid_interval_energy_eq hq (le_refl q) I
      (filter_subset _ _) (fun a => (W a : ℂ)) (0 : ℝ)
    simpa only [F,signedPrimitiveLag_eq_residualPolynomial,zero_add,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,tightRowSquaredWeight,W,I] using h
  have hCount : ((N/q+1 : ℕ) : ℝ)*(q : ℝ) ≤ (q : ℝ)+N := by
    exact_mod_cast (show (N/q+1)*q ≤ q+N from by
      rw [add_mul,one_mul,add_comm (N/q*q)]
      exact Nat.add_le_add_left (Nat.div_mul_le_self N q) q)
  calc
    _ ≤ ∑ h ∈ Icc 1 N, F (h%q) := sum_le_sum (fun h _ => hRow h)
    _ ≤ ((N/q+1 : ℕ) : ℝ) * ∑ a ∈ range q, F a := sum_mod_Icc_le hq N F (fun _ => sq_nonneg _)
    _ = (((N/q+1 : ℕ) : ℝ)*(q : ℝ)) * tightRowSquaredWeight n q S := by
      rw [hPeriod,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount (sum_nonneg (fun _ _ => sq_nonneg _))

/-- Across the rows, Cauchy–Schwarz assigns the additive sampling cost
`q + N` to the first factor. -/
theorem tightDifferenceKernel_sq_sum_le_squaredWeight (n N : ℕ) (A : ℕ → Finset ℕ) :
    (∑ h ∈ Icc 1 N, (tightDifferenceKernel n A h)^2) ≤
      4 * tightKernelRowMass n N *
        ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q * tightRowSquaredWeight n q (A q) := by
  let G := regularLongDenominators n
  let w := staticDirichletWidth n
  let d (q : ℕ) := (q : ℝ)+N
  let C := tightKernelRowMass n N
  let L (q h : ℕ) := tightDifferenceRow n q (A q) h
  let V (q h : ℕ) := (w q/d q)*(L q h)^2
  have hw (q : ℕ) : 0 ≤ w q := by unfold w staticDirichletWidth; positivity
  have hd (q : ℕ) (hq : q ∈ G) : 0 < d q :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (regularLongDenominator_pos hq)) (Nat.cast_nonneg N)
  have hC : 0 ≤ C := sum_nonneg (fun q hq => mul_nonneg (hw q) (hd q hq).le)
  have hPt (h : ℕ) : (tightDifferenceKernel n A h)^2 ≤ 4*C*(∑ q ∈ G, V q h) := by
    have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) (r := fun q => w q*L q h)
      (f := fun q => w q*d q) (g := fun q => V q h) G
      (fun q hq => mul_nonneg (hw q) (hd q hq).le)
      (fun q hq => mul_nonneg (div_nonneg (hw q) (hd q hq).le) (sq_nonneg _))
      (fun q hq => le_of_eq (by dsimp only [V]; field_simp [(hd q hq).ne']))
    calc
      _ = 4*(∑ q ∈ G, w q*L q h)^2 := by unfold tightDifferenceKernel; dsimp only [G,w,L]; ring
      _ ≤ 4*(C*(∑ q ∈ G, V q h)) := mul_le_mul_of_nonneg_left hCS (by norm_num)
      _ = _ := by ring
  have hSum (q : ℕ) (hq : q ∈ G) :
      (∑ h ∈ Icc 1 N, V q h) ≤ w q * tightRowSquaredWeight n q (A q) := by
    dsimp only [V]
    rw [← mul_sum]
    calc
      _ ≤ (w q/d q)*(d q * tightRowSquaredWeight n q (A q)) :=
        mul_le_mul_of_nonneg_left (tightDifferenceRow_sq_sum_le n N q
          (regularLongDenominator_pos hq) (A q)) (div_nonneg (hw q) (hd q hq).le)
      _ = _ := by field_simp [(hd q hq).ne']
  calc
    _ ≤ ∑ h ∈ Icc 1 N, 4*C*(∑ q ∈ G, V q h) := sum_le_sum (fun h _ => hPt h)
    _ = 4*C*(∑ q ∈ G, ∑ h ∈ Icc 1 N, V q h) := by rw [← mul_sum,sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hSum) (by positivity)

/-- The high-conductor contraction bounds the kernel's squared mass by
the selected primitive width. -/
theorem tightDifferenceKernel_sq_sum_le_selectedWidth (n N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q) :
    (∑ h ∈ Icc 1 N, (tightDifferenceKernel n A h)^2) ≤
      4 * tightKernelRowMass n N * guardedSelectedWidth n A := by
  apply (tightDifferenceKernel_sq_sum_le_squaredWeight n N A).trans
  apply mul_le_mul_of_nonneg_left _ (by
    unfold tightKernelRowMass
    exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => by unfold staticDirichletWidth; positivity)))
  unfold guardedSelectedWidth
  apply sum_le_sum
  intro q hq
  let : NeZero q := ⟨(regularLongDenominator_pos hq).ne'⟩
  exact mul_le_mul_of_nonneg_left (sum_sq_staticLongHighConductorWeight_le_card (A q) (hA q hq))
    (by unfold staticDirichletWidth; positivity)

/-- The one-sided part of the input seen by the sign of the kernel. -/
noncomputable def signedLagPositivePart (K X : ℝ) : ℝ :=
  if 0 < K then max X 0 else if K < 0 then max (-X) 0 else 0

private theorem mul_le_abs_kernel_mul_signedLagPositivePart (K X : ℝ) :
    X*K ≤ |K| * signedLagPositivePart K X := by
  rcases lt_trichotomy K 0 with h | rfl | h
  · simp only [signedLagPositivePart,ite_eq_right h.not_gt,ite_eq_left h,abs_of_neg h]
    rw [show X*K = (-K)*(-X) by ring]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  · simp [signedLagPositivePart]
  · simp only [signedLagPositivePart,ite_eq_left h,abs_of_pos h]
    rw [mul_comm X K]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) h.le

/-- A one-sided Cauchy–Schwarz bound retaining only input of the same sign
as the kernel. -/
theorem signedLagPairing_le_sqrt (D : Finset ℕ) (K X : ℕ → ℝ) :
    (∑ h ∈ D, X h*K h) ≤ Real.sqrt
      ((∑ h ∈ D, (K h)^2)*(∑ h ∈ D, (signedLagPositivePart (K h) (X h))^2)) := by
  calc
    _ ≤ ∑ h ∈ D, |K h| * signedLagPositivePart (K h) (X h) :=
      sum_le_sum (fun h _ => mul_le_abs_kernel_mul_signedLagPositivePart (K h) (X h))
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq D (fun h => |K h|)
        (fun h => signedLagPositivePart (K h) (X h))

/-- Applies with the true deviation or with any high-pass transform of the
deviation, pointwise on any subfamily of the positive lags. -/
theorem tightDifferencePairing_le_signedLagPositivePart (n N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ regularLongDenominators n, A q ⊆ reducedNumerators q)
    (D : Finset ℕ) (hD : D ⊆ Icc 1 N) (X : ℕ → ℝ) :
    (∑ h ∈ D, X h * tightDifferenceKernel n A h) ≤
      Real.sqrt ((4*tightKernelRowMass n N*guardedSelectedWidth n A) *
        ∑ h ∈ D, (signedLagPositivePart (tightDifferenceKernel n A h) (X h))^2) := by
  apply (signedLagPairing_le_sqrt D (fun h => tightDifferenceKernel n A h) X).trans
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  exact (sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => sq_nonneg _)).trans
    (tightDifferenceKernel_sq_sum_le_selectedWidth n N A hA)

private theorem higherPeakNumerators_subset_reduced (n q : ℕ) :
    sharpGuardedHigherPeakNumerators n q ⊆ reducedNumerators q := by
  classical
  intro a ha
  have hGuarded := ((mem_intermediatePeakNumeratorsWithin n q a _).mp (mem_filter.mp ha).1).1
  exact (mem_filter.mp (mem_filter.mp hGuarded).1).1

/-- The actual main-model deviation obeys the one-sided squared bound
on precisely the lags retained in the genuine signed remainder. -/
theorem tightPrimeDifferenceDeviationSum_le_signedLagPositivePart (n : ℕ) (D : Finset ℕ) :
    let A := sharpGuardedHigherPeakNumerators n
    tightPrimeDifferenceDeviationSum n D ≤
      Real.sqrt ((4*tightKernelRowMass n n*guardedSelectedWidth n A) *
        ∑ h ∈ (Icc 1 n) \ D,
          (signedLagPositivePart (tightDifferenceKernel n A h) (tightPrimeDifferenceDeviation n h))^2) := by
  exact tightDifferencePairing_le_signedLagPositivePart n n (sharpGuardedHigherPeakNumerators n)
    (fun q _ => higherPeakNumerators_subset_reduced n q) _ sdiff_subset
    (tightPrimeDifferenceDeviation n)

end FrozenFarey

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_sq_staticLongHighConductorWeight_le_card
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightDifferenceRow_sq_sum_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightDifferenceKernel_sq_sum_le_squaredWeight
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightDifferenceKernel_sq_sum_le_selectedWidth
#print axioms Goldbach.PrivateResearch.FrozenFarey.tightPrimeDifferenceDeviationSum_le_signedLagPositivePart
