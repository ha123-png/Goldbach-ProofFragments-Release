import CenteredFejerCoefficients
import FejerTriangularModelBudget
import NearRootFejerSeparation

open Filter Finset

namespace Goldbach.PrivateResearch

private theorem centeredFejerBaseCoeff_neg_edge (M : ℕ) (k : ℤ) :
    centeredFejerBaseCoeff M (-k) = centeredFejerBaseCoeff M k := by
  simp only [centeredFejerBaseCoeff_eq_triangle, Int.cast_neg, abs_neg]

theorem centeredFejerPowerCoeff_neg (M r : ℕ) (h : ℤ) :
    centeredFejerPowerCoeff M r (-h) = centeredFejerPowerCoeff M r h := by
  induction r generalizing h with
  | zero => simp [centeredFejerPowerCoeff]
  | succ r ih =>
    let f (k : ℤ) := centeredFejerBaseCoeff M k * centeredFejerPowerCoeff M r (h + k)
    have hNeg (k : ℤ) (hk : k ∈ fejerModes M) : -k ∈ fejerModes M := by
      simp only [fejerModes, mem_Icc] at hk ⊢
      omega
    have hImg : (fejerModes M).image Neg.neg = fejerModes M := by
      ext k
      constructor
      · rintro hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact hNeg i hi
      · intro hk
        exact mem_image.mpr ⟨-k, hNeg k hk, neg_neg k⟩
    change (∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k *
      centeredFejerPowerCoeff M r (-h + k)) = ∑ k ∈ fejerModes M, f k
    calc
      _ = ∑ k ∈ fejerModes M, f (-k) := by
        apply sum_congr rfl
        intro k _
        simp only [f, centeredFejerBaseCoeff_neg_edge]
        rw [show -h + k = -(h + -k) by ring, ih]
      _ = ∑ k ∈ (fejerModes M).image Neg.neg, f k :=
        (sum_image (fun _ _ _ _ he => neg_injective he)).symm
      _ = _ := by rw [hImg]

private theorem centeredFejerBaseCoeff_le_of_left_edge (M D : ℕ) (k : ℤ)
    (hk : k ≤ 1 - (M : ℤ) + (D : ℤ)) :
    centeredFejerBaseCoeff M k ≤ ((D : ℝ) + 1) / (M : ℝ)^2 := by
  have hkR : (k : ℝ) ≤ 1 - (M : ℝ) + (D : ℝ) := by exact_mod_cast hk
  rw [centeredFejerBaseCoeff_eq_triangle]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine max_le (by positivity) ?_
  linarith only [hkR, neg_le_abs (k : ℝ)]

/-- Each convolution restricts the base mode to an interval of length at most
`D+1` whose base coefficient is at most `(D+1)/M^2`. -/
private theorem centeredFejerPowerCoeff_le_of_right_edge (M r D : ℕ) (h : ℤ)
    (hh : ((r + 1 : ℕ) : ℤ) * ((M : ℤ) - 1) - (D : ℤ) ≤ h) :
    centeredFejerPowerCoeff M (r + 1) h ≤
      ((D : ℝ) + 1) ^ (2 * r + 1) / (M : ℝ) ^ (2 * r + 2) := by
  induction r generalizing h with
  | zero =>
    have hNeg : -h ≤ 1 - (M : ℤ) + (D : ℤ) := by
      norm_num at hh
      omega
    simpa only [Nat.mul_zero, zero_add, pow_one, centeredFejerPowerCoeff_one,
      centeredFejerBaseCoeff_neg_edge] using centeredFejerBaseCoeff_le_of_left_edge M D (-h) hNeg
  | succ r ih =>
    let K : ℤ := (M : ℤ) - 1
    let B : ℤ := ((r + 1 : ℕ) : ℤ) * K
    let I := Icc (-K) (-K + (D : ℤ))
    let T := fejerModes M ∩ I
    have hh' : B + K - (D : ℤ) ≤ h := by
      simpa only [B, K, Nat.cast_succ, add_mul, one_mul] using hh
    have hLow (k : ℤ) (hk : k ∈ fejerModes M) : -K ≤ k := by
      have := (mem_Icc.mp hk).1
      dsimp only [K]
      omega
    have hHigh (k : ℤ) (hk : k ∈ T) : k ≤ 1 - (M : ℤ) + (D : ℤ) := by
      have := (mem_Icc.mp (mem_inter.mp hk).2).2
      dsimp only [K] at this
      omega
    have hZero (k : ℤ) (hk : k ∈ fejerModes M) (hkT : k ∉ T) :
        centeredFejerPowerCoeff M (r + 1) (h + k) = 0 := by
      apply centeredFejerPowerCoeff_zero_outside
      apply lt_of_lt_of_le _ (le_abs_self (h + k))
      change B < h + k
      have hkHi : ¬ k ≤ -K + (D : ℤ) := fun hLe =>
        hkT (mem_inter.mpr ⟨hk, mem_Icc.mpr ⟨hLow k hk, hLe⟩⟩)
      omega
    have hCardI : I.card = D + 1 := by
      change (Icc (-K) (-K + (D : ℤ))).card = D + 1
      rw [Int.card_Icc, show -K + (D : ℤ) + 1 - -K = ((D + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
    have hCard : (T.card : ℝ) ≤ (D : ℝ) + 1 := by
      have hNat := (card_le_card (inter_subset_right : T ⊆ I)).trans hCardI.le
      exact_mod_cast hNat
    let L := (D : ℝ) + 1
    let P := L / (M : ℝ)^2 *
      (L ^ (2 * r + 1) / (M : ℝ) ^ (2 * r + 2))
    have hP : 0 ≤ P := by dsimp only [P, L]; positivity
    change (∑ k ∈ fejerModes M, centeredFejerBaseCoeff M k *
      centeredFejerPowerCoeff M (r + 1) (h + k)) ≤ _
    calc
      _ = ∑ k ∈ T, centeredFejerBaseCoeff M k * centeredFejerPowerCoeff M (r + 1) (h + k) := by
        symm
        exact sum_subset inter_subset_left (fun k hk hkT => by rw [hZero k hk hkT, mul_zero])
      _ ≤ ∑ _k ∈ T, P := by
        apply sum_le_sum
        intro k hk
        have hkLow := hLow k (mem_inter.mp hk).1
        have hkStep : B - (D : ℤ) ≤ h + k := by omega
        exact mul_le_mul (centeredFejerBaseCoeff_le_of_left_edge M D k (hHigh k hk))
          (ih (h + k) hkStep) (centeredFejerPowerCoeff_nonneg M (r + 1) _)
          (by dsimp only [L]; positivity)
      _ ≤ L * P := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCard hP
      _ = _ := by
        dsimp only [P, L]
        rw [div_mul_div_comm, ← pow_add, ← mul_div_assoc, ← pow_succ', ← pow_succ']
        congr 2
        omega

/-- The centered moment decays polynomially in its distance from either
endpoint. The exponent is one less than twice the power of the Fejér kernel. -/
theorem centeredFejerPowerCoeff_le_of_outer_edge (M r D : ℕ) (h : ℤ)
    (hh : ((r + 1 : ℕ) : ℤ) * ((M : ℤ) - 1) - (D : ℤ) ≤ |h|) :
    centeredFejerPowerCoeff M (r + 1) h ≤
      ((D : ℝ) + 1) ^ (2 * r + 1) / (M : ℝ) ^ (2 * r + 2) := by
  have hEq : centeredFejerPowerCoeff M (r + 1) |h| = centeredFejerPowerCoeff M (r + 1) h := by
    by_cases hPos : 0 ≤ h
    · rw [abs_of_nonneg hPos]
    · rw [abs_of_nonpos (by omega : h ≤ 0), centeredFejerPowerCoeff_neg]
  rw [← hEq]
  exact centeredFejerPowerCoeff_le_of_right_edge M r D |h| hh

/-- The grid centers are the selected set used in the packet weight. -/
theorem fejerPow64_moment_norm_le_of_outer_edge (M D : ℕ) (J : Finset ℕ) (h : ℤ)
    (hh : 64 * ((M : ℤ) - 1) - (D : ℤ) ≤ |h|) :
    ‖intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h‖ ≤
      (J.card : ℝ) * ((D : ℝ) + 1)^127 / (M : ℝ)^128 := by
  have hCoeff := centeredFejerPowerCoeff_le_of_outer_edge M 63 D h (by simpa using hh)
  rw [intervalWeightFourierMoment_shiftedFejerPower_eq_coeff, norm_mul,
    Complex.norm_of_nonneg (centeredFejerPowerCoeff_nonneg M 64 h)]
  have hJ : ‖∑ j ∈ J, integerFourierPhase h ((j : ℝ) / (M : ℝ))‖ ≤ (J.card : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [integerFourierPhase, Complex.norm_exp_ofReal_mul_I, sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ (((D : ℝ) + 1)^127 / (M : ℝ)^128) * (J.card : ℝ) :=
      mul_le_mul hCoeff hJ (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The two ends of the finite Fourier band, each of width at most `D+1`. -/
noncomputable def fejerPow64OuterShell (M D : ℕ) : Finset ℤ :=
  let B : ℤ := 64 * ((M : ℤ) - 1)
  (Icc (-B) B).filter (fun h => B - (D : ℤ) ≤ |h|)

theorem fejerPow64OuterShell_card_le (M D : ℕ) :
    (fejerPow64OuterShell M D).card ≤ 2 * (D + 1) := by
  let B : ℤ := 64 * ((M : ℤ) - 1)
  let L := Icc (-B) (-B + (D : ℤ))
  let R := Icc (B - (D : ℤ)) B
  have hSub : fejerPow64OuterShell M D ⊆ L ∪ R := by
    intro h hh
    obtain ⟨hBand, hEdge⟩ := mem_filter.mp hh
    obtain ⟨hLow, hHigh⟩ := mem_Icc.mp hBand
    change B - (D : ℤ) ≤ |h| at hEdge
    by_cases hPos : 0 ≤ h
    · rw [abs_of_nonneg hPos] at hEdge
      exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨hEdge, hHigh⟩))
    · rw [abs_of_nonpos (by omega : h ≤ 0)] at hEdge
      exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hLow, by omega⟩))
  have hL : L.card = D + 1 := by
    dsimp only [L]
    rw [Int.card_Icc, show -B + (D : ℤ) + 1 - -B = ((D + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  have hR : R.card = D + 1 := by
    dsimp only [R]
    rw [Int.card_Icc, show B + 1 - (B - (D : ℤ)) = ((D + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  calc
    _ ≤ (L ∪ R).card := card_le_card hSub
    _ ≤ L.card + R.card := card_union_le _ _
    _ = _ := by rw [hL, hR]; omega

/-- An arbitrary bounded lag sequence can be tested on the outer shell. -/
theorem fejerPow64_outer_shell_pair_norm_sum_le {M D : ℕ} (hM : 0 < M)
    (J : Finset ℕ) (hJ : J ⊆ range M) (S : Finset ℤ) (hS : S ⊆ fejerPow64OuterShell M D)
    (E : ℤ → ℂ) {A : ℝ} (hA : 0 ≤ A) (hE : ∀ h ∈ S, ‖E h‖ ≤ A) :
    (∑ h ∈ S, ‖intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * E h‖) ≤
      2 * ((D : ℝ) + 1)^128 / (M : ℝ)^127 * A := by
  have hJR : (J.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast (card_le_card hJ).trans (card_range M).le
  have hC : (S.card : ℝ) ≤ 2 * ((D : ℝ) + 1) := by
    have hc := (card_le_card hS).trans (fejerPow64OuterShell_card_le M D)
    exact_mod_cast hc
  let L := (D : ℝ) + 1
  have hTerm (h : ℤ) (hh : h ∈ S) :
      ‖intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h‖ ≤
        L^127 / (M : ℝ)^127 := by
    have hEdge := (mem_filter.mp (hS hh)).2
    calc
      _ ≤ (J.card : ℝ) * L^127 / (M : ℝ)^128 :=
        fejerPow64_moment_norm_le_of_outer_edge M D J h hEdge
      _ ≤ (M : ℝ) * L^127 / (M : ℝ)^128 := by gcongr
      _ = _ := by
        have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        rw [pow_succ (M : ℝ) 127, mul_comm ((M : ℝ)) _, div_mul_eq_div_div_swap,
          mul_div_cancel_right₀ _ hMR]
  calc
    _ ≤ ∑ _h ∈ S, (L^127 / (M : ℝ)^127) * A := by
      apply sum_le_sum
      intro h hh
      rw [norm_mul]
      exact mul_le_mul (hTerm h hh) (hE h hh) (norm_nonneg _) (by positivity)
    _ ≤ (2 * L) * ((L^127 / (M : ℝ)^127) * A) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by dsimp only [L]; ring


/-- In each direction the number of outermost grid lags is
`floor (n^β)` once this quantity is at least one. -/
noncomputable def packetFejerOuterDepth (n : ℕ) (β : ℝ) : ℕ :=
  ⌊(n : ℝ)^β⌋₊ - 1

/-- The selected-grid Fejér moments alone pay for the outer strip when the
pointwise bound on the lag sequence is polynomial with the stated exponent. -/
theorem eventually_packet_fejerPow64_outer_shell_le {K β γ ε : ℝ}
    (hK : 0 < K) (hβ : 0 ≤ β) (hγ : 128 * β + γ - 6477/100 < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (S : Finset ℤ) (E : ℤ → ℂ),
      let M := packetFejerMesh n
      let D := packetFejerOuterDepth n β
      J ⊆ range M → S ⊆ fejerPow64OuterShell M D →
      (∀ h ∈ S, ‖E h‖ ≤ K*(n:ℝ)^γ) →
      (∑ h ∈ S, ‖intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * E h‖) ≤
        ε*(n:ℝ)/(1+Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_const_rpow_le_log_budget (K := 2*K) (by positivity) hγ hε]
    with n hn hPay J S E M D hJ hS hE
  let x : ℝ := n
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hD : (D : ℝ) + 1 ≤ x^β := by
    have hFloor : 1 ≤ ⌊x^β⌋₊ := Nat.le_floor (Real.one_le_rpow hx1 hβ)
    change (↑(⌊x^β⌋₊ - 1) : ℝ) + 1 ≤ x^β
    rw [Nat.cast_sub hFloor, Nat.cast_one, sub_add_cancel]
    exact Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hM : x^(51/100:ℝ) ≤ (M:ℝ) := (rpow_lt_packetFejerMesh n).le
  have hD₀ : 0 ≤ (D : ℝ) + 1 := add_nonneg (Nat.cast_nonneg D) zero_le_one
  have hDPow := pow_le_pow_left₀ hD₀ hD (128 : ℕ)
  have hMPow := pow_le_pow_left₀ (Real.rpow_nonneg hx.le (51/100)) hM (127 : ℕ)
  have hRatio : 2 * ((D : ℝ) + 1)^128 / (M : ℝ)^127 ≤ 2*x^(128*β - 6477/100) := by
    calc
      _ ≤ 2*(x^β)^128 / (x^(51/100:ℝ))^127 := by
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hDPow (by norm_num))
          (by positivity) hMPow
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx.le β 128, ← Real.rpow_mul_natCast hx.le (51/100) 127,
          mul_div_assoc, ← Real.rpow_sub hx]
        congr 2
        push_cast
        ring
  calc
    _ ≤ (2 * ((D : ℝ) + 1)^128 / (M : ℝ)^127) * (K*x^γ) :=
      fejerPow64_outer_shell_pair_norm_sum_le (packetFejerMesh_pos n) J hJ S hS E (by positivity) hE
    _ ≤ (2*x^(128*β - 6477/100)) * (K*x^γ) := mul_le_mul_of_nonneg_right hRatio (by positivity)
    _ = (2*K)*x^(128*β + γ - 6477/100) := by
      rw [show 128*β + γ - 6477/100 = (128*β - 6477/100) + γ by ring, Real.rpow_add hx]
      ring
    _ ≤ _ := hPay

/-- A square-root-width outer strip can be paid for even under
the crude pointwise bound `K * n^γ` for any `γ < 1.77`. -/
theorem eventually_packet_fejerPow64_outer_sqrt_shell_le {K γ ε : ℝ}
    (hK : 0 < K) (hγ : γ < 177/100) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (S : Finset ℤ) (E : ℤ → ℂ),
      let M := packetFejerMesh n
      let D := packetFejerOuterDepth n (1/2)
      J ⊆ range M → S ⊆ fejerPow64OuterShell M D →
      (∀ h ∈ S, ‖E h‖ ≤ K*(n:ℝ)^γ) →
      (∑ h ∈ S, ‖intervalWeightFourierMoment (shiftedFejerPowerSum M J 64) h * E h‖) ≤
        ε*(n:ℝ)/(1+Real.log n)^2 :=
  eventually_packet_fejerPow64_outer_shell_le (β := 1/2) hK (by norm_num) (by linarith) hε

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.centeredFejerPowerCoeff_le_of_outer_edge
#print axioms Goldbach.PrivateResearch.fejerPow64_outer_shell_pair_norm_sum_le
#print axioms Goldbach.PrivateResearch.eventually_packet_fejerPow64_outer_sqrt_shell_le
