import FrozenThinDirichletCells

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

private theorem energy_variation_on_interval {a b x y : ℝ} {V G : ℝ → ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hG : Continuous G)
    (hD : ∀ t, HasDerivAt V (G t) t) : |V x - V y| ≤ ∫ t in Set.Icc a b, |G t| := by
  have hStep {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u ≤ v) :
      |V v - V u| ≤ ∫ t in Set.Icc a b, |G t| := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
      (fun t _ => hD t) (hG.intervalIntegrable u v)
    calc
      _ = ‖∫ t in u..v, G t‖ := by rw [hFTC, Real.norm_eq_abs]
      _ ≤ ∫ t in u..v, ‖G t‖ := intervalIntegral.norm_integral_le_integral_norm huv
      _ = ∫ t in Set.Icc u v, |G t| := by
        rw [intervalIntegral.integral_of_le huv, integral_Icc_eq_integral_Ioc]
        simp only [Real.norm_eq_abs]
      _ ≤ _ := setIntegral_mono_set hG.abs.continuousOn.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc hu.1 hv.2))
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm]
    exact hStep hx hy hxy
  · exact hStep hy hx hyx

private theorem frozenCubePrimeLogSeries_derivative_chebyshev (n : ℕ) (hn : 0 < n) :
    ∃ G : ℝ → ℝ, Continuous G ∧
      (∀ t, HasDerivAt (fun x => ‖frozenCubePrimeLogSeries n x‖ ^ 2) (G t) t) ∧
      (∫ t in Set.Icc (0 : ℝ) 1, |G t|) ≤
        (4 * Real.pi * n) * (Real.log 4 * n * Real.log n) := by
  let P := cubeRetainedPrimes n
  let c (p : ℕ) := (Real.log (p : ℝ) : ℂ)
  let G := polynomialEnergyDerivative P c
  refine ⟨G, continuous_polynomialEnergyDerivative P c, ?_, ?_⟩
  · simpa only [P, c, frozenCubePrimeLogSeries_eq_retained] using hasDerivAt_polynomial_energy P c
  · have hBand (p : ℕ) (hp : p ∈ P) : p ≤ n :=
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    have hCoeff : (∑ p ∈ P, ‖c p‖ ^ 2) ≤ Real.log 4 * n * Real.log n := by
      have h := frozenCubePrimeLogSeries_energy_chebyshev n
      rw [← intervalIntegral.integral_of_le zero_le_one] at h
      simp_rw [frozenCubePrimeLogSeries_eq_retained, residualPolynomial_eq_sum,
        finite_polynomial_parseval] at h
      exact h
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact (polynomial_energy_variation_le hn P c hBand).trans
      (mul_le_mul_of_nonneg_left hCoeff (by positivity))

private theorem dirichletCell_variation_sum_le {M : ℕ} (Z : Finset (ℕ × ℕ))
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    {W : ℝ} (hW₀ : 0 ≤ W)
    (hW : ∀ z ∈ Z, 2 / (((M : ℝ) + 1) * (z.1 : ℝ)) ≤ W)
    {V G : ℝ → ℝ} (hV : Continuous V) (hG : Continuous G)
    (hD : ∀ t, HasDerivAt V (G t) t) :
    (∑ z ∈ Z, ∫ t in dirichletCell M z, |V t - V ((z.2 : ℝ) / z.1)|) ≤
      2 * W * ∫ t in Set.Icc (0 : ℝ) 1, |G t| := by
  let E := Set.Icc (0 : ℝ) 1
  have hCell (z : ℕ × ℕ) :
      dirichletCell M z = Set.Icc ((z.2 : ℝ) / z.1 - 1 / (((M : ℝ) + 1) * z.1))
        ((z.2 : ℝ) / z.1 + 1 / (((M : ℝ) + 1) * z.1)) := by
    ext t
    simp only [dirichletCell, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  have hIn (z : ℕ × ℕ) (hz : z ∈ Z) : dirichletCell M z ⊆ E := by
    obtain ⟨hq,_,ha,halt,_⟩ := hZ z hz
    have hqR : 0 < (z.1 : ℝ) := Nat.cast_pos.mpr hq
    have hρ : 1 / (((M : ℝ) + 1) * z.1) ≤ 1 / (z.1 : ℝ) :=
      one_div_le_one_div_of_le hqR (by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ (M : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg M)) hqR.le))
    have hL : 1 / (z.1 : ℝ) ≤ (z.2 : ℝ) / z.1 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) hqR.le
    have hR : (z.2 : ℝ) / z.1 + 1 / (z.1 : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hqR]
      exact_mod_cast Nat.succ_le_of_lt halt
    rw [hCell]
    intro t ht
    exact ⟨by linarith only [ht.1,hρ,hL], by linarith only [ht.2,hρ,hR]⟩
  have hOne (z : ℕ × ℕ) (hz : z ∈ Z) :
      (∫ t in dirichletCell M z, |V t - V ((z.2 : ℝ) / z.1)|) ≤
        W * ∫ t in dirichletCell M z, |G t| := by
    have hqR : 0 < (z.1 : ℝ) := Nat.cast_pos.mpr (hZ z hz).1
    let a := (z.2 : ℝ) / z.1
    let r := 1 / (((M : ℝ) + 1) * (z.1 : ℝ))
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hEq : dirichletCell M z = Set.Icc (a-r) (a+r) := hCell z
    rw [hEq]
    have hLength : volume.real (Set.Icc (a-r) (a+r)) ≤ W := by
      rw [Real.volume_real_Icc_of_le (by linarith only [hr])]
      have he : a + r - (a - r) = 2 / (((M : ℝ) + 1) * (z.1 : ℝ)) := by dsimp [r]; ring
      rw [he]
      exact hW z hz
    have hInt : 0 ≤ ∫ t in Set.Icc (a-r) (a+r), |G t| :=
      setIntegral_nonneg measurableSet_Icc (fun _ _ => abs_nonneg _)
    calc
      _ ≤ ∫ _t in Set.Icc (a-r) (a+r), (∫ s in Set.Icc (a-r) (a+r), |G s|) := by
        apply setIntegral_mono_on ((hV.sub continuous_const).abs.continuousOn.integrableOn_Icc)
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        intro t ht
        exact energy_variation_on_interval ht ⟨by linarith only [hr],by linarith only [hr]⟩ hG hD
      _ = volume.real (Set.Icc (a-r) (a+r)) * (∫ t in Set.Icc (a-r) (a+r), |G t|) := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hLength hInt
  have hPrimitive (z : ℕ × ℕ) (hz : z ∈ Z) :
      0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
    obtain ⟨h1,h2,_,h3,h4⟩ := hZ z hz
    exact ⟨h1,h2,h3.le,h4⟩
  have hSum : (∑ z ∈ Z, ∫ t in dirichletCell M z, |G t|) ≤ 2 * ∫ t in E, |G t| := by
    have h := dirichletCell_energy_sum_le_two Z hPrimitive E (fun t => abs_nonneg _)
      hG.abs.continuousOn.integrableOn_Icc
    exact (sum_congr rfl (fun z hz => by rw [Set.inter_eq_right.mpr (hIn z hz)])).symm.le.trans h
  calc
    _ ≤ ∑ z ∈ Z, W * ∫ t in dirichletCell M z, |G t| := sum_le_sum hOne
    _ = W * (∑ z ∈ Z, ∫ t in dirichletCell M z, |G t|) := (mul_sum ..).symm
    _ ≤ W * (2 * ∫ t in E, |G t|) := mul_le_mul_of_nonneg_left hSum hW₀
    _ = _ := by ring

/-- Freeze the actual squared spectrum at each reduced rational center. The
bound is independent of the selected weights inside the cells. -/
theorem frozen_dirichlet_cells_center_variation_le {n M : ℕ} (hn : 0 < n)
    (Z : Finset (ℕ × ℕ))
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    {W : ℝ} (hW₀ : 0 ≤ W) (hW : ∀ z ∈ Z, 2 / (((M : ℝ) + 1) * (z.1 : ℝ)) ≤ W) :
    (∑ z ∈ Z, ∫ t in dirichletCell M z,
      |‖frozenCubePrimeLogSeries n t‖ ^ 2 -
        ‖frozenCubePrimeLogSeries n ((z.2 : ℝ) / z.1)‖ ^ 2|) ≤
      (2 * W) * ((4 * Real.pi * n) * (Real.log 4 * n * Real.log n)) := by
  obtain ⟨G,hG,hD,hVar⟩ := frozenCubePrimeLogSeries_derivative_chebyshev n hn
  have hV : Continuous (fun t => ‖frozenCubePrimeLogSeries n t‖ ^ 2) :=
    continuous_iff_continuousAt.mpr (fun t => (hD t).continuousAt)
  exact (dirichletCell_variation_sum_le Z hZ hW₀ hW hV hG hD).trans
    (mul_le_mul_of_nonneg_left hVar (by positivity))


/-- On the n-scale cells with denominators larger than n/P, the full
error in freezing the true energy at the center is only O(P log n). -/
theorem frozen_large_dirichlet_centers_variation_le {n P : ℕ}
    (hn : 0 < n) (hP : 0 < P) (hPn : P ≤ n) (Z : Finset (ℕ × ℕ))
    (hZ : ∀ z ∈ Z, n / P < z.1 ∧ z.1 ≤ n ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1) :
    (∑ z ∈ Z, ∫ t in dirichletCell n z,
      |‖frozenCubePrimeLogSeries n t‖ ^ 2 -
        ‖frozenCubePrimeLogSeries n ((z.2 : ℝ) / z.1)‖ ^ 2|) ≤
      (16 * Real.pi * Real.log 4) * (P : ℝ) * Real.log n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPR : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hY : 1 ≤ n / P := (Nat.le_div_iff_mul_le hP).mpr (by simpa only [one_mul] using hPn)
  let W := 2 * (P : ℝ) / (n : ℝ) ^ (2 : ℕ)
  have hPrimitive (z : ℕ × ℕ) (hz : z ∈ Z) :
      0 < z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1 := by
    obtain ⟨hqL,hqn,ha,hcop⟩ := hZ z hz
    have hq1 := hY.trans_lt hqL
    have ha1 : 1 ≤ z.2 := by
      by_contra! h
      have ha0 : z.2 = 0 := by omega
      have hq : z.1 = 1 := by simpa [ha0] using hcop
      omega
    have halt : z.2 < z.1 := by
      by_contra! h
      have he : z.2 = z.1 := le_antisymm ha h
      have hq : z.1 = 1 := by simpa [he] using hcop
      omega
    exact ⟨zero_lt_one.trans hq1,hqn,ha1,halt,hcop⟩
  have hW (z : ℕ × ℕ) (hz : z ∈ Z) :
      2 / (((n : ℝ) + 1) * (z.1 : ℝ)) ≤ W := by
    have hqR : 0 < (z.1 : ℝ) := Nat.cast_pos.mpr (hPrimitive z hz).1
    have hqP : (n : ℝ) < (z.1 : ℝ) * (P : ℝ) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul hP).mp (hZ z hz).1
    have hp : (n : ℝ) ^ (2 : ℕ) ≤ (P : ℝ) * (((n : ℝ) + 1) * (z.1 : ℝ)) := by
      calc
        _ = (n : ℝ) * n := pow_two _
        _ ≤ ((z.1 : ℝ) * P) * n := mul_le_mul_of_nonneg_right hqP.le hnR.le
        _ ≤ ((z.1 : ℝ) * P) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = _ := by ring
    dsimp only [W]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ 2 * ((P : ℝ) * (((n : ℝ) + 1) * (z.1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = _ := by ring
  have h := frozen_dirichlet_cells_center_variation_le hn Z hPrimitive
    (W := W) (by dsimp [W]; positivity) hW
  refine h.trans_eq ?_
  dsimp only [W]
  field_simp [hnR.ne']
  ring

/-- All remaining long denominators allow freezing at the center with an
arbitrary n / (1 + log n)^2 error budget. -/
theorem eventually_frozen_large_dirichlet_centers_variation_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let P := (Nat.log 2 (n + 2)) ^ 4
      ∀ Z : Finset (ℕ × ℕ),
        (∀ z ∈ Z, n / P < z.1 ∧ z.1 ≤ n ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1) →
        (∑ z ∈ Z, ∫ t in dirichletCell n z,
          |‖frozenCubePrimeLogSeries n t‖ ^ 2 -
            ‖frozenCubePrimeLogSeries n ((z.2 : ℝ) / z.1)‖ ^ 2|) ≤
          ε * (n : ℝ) / (1 + Real.log n) ^ (2 : ℕ) := by
  let C : ℝ := 4096 * Real.pi * Real.log 4
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hG := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hNat).eventually_ge_atTop (C / ε)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_logScale_le_rpow (ε := 1 / 14) (a := 1 / 4) (by norm_num) (by norm_num),
    hG] with n hn hLog hGrowth
  intro P Z hZ
  let k := Nat.log 2 (n + 2)
  let L := 1 + Real.log (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₂ : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hlog₀ := Real.log_natCast_nonneg n
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLogL : Real.log (n : ℝ) ≤ L := le_add_of_nonneg_left zero_le_one
  have hk₁ : 1 ≤ k := by
    apply Nat.le_log_of_pow_le (by decide : (1 : ℕ) < 2)
    simp
  have hP : 0 < P := pow_pos (zero_lt_one.trans_le hk₁) 4
  have hkL : (k : ℝ) ≤ 4 * L := by
    have he : (2 : ℝ) ^ k ≤ (n : ℝ) + 2 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
    have hle := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at hle
    have hL₂ := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2)
      (show (n : ℝ) + 2 ≤ 2 * n by linarith only [hn₂])
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnR.ne'] at hL₂
    have hlb : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hub : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hMult := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (α := ℝ) k)
    dsimp only [L]
    linarith only [hle,hL₂,hMult,hub,hlog₀]
  have hPcast : (P : ℝ) = (k : ℝ) ^ (4 : ℕ) := by exact_mod_cast (show P = k ^ 4 from rfl)
  have hPbound : (P : ℝ) ≤ 256 * L ^ (4 : ℕ) := by
    rw [hPcast]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hkL 4).trans_eq ?_
    rw [mul_pow]
    norm_num
  have hPn : P ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [hPcast]
    have hkR : (k : ℝ) ≤ (n : ℝ) ^ (1 / 14 : ℝ) := by
      have hh : 4 * L ≤ (n : ℝ) ^ (1 / 14 : ℝ) := by linarith only [hLog]
      exact hkL.trans hh
    calc
      _ ≤ ((n : ℝ) ^ (1 / 14 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hkR 4
      _ = (n : ℝ) ^ (2 / 7 : ℝ) := by rw [← Real.rpow_mul_natCast hnR.le]; norm_num
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
      _ = _ := Real.rpow_one _
  have hLpower : L ^ (7 : ℕ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hLn : L ≤ (n : ℝ) ^ (1 / 14 : ℝ) := by
      linarith only [hLog, Real.rpow_nonneg hnR.le (1 / 14)]
    calc
      _ ≤ ((n : ℝ) ^ (1 / 14 : ℝ)) ^ (7 : ℕ) := pow_le_pow_left₀ hL.le hLn 7
      _ = _ := by rw [← Real.rpow_mul_natCast hnR.le]; norm_num
  have hEt := frozen_large_dirichlet_centers_variation_le (zero_lt_one.trans_le (by omega : 1 ≤ n))
    hP hPn Z hZ
  have hConst : C ≤ (n : ℝ) ^ (1 / 2 : ℝ) * ε := (div_le_iff₀ hε).mp hGrowth
  calc
    _ ≤ (16 * Real.pi * Real.log 4) * (P : ℝ) * Real.log n := hEt
    _ ≤ (16 * Real.pi * Real.log 4) * (256 * L ^ (4 : ℕ)) * L :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPbound (by positivity)) hLogL hlog₀ (by positivity)
    _ = C * L ^ (5 : ℕ) := by dsimp [C]; ring
    _ ≤ ε * (n : ℝ) / L ^ (2 : ℕ) := by
      apply (le_div_iff₀ (pow_pos hL 2)).mpr
      calc
        C * L ^ (5 : ℕ) * L ^ (2 : ℕ) = C * L ^ (7 : ℕ) := by ring
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) * ε) * ((n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hConst hLpower (by positivity) (by positivity)
        _ = ε * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = ε * (n : ℝ) := by rw [← Real.rpow_add hnR]; norm_num

/-- Positive center samples on full reduced Dirichlet cells contained in E
are bounded by twice the localized integral and the polynomial variation.
The coefficients may carry arbitrary common angular modulations. -/
theorem dirichlet_polynomial_center_energy_le {M R : ℕ} (hR : 0 < R)
    (Z : Finset (ℕ × ℕ))
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    (E : Set ℝ) (hE : E ⊆ Set.Icc 0 1) (hCell : ∀ z ∈ Z, dirichletCell M z ⊆ E)
    {W : ℝ} (hW₀ : 0 ≤ W) (hW : ∀ z ∈ Z, 2/(((M:ℝ)+1)*z.1) ≤ W)
    (I : Finset ℕ) (c : ℕ → ℂ) (hI : ∀ k ∈ I, k ≤ R) :
    (∑ z ∈ Z, (2/(((M:ℝ)+1)*z.1))*‖residualPolynomial I c ((z.2:ℝ)/z.1)‖^2) ≤
      2*(∫ t in E, ‖residualPolynomial I c t‖^2) +
        (2*W)*(4*Real.pi*R*(∑ k ∈ I, ‖c k‖^2)) := by
  let V (t : ℝ) := ‖residualPolynomial I c t‖^2
  let G := polynomialEnergyDerivative I c
  have hCont : Continuous V := (continuous_finitePolynomial I c).norm.pow 2
  have hInt : IntegrableOn V E volume := hCont.continuousOn.integrableOn_Icc.mono_set hE
  have hPrimitive : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
    intro z hz
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := hZ z hz
    exact ⟨h₁,h₂,h₃.le,h₄⟩
  have hTwo := dirichletCell_energy_sum_le_two Z hPrimitive E (fun t => sq_nonneg _) hInt
  have hVar := dirichletCell_variation_sum_le Z hZ hW₀ hW hCont
    (continuous_polynomialEnergyDerivative I c) (hasDerivAt_polynomial_energy I c)
  have hDer : (∫ t in Set.Icc (0:ℝ) 1, |G t|) ≤ 4*Real.pi*R*(∑ k ∈ I, ‖c k‖^2) := by
    have hi := polynomial_energy_variation_le hR I c hI
    rw [intervalIntegral.integral_of_le zero_le_one,← MeasureTheory.integral_Icc_eq_integral_Ioc] at hi
    exact hi
  calc
    _ ≤ ∑ z ∈ Z, ((∫ t in E ∩ dirichletCell M z, V t) +
        ∫ t in dirichletCell M z, |V t-V ((z.2:ℝ)/z.1)|) := by
      apply sum_le_sum
      intro z hz
      let x := (z.2:ℝ)/z.1
      let r := 1/(((M:ℝ)+1)*z.1)
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hc : dirichletCell M z = Set.Icc (x-r) (x+r) := by
        ext t
        simp only [dirichletCell,Set.mem_ofPred_eq,Set.mem_Icc,abs_le,x,r]
        constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith only [ha,hb]
      have hEcont : Continuous (fun t => |V t - V x|) := (hCont.sub continuous_const).abs
      have hEint : IntegrableOn (fun t => |V t - V x|) (Set.Icc (x-r) (x+r)) volume :=
        hEcont.integrableOn_Icc
      rw [Set.inter_eq_right.mpr (hCell z hz),hc,← integral_add
        (f:=V) (g:=fun t => |V t - V x|) hCont.integrableOn_Icc hEint]
      have he : 2/(((M:ℝ)+1)*z.1)*V x =
          ∫ _t in Set.Icc (x-r) (x+r), V x := by
        rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith only [hr])]
        dsimp only [r]
        ring
      change 2/(((M:ℝ)+1)*z.1)*V x ≤ _
      rw [he]
      apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (hCont.add hEcont).integrableOn_Icc measurableSet_Icc
      intro t _
      change V x ≤ V t + |V t - V x|
      linarith only [neg_le_abs (V t-V x)]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add hTwo (hVar.trans (mul_le_mul_of_nonneg_left hDer (by positivity)))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozen_dirichlet_cells_center_variation_le
#print axioms Goldbach.PrivateResearch.eventually_frozen_large_dirichlet_centers_variation_le
#print axioms Goldbach.PrivateResearch.dirichlet_polynomial_center_energy_le
