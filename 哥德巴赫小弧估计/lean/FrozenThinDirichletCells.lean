import FrozenFareyMeanBudget
import PrimitivePrimePairCancellation
import PolynomialEnergyVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- A small-measure part of an interval costs its share of the energy
plus that share of the integrated variation. -/
theorem thin_interval_energy_le {a b η : ℝ} (hab : a < b)
    {S : Set ℝ} (hS : MeasurableSet S) (hSub : S ⊆ Set.Icc a b)
    (hSize : volume.real S ≤ η * (b - a))
    {V G : ℝ → ℝ} (hV : Continuous V) (hV₀ : ∀ t, 0 ≤ V t)
    (hG : Continuous G) (hD : ∀ t, HasDerivAt V (G t) t) :
    (∫ t in S, V t) ≤ η * ((∫ t in Set.Icc a b, V t) +
      (b - a) * ∫ t in Set.Icc a b, |G t|) := by
  let T := ∫ t in Set.Icc a b, |G t|
  let J := ∫ t in Set.Icc a b, V t
  have hT : 0 ≤ T := setIntegral_nonneg measurableSet_Icc (fun t _ => abs_nonneg _)
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Icc (fun t _ => hV₀ t)
  have hStep {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
      |V y - V x| ≤ T := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := x) (b := y) (fun t _ => hD t) (hG.intervalIntegrable x y)
    calc
      _ = ‖∫ t in x..y, G t‖ := by rw [hFTC, Real.norm_eq_abs]
      _ ≤ ∫ t in x..y, ‖G t‖ := intervalIntegral.norm_integral_le_integral_norm hxy
      _ = ∫ t in Set.Icc x y, |G t| := by
        rw [intervalIntegral.integral_of_le hxy, integral_Icc_eq_integral_Ioc]
        simp only [Real.norm_eq_abs]
      _ ≤ T := setIntegral_mono_set hG.abs.continuousOn.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc hx.1 hy.2))
  have hOsc (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
      V x ≤ V y + T := by
    rcases le_total x y with hxy | hyx
    · linarith only [(abs_le.mp (hStep hx hy hxy)).1]
    · linarith only [(abs_le.mp (hStep hy hx hyx)).2]
  have hBound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      V x ≤ (J + (b - a) * T) / (b - a) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => V x)
      (g := fun y => V y + T) hab.le intervalIntegrable_const
      ((hV.add continuous_const).intervalIntegrable a b) (fun y hy => hOsc x y hx hy)
    rw [intervalIntegral.integral_add (hV.intervalIntegrable a b) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at hm
    exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (by simpa only [J, mul_comm (V x)] using hm)
  have hConst : 0 ≤ (J + (b - a) * T) / (b - a) :=
    div_nonneg (add_nonneg hJ (mul_nonneg (sub_nonneg.mpr hab.le) hT)) (sub_nonneg.mpr hab.le)
  calc
    _ ≤ ∫ _t in S, (J + (b - a) * T) / (b - a) := by
      apply setIntegral_mono_on (hV.continuousOn.integrableOn_Icc.mono_set hSub)
        (integrableOn_const ((measure_mono hSub).trans_lt measure_Icc_lt_top).ne) hS
      exact fun t ht => hBound t (hSub ht)
    _ = volume.real S * ((J + (b - a) * T) / (b - a)) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (η * (b - a)) * ((J + (b - a) * T) / (b - a)) :=
      mul_le_mul_of_nonneg_right hSize hConst
    _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]

private theorem dirichletCell_interval (M q a : ℕ) :
    dirichletCell M (q, a) =
      Set.Icc ((a : ℝ) / q - 1 / (((M : ℝ) + 1) * q)) ((a : ℝ) / q + 1 / (((M : ℝ) + 1) * q)) := by
  ext t
  simp only [dirichletCell, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

private theorem dirichletCell_inside_unit {M q a : ℕ} (ha : 1 ≤ a) (haq : a < q) :
    dirichletCell M (q, a) ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [dirichletCell_interval]
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (ha.trans_lt haq))
  have hρ : 1 / (((M : ℝ) + 1) * q) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le hqR (by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ (M : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg M)) hqR.le))
  have hLeft : 1 / (q : ℝ) ≤ (a : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha) hqR.le
  have hRight : (a : ℝ) / q + 1 / (q : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hqR]
    exact_mod_cast Nat.succ_le_of_lt haq
  intro t ht
  exact ⟨by linarith only [ht.1, hρ, hLeft], by linarith only [ht.2, hρ, hRight]⟩

private theorem thin_dirichletCell_energy_le {M q a : ℕ} (hq : 0 < q)
    {η W : ℝ} (hη : 0 ≤ η) (hW : 2 / (((M : ℝ) + 1) * (q : ℝ)) ≤ W)
    {A : Set ℝ} (hA : MeasurableSet A) (hSub : A ⊆ dirichletCell M (q,a))
    (hSize : volume.real A ≤ η * (2 / (((M : ℝ) + 1) * (q : ℝ))))
    {V G : ℝ → ℝ} (hV : Continuous V) (hV₀ : ∀ t, 0 ≤ V t)
    (hG : Continuous G) (hD : ∀ t, HasDerivAt V (G t) t) :
    (∫ t in A, V t) ≤ η * ((∫ t in dirichletCell M (q,a), V t) +
      W * ∫ t in dirichletCell M (q,a), |G t|) := by
  let ρ := 1 / (((M : ℝ) + 1) * (q : ℝ))
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hLen : (a : ℝ) / q + ρ - ((a : ℝ) / q - ρ) = 2 / (((M : ℝ) + 1) * q) := by
    dsimp [ρ]; ring
  have hCell : dirichletCell M (q, a) = Set.Icc ((a : ℝ) / q - ρ) ((a : ℝ) / q + ρ) :=
    dirichletCell_interval M q a
  rw [hCell] at hSub
  rw [← hLen] at hSize
  have h := thin_interval_energy_le (by linarith only [hρ]) hA hSub hSize hV hV₀ hG hD
  rw [← hCell, hLen] at h
  have hG₀ : 0 ≤ ∫ t in dirichletCell M (q,a), |G t| :=
    setIntegral_nonneg (measurable_dirichletCell M (q,a)) (fun t _ => abs_nonneg (G t))
  have hWG := mul_le_mul_of_nonneg_right hW hG₀
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hWG) hη)

/-- Arbitrarily placed thin portions of exact primitive Dirichlet cells have
small true frozen energy, with no fourth-moment input. -/
theorem frozen_thin_dirichlet_cells_energy_le_of_total {n M : ℕ} (hn : 0 < n)
    {K : ℝ} (hK : (∫ t in Set.Ioc (0 : ℝ) 1, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤ K)
    (Z : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Set ℝ)
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    {η W : ℝ} (hη : 0 ≤ η) (hW₀ : 0 ≤ W)
    (hW : ∀ z ∈ Z, 2 / (((M : ℝ) + 1) * (z.1 : ℝ)) ≤ W)
    (hA : ∀ z ∈ Z, MeasurableSet (A z) ∧ A z ⊆ dirichletCell M z ∧
      volume.real (A z) ≤ η * (2 / (((M : ℝ) + 1) * (z.1 : ℝ)))) :
    (∑ z ∈ Z, ∫ t in A z, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
      (2 * η) * (1 + W * (4 * Real.pi * n)) * K := by
  let P := cubeRetainedPrimes n
  let c (k : ℕ) := (Real.log (k : ℝ) : ℂ)
  let V (t : ℝ) := ‖residualPolynomial P c t‖ ^ 2
  let G := polynomialEnergyDerivative P c
  let E := Set.Icc (0 : ℝ) 1
  have hV : Continuous V := (continuous_finitePolynomial P c).norm.pow 2
  have hG : Continuous G := continuous_polynomialEnergyDerivative P c
  have hV₀ (t : ℝ) : 0 ≤ V t := sq_nonneg _
  have hBand (k : ℕ) (hk : k ∈ P) : k ≤ n :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
  have hEV : (∫ t in E, V t) ≤ K := by
    rw [show E = Set.Icc (0 : ℝ) 1 from rfl, integral_Icc_eq_integral_Ioc]
    simpa only [V, P, c, ← frozenCubePrimeLogSeries_eq_retained] using hK
  have hCoeff : (∑ k ∈ P, ‖c k‖ ^ 2) ≤ K := by
    have he : (∫ t in E, V t) = ∑ k ∈ P, ‖c k‖ ^ 2 := by
      rw [show E = Set.Icc (0 : ℝ) 1 from rfl, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      simp_rw [V, residualPolynomial_eq_sum]
      exact finite_polynomial_parseval P c
    rwa [← he]
  have hEG : (∫ t in E, |G t|) ≤ (4 * Real.pi * n) * K := by
    rw [show E = Set.Icc (0 : ℝ) 1 from rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact (polynomial_energy_variation_le hn P c hBand).trans
      (mul_le_mul_of_nonneg_left hCoeff (by positivity))
  have hIn (z : ℕ × ℕ) (hz : z ∈ Z) : dirichletCell M z ⊆ E := by
    rcases z with ⟨q, a⟩
    exact dirichletCell_inside_unit (hZ _ hz).2.2.1 (hZ _ hz).2.2.2.1
  have hPrimitive (z : ℕ × ℕ) (hz : z ∈ Z) :
      0 < z.1 ∧ z.1 ≤ M ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
    obtain ⟨h1,h2,_,h3,h4⟩ := hZ z hz
    exact ⟨h1,h2,h3.le,h4⟩
  have hSumV : (∑ z ∈ Z, ∫ t in dirichletCell M z, V t) ≤ 2 * ∫ t in E, V t := by
    have h := dirichletCell_energy_sum_le_two Z hPrimitive E hV₀ hV.continuousOn.integrableOn_Icc
    exact (sum_congr rfl (fun z hz => by rw [Set.inter_eq_right.mpr (hIn z hz)])).symm.le.trans h
  have hSumG : (∑ z ∈ Z, ∫ t in dirichletCell M z, |G t|) ≤ 2 * ∫ t in E, |G t| := by
    have h := dirichletCell_energy_sum_le_two Z hPrimitive E (fun t => abs_nonneg _) hG.abs.continuousOn.integrableOn_Icc
    exact (sum_congr rfl (fun z hz => by rw [Set.inter_eq_right.mpr (hIn z hz)])).symm.le.trans h
  have hLocal (z : ℕ × ℕ) (hz : z ∈ Z) :
      (∫ t in A z, V t) ≤ η * ((∫ t in dirichletCell M z, V t) +
        W * ∫ t in dirichletCell M z, |G t|) := by
    rcases z with ⟨q,a⟩
    obtain ⟨hMeas, hSub, hSize⟩ := hA (q,a) hz
    exact thin_dirichletCell_energy_le (hZ (q,a) hz).1 hη (hW (q,a) hz)
      hMeas hSub hSize hV hV₀ hG (hasDerivAt_polynomial_energy P c)
  simp_rw [frozenCubePrimeLogSeries_eq_retained]
  change (∑ z ∈ Z, ∫ t in A z, V t) ≤ _
  calc
    _ ≤ ∑ z ∈ Z, η * ((∫ t in dirichletCell M z, V t) + W * ∫ t in dirichletCell M z, |G t|) :=
      sum_le_sum hLocal
    _ = η * ((∑ z ∈ Z, ∫ t in dirichletCell M z, V t) +
        W * ∑ z ∈ Z, ∫ t in dirichletCell M z, |G t|) := by
      simp only [mul_add, mul_sum, sum_add_distrib]
    _ ≤ η * (2 * K +
        W * (2 * ((4 * Real.pi * n) * K))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (hSumV.trans (mul_le_mul_of_nonneg_left hEV (by norm_num)))
        (mul_le_mul_of_nonneg_left (hSumG.trans (mul_le_mul_of_nonneg_left hEG (by norm_num))) hW₀)) hη
    _ = _ := by ring


/-- Arbitrarily placed thin cell portions, with the elementary coefficient budget. -/
theorem frozen_thin_dirichlet_cells_energy_le {n M : ℕ} (hn : 0 < n)
    (Z : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Set ℝ)
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    {η W : ℝ} (hη : 0 ≤ η) (hW₀ : 0 ≤ W)
    (hW : ∀ z ∈ Z, 2 / (((M : ℝ) + 1) * (z.1 : ℝ)) ≤ W)
    (hA : ∀ z ∈ Z, MeasurableSet (A z) ∧ A z ⊆ dirichletCell M z ∧
      volume.real (A z) ≤ η * (2 / (((M : ℝ) + 1) * (z.1 : ℝ)))) :
    (∑ z ∈ Z, ∫ t in A z, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
      (2 * η) * (1 + W * (4 * Real.pi * n)) * (((n : ℝ) + 1) * (Real.log n) ^ 2) :=
  frozen_thin_dirichlet_cells_energy_le_of_total hn (frozenCubePrimeLogSeries_energy_le n)
    Z A hZ hη hW₀ hW hA

/-- The thin-cell budget optimized using the actual prime-log mass. -/
theorem frozen_thin_dirichlet_cells_energy_le_chebyshev {n M : ℕ} (hn : 0 < n)
    (Z : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Set ℝ)
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    {η W : ℝ} (hη : 0 ≤ η) (hW₀ : 0 ≤ W)
    (hW : ∀ z ∈ Z, 2 / (((M : ℝ) + 1) * (z.1 : ℝ)) ≤ W)
    (hA : ∀ z ∈ Z, MeasurableSet (A z) ∧ A z ⊆ dirichletCell M z ∧
      volume.real (A z) ≤ η * (2 / (((M : ℝ) + 1) * (z.1 : ℝ)))) :
    (∑ z ∈ Z, ∫ t in A z, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
      (2 * η) * (1 + W * (4 * Real.pi * n)) * (Real.log 4 * n * Real.log n) :=
  frozen_thin_dirichlet_cells_energy_le_of_total hn (frozenCubePrimeLogSeries_energy_chebyshev n)
    Z A hZ hη hW₀ hW hA

/-- The near-root thin-layer width and occupancy pay an arbitrary
n / (1 + log n)^2 budget for the frozen energy. -/
theorem eventually_frozen_thin_dirichlet_cells_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (Z : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Set ℝ),
      (∀ z ∈ Z, 0 < z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 < z.1 ∧ z.2.Coprime z.1) →
      (∀ z ∈ Z, 2 / (((M : ℝ) + 1) * (z.1 : ℝ)) ≤
        2 * (1 + Real.log n) ^ (8 : ℕ) / (n : ℝ)) →
      (∀ z ∈ Z, MeasurableSet (A z) ∧ A z ⊆ dirichletCell M z ∧
        volume.real (A z) ≤ (1 / (1 + Real.log n) ^ (13 : ℕ)) *
          (2 / (((M : ℝ) + 1) * (z.1 : ℝ)))) →
      (∑ z ∈ Z, ∫ t in A z, ‖frozenCubePrimeLogSeries n t‖ ^ 2) ≤
        ε * (n : ℝ) / (1 + Real.log n) ^ (2 : ℕ) := by
  let K : ℝ := 4 * (1 + 8 * Real.pi)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (K / ε)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hg] with n hn hGrow
  intro M Z A hZ hW hA
  let L := 1 + Real.log (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog₀ : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL₁ : (1 : ℝ) ≤ L := le_add_of_nonneg_right hlog₀
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : Real.log n ≤ L := le_add_of_nonneg_left zero_le_one
  have hK : K ≤ ε * L := by
    have hh := (div_le_iff₀ hε).mp hGrow
    rw [mul_comm ε]
    exact hh.trans (mul_le_mul_of_nonneg_right hlog hε.le)
  have hN : (n : ℝ) + 1 ≤ 2 * n := by linarith only [hn₁]
  have h8 : 1 + 8 * Real.pi * L ^ 8 ≤ (1 + 8 * Real.pi) * L ^ 8 := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hL₁) le_rfl
  have hMass : (((n : ℝ) + 1) * (Real.log n) ^ 2) ≤ (2 * n) * L ^ 2 :=
    mul_le_mul hN (pow_le_pow_left₀ hlog₀ hlog 2) (sq_nonneg _) (by positivity)
  have h := frozen_thin_dirichlet_cells_energy_le hn Z A hZ
    (η := 1 / L ^ 13) (W := 2 * L ^ 8 / (n : ℝ)) (by positivity) (by positivity) hW hA
  have hFactor : 1 + (2 * L ^ 8 / (n : ℝ)) * (4 * Real.pi * n) =
      1 + 8 * Real.pi * L ^ 8 := by field_simp [hnR.ne']; ring
  rw [hFactor] at h
  calc
    _ ≤ (2 * (1 / L ^ 13)) * (1 + 8 * Real.pi * L ^ 8) * (((n : ℝ) + 1) * (Real.log n) ^ 2) := h
    _ = (2 * (1 / L ^ 13)) * ((1 + 8 * Real.pi * L ^ 8) * (((n : ℝ) + 1) * (Real.log n) ^ 2)) := mul_assoc _ _ _
    _ ≤ (2 * (1 / L ^ 13)) * (((1 + 8 * Real.pi) * L ^ 8) * ((2 * n) * L ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul h8 hMass (by positivity) (by positivity)) (by positivity)
    _ = K * n / L ^ 3 := by dsimp [K]; field_simp [hL.ne']; ring
    _ ≤ (ε * L) * n / L ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hnR.le) (by positivity)
    _ = _ := by
      change (ε * L) * n / L ^ (3 : ℕ) = ε * n / L ^ (2 : ℕ)
      field_simp [hL.ne']


end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.thin_interval_energy_le
#print axioms Goldbach.PrivateResearch.frozen_thin_dirichlet_cells_energy_le
#print axioms Goldbach.PrivateResearch.eventually_frozen_thin_dirichlet_cells_energy_le
#print axioms Goldbach.PrivateResearch.frozen_thin_dirichlet_cells_energy_le_chebyshev
