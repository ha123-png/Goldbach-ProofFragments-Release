import FrozenPrimeRowConcentration

open Filter MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

noncomputable def primeRowArc (n U : ℕ) (r : ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ r / ((q : ℝ) * (n : ℝ))}

private theorem measurable_primeRowArc (n U : ℕ) (r : ℝ) :
    MeasurableSet (primeRowArc n U r) := by
  let I := {z : ℕ × ℕ // 1 ≤ z.1 ∧ z.1 ≤ U ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1}
  have h : primeRowArc n U r = ⋃ i : I,
      {t : ℝ | |t - (i.val.2 : ℝ) / (i.val.1 : ℝ)| ≤ r / ((i.val.1 : ℝ) * n)} := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hU, ha, hc, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q,a), hq, hU, ha, hc⟩, ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1,
        i.property.2.2.1, i.property.2.2.2, hi⟩
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet

noncomputable def primeRowMask (n : ℕ) : Set ℝ :=
  let Q := (Nat.log 2 (n + 2))^2
  ({t | t ∉ primeRowArc n Q Q ∧ (1/2 : ℝ) < packet (length n) t / (length n : ℝ)} \
      primeRowArc n (Q^2) ((Q : ℝ)^2)) ∩
    {t | (n : ℝ) * (1 + Real.log (n : ℝ))^4 < ‖frozenPrimeSpectrum n t‖^2}

theorem measurable_primeRowMask (n : ℕ) : MeasurableSet (primeRowMask n) := by
  have hP : Continuous (fun t => packet (length n) t / (length n : ℝ)) := by
    unfold packet
    fun_prop
  have hW : Continuous (fun t => ‖frozenPrimeSpectrum n t‖^2) := by
    simp_rw [frozenPrimeSpectrum, residualPolynomial_eq_sum]
    fun_prop
  let Q := (Nat.log 2 (n + 2))^2
  have hHalf : MeasurableSet {t : ℝ | (1/2 : ℝ) < packet (length n) t / (length n : ℝ)} :=
    (isOpen_lt continuous_const hP).measurableSet
  have hHigh : MeasurableSet {t : ℝ | (n : ℝ) * (1 + Real.log (n : ℝ))^4 < ‖frozenPrimeSpectrum n t‖^2} :=
    (isOpen_lt continuous_const hW).measurableSet
  unfold primeRowMask
  exact (((measurable_primeRowArc n Q (Q : ℝ)).compl.inter hHalf).diff
    (measurable_primeRowArc n (Q^2) ((Q : ℝ)^2))).inter hHigh

/-- The outstanding integral for the official mask, in unit-interval set-integral form. -/
noncomputable def primeRowOutstanding (n : ℕ) : ℝ :=
  ∫ t in (Set.Ioc (0 : ℝ) 1 ∩ primeRowMask n) ∩
    {t | (1 + Real.log (n : ℝ))^2 * frozenPrimeTrace n (primeRowDepth n) t <
      ‖frozenPrimeSpectrum n t‖^2}, ‖frozenPrimeSpectrum n t‖^2

theorem eventually_primeRowMask_energy_le :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (primeRowMask n).indicator (fun u => ‖frozenPrimeSpectrum n u‖^2) t)
        ≤ primeRowOutstanding n + (n : ℝ) / (1 + Real.log (n : ℝ))^3 := by
  filter_upwards [eventually_frozen_energy_concentrated] with n hn
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurable_primeRowMask n)]
  apply hn _ (measurableSet_Ioc.inter (measurable_primeRowMask n))
    (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
  intro t ht
  have h := ht.2.1.1.2
  have hk : (0 : ℝ) < (length n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Nat.log 2 n / 2)))
  have := (lt_div_iff₀ hk).mp h
  linarith only [this]

/-- An outstanding bound with the indicated margin implies the literal leased statement. -/
theorem frozenTargetOfPrimeRowOutstanding
    (hRem : ∀ᶠ n : ℕ in atTop, Even n → (∃ m : ℕ, n = 6*m) →
      primeRowOutstanding n ≤ (n : ℝ) / 2304 - (n : ℝ) / (1 + Real.log (n : ℝ))^3) :
  (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
   have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I);
   have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5);
   have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
   have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)};
   have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ);
   have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8;
   have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ));
   have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9);
   have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11};
   have x11 : ℕ → (ℕ → Prop) → Set ℝ := fun (x11 : ℕ) (x12 : ℕ → Prop) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x4 x11 ^ (2 : ℕ) ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ x12 x14 ∧ |x13 - ↑x15 / ↑x14| ≤ ↑(x4 x11) ^ (2 : ℕ) / (↑x14 * ↑x11)};
   have x12 : ℕ → ℝ → ℝ := fun (x12 : ℕ) (x13 : ℝ) => ‖x3 x12 (x7 x12) x13‖ ^ (2 : ℕ);
   have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑x13 * ((1 : ℝ) + Real.log ↑x13) ^ (4 : ℕ);
   have x14 : Set ℝ → (ℝ → ℝ) → ℝ := fun (x14 : Set ℝ) (x15 : ℝ → ℝ) => intervalIntegral (x14.indicator x15) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∃ (x15 : ℕ), ∀ x16 ≥ x15, Even x16 → (∃ (x19 : ℕ), x16 = (6 : ℕ) * x19) → x14 ((x10 x16 \ x11 x16 fun (x20 : ℕ) => True) ∩ {x20 : ℝ | x13 x16 < x12 x16 x20}) (x12 x16) ≤ ↑x16 / (2304 : ℝ)) := by
  have hready : ∀ᶠ n : ℕ in atTop, Even n → (∃ m : ℕ, n = 6*m) →
      (∫ t in (0 : ℝ)..1, (primeRowMask n).indicator (fun u => ‖frozenPrimeSpectrum n u‖^2) t)
        ≤ (n : ℝ) / 2304 := by
    filter_upwards [eventually_primeRowMask_energy_le, hRem] with n hn h
    intro he hm
    linarith only [hn, h he hm]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hready
  refine ⟨N, ?_⟩
  intro n hn he hm
  have h := hN n hn he hm
  simp only [primeRowMask, primeRowArc, length, packet, frozenPrimeSpectrum_eq_frozen,
    residualPolynomial_eq_sum] at h
  dsimp only
  simpa only [true_and] using h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_primeRowMask_energy_le

#print axioms Goldbach.PrivateResearch.frozenTargetOfPrimeRowOutstanding
