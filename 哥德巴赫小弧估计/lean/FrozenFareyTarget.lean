import FrozenFareyPrimePairBound

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

def cutoff (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2

def exclusion (n Q : ℕ) (H : ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ H/((q:ℝ)*n)}

private theorem measurable_exclusion (n Q : ℕ) (H : ℝ) : MeasurableSet (exclusion n Q H) := by
  let J := {z : ℕ × ℕ // 1 ≤ z.1 ∧ z.1 ≤ Q ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1}
  have he : exclusion n Q H = ⋃ i : J,
      {t : ℝ | |t-(i.val.2:ℝ)/i.val.1| ≤ H/((i.val.1:ℝ)*n)} := by
    ext t
    constructor
    · rintro ⟨q,a,hq,hQ,ha,hc,ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q,a),hq,hQ,ha,hc⟩,ht⟩
    · intro ht
      obtain ⟨i,hh⟩ := Set.mem_iUnion.mp ht
      rcases i with ⟨⟨q,a⟩,hq,hQ,ha,hc⟩
      exact ⟨q,a,hq,hQ,ha,hc,hh⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => (isClosed_le ((continuous_id.sub continuous_const).abs)
    continuous_const).measurableSet

noncomputable def mask (n : ℕ) : Set ℝ :=
  ({t | t ∉ exclusion n (cutoff n) (cutoff n) ∧ (1/2:ℝ)<packet (length n) t/(length n:ℝ)} \
    exclusion n ((cutoff n)^2) ((cutoff n:ℝ)^2)) ∩
    {t | (n:ℝ)*(1+Real.log n)^4 < ‖frozenCubePrimeLogSeries n t‖^2}

theorem measurable_mask (n : ℕ) : MeasurableSet (mask n) := by
  have hp : Continuous (fun t => packet (length n) t/(length n:ℝ)) := by unfold packet; fun_prop
  have hv : Continuous (fun t => ‖frozenCubePrimeLogSeries n t‖^2) := by
    simp_rw [frozenCubePrimeLogSeries_eq_sum]
    unfold primeSeriesPhase
    fun_prop
  have hHalf : MeasurableSet {t : ℝ | (1/2:ℝ) < packet (length n) t/(length n:ℝ)} :=
    (isOpen_lt continuous_const hp).measurableSet
  have hPeak : MeasurableSet {t : ℝ | (n:ℝ)*(1+Real.log n)^4 < ‖frozenCubePrimeLogSeries n t‖^2} :=
    (isOpen_lt continuous_const hv).measurableSet
  unfold mask
  exact (((measurable_exclusion n (cutoff n) (cutoff n)).compl.inter hHalf).diff
    (measurable_exclusion n ((cutoff n)^2) ((cutoff n:ℝ)^2))).inter hPeak

noncomputable def denominators (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 n.sqrt).filter (packetDensityModulus n)

noncomputable def covered (n : ℕ) : Set ℝ :=
  (Set.Ioc 0 1 ∩ mask n) ∩ reducedRowCover n.sqrt (denominators n)

noncomputable def outstanding (n : ℕ) : ℝ :=
  (∫ t in (Set.Ioc 0 1 ∩ mask n) \ covered n, ‖frozenCubePrimeLogSeries n t‖^2) +
    ∑ q ∈ denominators n, frozenDirichletPairIntegral n n.sqrt q (covered n)

theorem eventually_mask_energy_le_outstanding {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        outstanding n + ε*n/(1+Real.log n)^2 := by
  classical
  filter_upwards [eventually_frozen_integral_le_uncovered_add_signed_pairs hε] with n h
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurable_mask n)]
  apply h n.sqrt (denominators n) _ (measurableSet_Ioc.inter (measurable_mask n)) Set.inter_subset_left
  · intro t ht
    have hlen : 0 < (length n:ℝ) := by
      exact_mod_cast (show 0 < length n by unfold length; omega)
    have hh := (lt_div_iff₀ hlen).mp ht.2.1.1.2
    linarith only [hh]
  · intro q hq
    obtain ⟨hI,hGood⟩ := mem_filter.mp hq
    exact ⟨(mem_Icc.mp hI).1,(mem_Icc.mp hI).2,(mem_Icc.mp hI).2.trans (Nat.sqrt_le_self n),hGood⟩

/-- A point left uncovered admits an actual approximant with q=1 or with
both q below the power cutoff and each odd factor below the logarithmic cutoff. -/
theorem uncovered_denominator {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ (Set.Ioc (0:ℝ) 1 ∩ mask n) \ covered n) :
    ∃ q a : ℕ, (q,a) ∈ dirichletArcCandidates n.sqrt t ∧
      (q=1 ∨ ((q:ℝ) < (n:ℝ)^(13/50:ℝ) ∧
        ∀ b d : ℕ, q=b*d → 0 < b → d.Coprime 2 → (d:ℝ) < (1+Real.log n)^(1000:ℝ))) := by
  classical
  have hs : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have hm (q : ℕ) (hq : q ∈ denominators n) := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hu : t ∉ reducedRowCover n.sqrt (denominators n) := fun h => ht.2 ⟨ht.1,h⟩
  obtain ⟨q,a,hq,hz⟩ := uncovered_has_complementary_denominator hs _ hm
    (Set.Ioc_subset_Icc_self ht.1.1) hu
  refine ⟨q,a,hz,?_⟩
  by_cases h1 : q = 1
  · exact Or.inl h1
  · obtain ⟨hq0,hqM,_⟩ := mem_dirichletArcCandidates.mp hz
    have hno : ¬ packetDensityModulus n q := fun h => hq
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hqM⟩,h⟩)
    exact Or.inr ⟨lt_of_not_ge (fun h => hno (Or.inl h)), fun b d he hb hc =>
      lt_of_not_ge (fun h => hno (Or.inr ⟨b,d,he,hb,hc,h⟩))⟩

abbrev leasedStatement : Prop :=
  (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ)); have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9); have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11}; have x11 : ℕ → (ℕ → Prop) → Set ℝ := fun (x11 : ℕ) (x12 : ℕ → Prop) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x4 x11 ^ (2 : ℕ) ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ x12 x14 ∧ |x13 - ↑x15 / ↑x14| ≤ ↑(x4 x11) ^ (2 : ℕ) / (↑x14 * ↑x11)}; have x12 : ℕ → ℝ → ℝ := fun (x12 : ℕ) (x13 : ℝ) => ‖x3 x12 (x7 x12) x13‖ ^ (2 : ℕ); have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑x13 * ((1 : ℝ) + Real.log ↑x13) ^ (4 : ℕ); have x14 : Set ℝ → (ℝ → ℝ) → ℝ := fun (x14 : Set ℝ) (x15 : ℝ → ℝ) => intervalIntegral (x14.indicator x15) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∃ (x15 : ℕ), ∀ x16 ≥ x15, Even x16 → (∃ (x19 : ℕ), x16 = (6 : ℕ) * x19) → x14 ((x10 x16 \ x11 x16 fun (_ : ℕ) => True) ∩ {x20 : ℝ | x13 x16 < x12 x16 x20}) (x12 x16) ≤ ↑x16 / (2304 : ℝ))

theorem frozenTargetOfMaskEnergy
    (hready : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6*k) →
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        (n:ℝ)/2304) : leasedStatement := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hready
  refine ⟨N,?_⟩
  intro n hn he h6
  have h := hN n hn he h6
  simp only [mask,cutoff,exclusion,length,packet,frozenCubePrimeLogSeries_eq_sum,
    fullPrimeLog,primeSeriesPhase] at h
  dsimp only
  simpa only [true_and] using h

/-- An upper bound with this margin on the actual signed remainder verifies
the entire literal statement of the shared research task. -/
theorem frozenTargetOfFareyPrimePairs {ε : ℝ} (hε : 0 < ε)
    (hOutstanding : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6*k) →
      outstanding n ≤ (n:ℝ)/2304-ε*n/(1+Real.log n)^2) :
    leasedStatement := by
  have hready : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6*k) →
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        (n:ℝ)/2304 := by
    filter_upwards [eventually_mask_energy_le_outstanding hε,hOutstanding] with n h h'
    intro he h6
    linarith only [h,h' he h6]
  exact frozenTargetOfMaskEnergy hready

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_outstanding
#print axioms Goldbach.PrivateResearch.FrozenFarey.uncovered_denominator
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfFareyPrimePairs
