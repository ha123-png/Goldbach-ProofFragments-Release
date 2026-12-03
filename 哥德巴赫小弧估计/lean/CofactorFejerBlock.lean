import CofactorFejerGrid
import FejerSpectrumCover
import LongPrimeBlocks

open Filter Finset MeasureTheory OAI.Problem337

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

/-- The prime factors appearing in the true nested Vaughan sum at fixed short
factor `d`. -/
noncomputable def shortCofactorPrimes (n d : ℕ) : Finset ℕ :=
  (Ioc ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ (n / d)).filter Nat.Prime

noncomputable def shortCofactorSupport (n d : ℕ) : Finset ℕ :=
  (shortCofactorPrimes n d).image (fun p => d * p)

noncomputable def shortCofactorCoeff (Q d k : ℕ) : ℂ :=
  if d.Coprime Q then -(Real.log (k / d : ℕ) : ℂ) else 0

/-- The actual signed composite block with a single prescribed short factor. -/
noncomputable def shortCofactorBlock (n Q d : ℕ) : ℝ → ℂ :=
  residualPolynomial (shortCofactorSupport n d) (shortCofactorCoeff Q d)

theorem shortCofactorBlock_eq_nested (n Q : ℕ) {d : ℕ} (hd : 0 < d)
    (hdQ : d.Coprime Q) (t : ℝ) :
    shortCofactorBlock n Q d t =
      -(∑ p ∈ shortCofactorPrimes n d, (Real.log (p : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (((d * p : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I)) := by
  rw [shortCofactorBlock, residualPolynomial_eq_sum, shortCofactorSupport, sum_image]
  · rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro p _
    rw [shortCofactorCoeff, ite_eq_left hdQ, Nat.mul_div_cancel_left _ hd, neg_mul]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h

theorem compositePrimeSpectrum_eq_sum_shortCofactor {n Q : ℕ} (hQ : 0 < Q)
    (hQV : Q ≤ ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊) (t : ℝ) :
    compositePrimeSpectrum n Q t =
      ∑ d ∈ (Ioc 1 n).filter (fun d => d.Coprime Q), shortCofactorBlock n Q d t := by
  rw [compositePrimeSpectrum_eq_nested hQ hQV, ← Finset.sum_neg_distrib]
  exact sum_congr rfl (fun d hd => (shortCofactorBlock_eq_nested n Q
    (by have := (mem_Ioc.mp (mem_filter.mp hd).1).1; omega) (mem_filter.mp hd).2 t).symm)

theorem continuous_shortCofactorBlock (n Q d : ℕ) : Continuous (shortCofactorBlock n Q d) := by
  change Continuous (fun t => shortCofactorBlock n Q d t)
  simp_rw [shortCofactorBlock, residualPolynomial_eq_sum]
  fun_prop

theorem periodic_shortCofactorBlock (n Q : ℕ) {d : ℕ} (hd : 0 < d) :
    Function.Periodic (shortCofactorBlock n Q d) (1 / (d : ℝ)) := by
  apply periodic_residualPolynomial_dvd _ _ hd
  intro k hk
  obtain ⟨p, _, rfl⟩ := mem_image.mp hk
  exact dvd_mul_right d p

theorem shortCofactorBlock_parseval (n Q d : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖shortCofactorBlock n Q d t‖ ^ 2) =
      ∑ k ∈ shortCofactorSupport n d, ‖shortCofactorCoeff Q d k‖ ^ 2 := by
  simp_rw [shortCofactorBlock, residualPolynomial_eq_sum, finite_polynomial_parseval]

/-- The Fejér-weighted energy within one actual short-factor block saves a
fixed power relative to the full Parseval energy of that block. -/
theorem eventually_shortCofactorBlock_weighted_energy :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        ∀ Q d : ℕ, (n : ℝ) ^ (13 / 50 : ℝ) ≤ d → (d : ℝ) ≤ (n : ℝ) ^ (19 / 40 : ℝ) →
          (∫ t in (0 : ℝ)..1, shiftedFejerPowerSum M J 64 t * ‖shortCofactorBlock n Q d t‖ ^ 2) ≤
            (n : ℝ) ^ (-(1 / 80000) : ℝ) *
              (∑ k ∈ shortCofactorSupport n d, ‖shortCofactorCoeff Q d k‖ ^ 2) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_cofactor_fejer_grid_average_le]
    with n hn hGrid
  intro M m H J hJ hH hClose Q d hdLower hdUpper
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hnR _).trans_le hdLower)
  let F : ℝ → ℝ := fun t => ‖shortCofactorBlock n Q d t‖ ^ 2
  have hF := (continuous_shortCofactorBlock n Q d).norm.pow 2
  have hPer : Function.Periodic F (1 / (d : ℝ)) := by
    intro t
    dsimp [F]
    rw [periodic_shortCofactorBlock n Q hd t]
  rw [← shortCofactorBlock_parseval]
  exact weighted_periodic_integral_le_of_grid_average hd (fejer_weight_continuous M J) hF
    (fun t => sq_nonneg _) hPer (hGrid H J hJ hH hClose d hdLower hdUpper)

private theorem shortCofactor_pair {n Q d k : ℕ} (hQ : 0 < Q)
    (hQV : Q ≤ ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊)
    (hd : d ∈ (Ioc 1 n).filter (fun d => d.Coprime Q))
    (hk : k ∈ shortCofactorSupport n d) :
    k ≤ n ∧ ∃ p, d * p = k ∧
      (d, p) ∈ unitLongPrimePairs ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ k Q := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  obtain ⟨hdRange, hdQ⟩ := mem_filter.mp hd
  have hd₁ := (mem_Ioc.mp hdRange).1
  have hd₀ : 0 < d := by omega
  obtain ⟨hpRange, hpPrime⟩ := mem_filter.mp hp
  obtain ⟨hpV, hpUpper⟩ := mem_Ioc.mp hpRange
  have hdn : d * p ≤ n := by
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd₀).mp hpUpper
  have hdpQ := (long_prime_mul_coprime_iff hQ hpPrime (hQV.trans_lt hpV)).mpr hdQ
  exact ⟨hdn, p, rfl, mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl, (Nat.mul_pos hd₀ hpPrime.pos).ne'⟩, hd₁, hpV, hpPrime, hdpQ⟩⟩

/-- The true short-factor blocks use disjoint frequencies, and their
Parseval energies are bounded by the original full coefficient energy. -/
theorem sum_shortCofactor_parseval_le {n Q : ℕ} (hQ : 0 < Q)
    (hQV : Q ≤ ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊)
    {D : Finset ℕ} (hD : D ⊆ (Ioc 1 n).filter (fun d => d.Coprime Q)) :
    (∑ d ∈ D, ∑ k ∈ shortCofactorSupport n d, ‖shortCofactorCoeff Q d k‖ ^ 2) ≤
      ∑ k ∈ range (n + 1), ‖(asymmetricUnitLongPrimeCoeff n Q k : ℂ)‖ ^ 2 := by
  have hDis : (↑D : Set ℕ).PairwiseDisjoint (shortCofactorSupport n) := by
    intro d hd r hr hne
    apply Finset.disjoint_left.mpr
    intro k hk hj
    obtain ⟨hkn, p, _, hp⟩ := shortCofactor_pair hQ hQV (hD hd) hk
    obtain ⟨_, q, _, hq⟩ := shortCofactor_pair hQ hQV (hD hr) hj
    have heq := (Finset.card_le_one.mp (card_asymmetric_unitLongPrimePairs_le_one n k Q hkn))
      (d, p) hp (r, q) hq
    exact hne (congrArg Prod.fst heq)
  have hCoeff (d : ℕ) (hd : d ∈ D) (k : ℕ) (hk : k ∈ shortCofactorSupport n d) :
      shortCofactorCoeff Q d k = (asymmetricUnitLongPrimeCoeff n Q k : ℂ) := by
    obtain ⟨hkn, p, hdp, hp⟩ := shortCofactor_pair hQ hQV (hD hd) hk
    have hCard := Finset.card_le_one.mp (card_asymmetric_unitLongPrimePairs_le_one n k Q hkn)
    have hSum : asymmetricUnitLongPrimeCoeff n Q k = -Real.log (p : ℝ) := by
      unfold asymmetricUnitLongPrimeCoeff
      apply Finset.sum_eq_single_of_mem (d, p) hp
      intro q hq hneq
      exact (hneq (hCard q hq (d, p) hp)).elim
    obtain ⟨hdRange, hdQ⟩ := mem_filter.mp (hD hd)
    have hd₀ : 0 < d := by have := (mem_Ioc.mp hdRange).1; omega
    rw [shortCofactorCoeff, ite_eq_left hdQ, ← hdp, Nat.mul_div_cancel_left _ hd₀,
      hdp, hSum, Complex.ofReal_neg]
  calc
    _ = ∑ d ∈ D, ∑ k ∈ shortCofactorSupport n d, ‖(asymmetricUnitLongPrimeCoeff n Q k : ℂ)‖ ^ 2 := by
      apply sum_congr rfl
      intro d hd
      exact sum_congr rfl (fun k hk => by rw [hCoeff d hd k hk])
    _ = ∑ k ∈ D.biUnion (shortCofactorSupport n), ‖(asymmetricUnitLongPrimeCoeff n Q k : ℂ)‖ ^ 2 :=
      (sum_biUnion hDis).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨d, hd, hk⟩ := mem_biUnion.mp hk
        exact mem_range.mpr ((shortCofactor_pair hQ hQV (hD hd) hk).1.trans_lt (Nat.lt_succ_self _))
      · intro k _ _
        positivity

private theorem shortCofactor_le_rpow_of_mem {n d k : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (hk : k ∈ shortCofactorSupport n d) :
    (d : ℝ) ≤ (n : ℝ) ^ (19 / 40 : ℝ) := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  obtain ⟨hpRange, _⟩ := mem_filter.mp hp
  obtain ⟨hpV, hpUpper⟩ := mem_Ioc.mp hpRange
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : ((d : ℝ) * (p : ℝ)) ≤ n := by
    exact_mod_cast (show d * p ≤ n by
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hpUpper)
  have hpcut : (n : ℝ) ^ (21 / 40 : ℝ) ≤ (p : ℝ) := (Nat.lt_of_floor_lt hpV).le
  have hpos := Real.rpow_pos_of_pos hnR (21 / 40 : ℝ)
  calc
    _ ≤ (n : ℝ) / (n : ℝ) ^ (21 / 40 : ℝ) :=
      (le_div_iff₀ hpos).mpr ((mul_le_mul_of_nonneg_left hpcut (Nat.cast_nonneg d)).trans hprod)
    _ = _ := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hnR]
      congr 1
      norm_num

/-- All true short-factor blocks with `d ≥ n ^ 0.26` can be summed at the
same saving. The upper bound `d ≤ n ^ 0.475` follows from nonempty support. -/
theorem eventually_shortCofactor_weighted_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let M := packetFejerMesh n
      let m := length n
      ∀ (H : Set ℝ) (J : Finset ℕ), J ⊆ range M →
        (∀ x ∈ H, (m : ℝ) / 2 < packet m x) →
        (∀ a ∈ J, ∃ x ∈ H, ∃ z : ℤ, |x - ((a : ℝ) / (M : ℝ) + (z : ℝ))| ≤ 1 / (M : ℝ)) →
        ∀ Q : ℕ, 0 < Q → Q ≤ ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ →
        ∀ D : Finset ℕ, D ⊆ (Ioc 1 n).filter (fun d => d.Coprime Q) →
          (∀ d ∈ D, (n : ℝ) ^ (13 / 50 : ℝ) ≤ d) →
          (∑ d ∈ D, ∫ t in (0 : ℝ)..1,
            shiftedFejerPowerSum M J 64 t * ‖shortCofactorBlock n Q d t‖ ^ 2) ≤
              ε * n / (1 + Real.log n) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_shortCofactorBlock_weighted_energy,
    eventually_asymmetricUnitLongPrime_diagonal_le
      (show (0 : ℝ) < 1 / 80000 by norm_num) hε] with n hn hEnergy hBudget
  intro M m H J hJ hH hClose Q hQ hQV D hD hDLower
  let ρ : ℝ := (n : ℝ) ^ (-(1 / 80000) : ℝ)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    _ ≤ ∑ d ∈ D, ρ * (∑ k ∈ shortCofactorSupport n d, ‖shortCofactorCoeff Q d k‖ ^ 2) := by
      apply sum_le_sum
      intro d hd
      by_cases hdUpper : (d : ℝ) ≤ (n : ℝ) ^ (19 / 40 : ℝ)
      · exact hEnergy H J hJ hH hClose Q d (hDLower d hd) hdUpper
      · have hd₀ : 0 < d := by have := (mem_Ioc.mp (mem_filter.mp (hD hd)).1).1; omega
        have hs : shortCofactorSupport n d = ∅ :=
          not_nonempty_iff_eq_empty.mp (fun ⟨k, hk⟩ => hdUpper (shortCofactor_le_rpow_of_mem hn hd₀ hk))
        simp [shortCofactorBlock, residualPolynomial_eq_sum, hs]
    _ ≤ ρ * (∑ k ∈ range (n + 1), ‖(asymmetricUnitLongPrimeCoeff n Q k : ℂ)‖ ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_shortCofactor_parseval_le hQ hQV hD) hρ
    _ ≤ _ := hBudget Q ρ hρ le_rfl

/-- The same short-factor energy budget holds on any measurable subset of
the half-height packet. -/
theorem eventually_shortCofactor_packet_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : Set ℝ, MeasurableSet H → H ⊆ Set.Icc (0 : ℝ) 1 →
        (∀ x ∈ H, (length n : ℝ) / 2 < packet (length n) x) →
        ∀ Q : ℕ, 0 < Q → Q ≤ ⌊(n : ℝ) ^ (21 / 40 : ℝ)⌋₊ →
        ∀ D : Finset ℕ, D ⊆ (Ioc 1 n).filter (fun d => d.Coprime Q) →
          (∀ d ∈ D, (n : ℝ) ^ (13 / 50 : ℝ) ≤ d) →
          (∑ d ∈ D, ∫ t in H, ‖shortCofactorBlock n Q d t‖ ^ 2) ≤
            ε * n / (1 + Real.log n) ^ 2 := by
  obtain ⟨c, hc, hCeq⟩ : ∃ c : ℝ, 0 < c ∧ c = (1 / 4 : ℝ) ^ 64 :=
    ⟨(1 / 4 : ℝ) ^ 64, by positivity, rfl⟩
  have hSmall : 0 < c * ε := mul_pos hc hε
  have hE := eventually_shortCofactor_weighted_budget (ε := c * ε) hSmall
  filter_upwards [hE, eventually_packetFejerMesh_scale] with n hBudget hScale
  intro H hH hSub hPeak Q hQ hQV D hD hDLower
  obtain ⟨J, hJ, hBack, _, hMajor⟩ := exists_fejer_weight_cover (length n) (packetFejerMesh n)
    (packetFejerMesh_pos n) hScale.1 H hH hSub hPeak
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = ∑ d ∈ D, c * (∫ t in H, ‖shortCofactorBlock n Q d t‖ ^ 2) := by rw [mul_sum]
    _ ≤ ∑ d ∈ D, ∫ t in (0 : ℝ)..1,
        shiftedFejerPowerSum (packetFejerMesh n) J 64 t * ‖shortCofactorBlock n Q d t‖ ^ 2 := by
      apply sum_le_sum
      intro d _
      rw [hCeq]
      exact hMajor _ ((continuous_shortCofactorBlock n Q d).norm.pow 2) (fun t => sq_nonneg _)
    _ ≤ (c * ε) * n / (1 + Real.log n) ^ 2 := hBudget H J hJ hPeak hBack Q hQ hQV D hD hDLower
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.compositePrimeSpectrum_eq_sum_shortCofactor
#print axioms Goldbach.PrivateResearch.eventually_shortCofactorBlock_weighted_energy
#print axioms Goldbach.PrivateResearch.sum_shortCofactor_parseval_le
#print axioms Goldbach.PrivateResearch.eventually_shortCofactor_weighted_budget
#print axioms Goldbach.PrivateResearch.eventually_shortCofactor_packet_budget
