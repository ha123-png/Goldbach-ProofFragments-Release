import PrimitivePacketDensity
import PrimitiveCovarianceProjection

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private noncomputable def packetPeakIndicator (m : ℕ) (t : ℝ) : ℝ :=
  if (m : ℝ) / 2 < packet m t then 1 else 0

private theorem packetPeakIndicator_periodic (m : ℕ) :
    Function.Periodic (packetPeakIndicator m) 1 := by
  intro t
  have h := packet_add_int m t 1
  simp only [Int.cast_one] at h
  simp only [packetPeakIndicator, h]

private theorem periodic_grid_rotate {d : ℕ} (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (a : ℕ) (β : ℝ) :
    (∑ j ∈ range d, f ((a : ℝ) / d + ((j : ℝ) / d + β))) =
      ∑ j ∈ range d, f ((j : ℝ) / d + β) := by
  let g (j : ℕ) := f ((j : ℝ) / d + β)
  have hPer (j : ℕ) : g (j + d) = g j := by
    have hD : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simpa only [g, Nat.cast_add, add_div, div_self hD, add_right_comm ((j : ℝ) / d) 1 β] using
      hf ((j : ℝ) / d + β)
  have hRotate (a : ℕ) : (∑ j ∈ range d, g (a + j)) = ∑ j ∈ range d, g j := by
    induction a with
    | zero => simp
    | succ a ih =>
      let u (j : ℕ) := g (a + j)
      have hStep : (∑ j ∈ range d, u (j + 1)) + u 0 =
          (∑ j ∈ range d, u j) + u d :=
        (sum_range_succ' u d).symm.trans (sum_range_succ u d)
      have hEnds : u d = u 0 := by simpa only [u, add_zero] using hPer a
      rw [hEnds] at hStep
      simpa only [u, Nat.succ_add, Nat.add_succ] using (add_right_cancel hStep).trans ih
  have he (j : ℕ) :
      f ((a : ℝ) / d + ((j : ℝ) / d + β)) = g (a + j) := by
    simp only [g, Nat.cast_add, add_div, add_assoc]
  simpa only [he, g] using hRotate a

/-- Averaging the primitive density over cyclic translates recovers the
complete-grid density with the same saving, without a second packet estimate. -/
theorem eventually_packetGridNumerators_density_le :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n : ℝ) ^ (13 / 50 : ℝ) ≤ (d : ℝ) →
      (d : ℝ) ≤ (n : ℝ) → ∀ β : ℝ,
      (((range d).filter (fun j : ℕ =>
        (length n : ℝ) / 2 < packet (length n) ((j : ℝ) / d + β))).card : ℝ) ≤
        (d : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_primitivePacketNumerators_density_le]
    with n hn hDensity
  intro d hlo hhi β
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : 0 < d := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hnR _).trans_le hlo)
  have hφ : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  let w := packetPeakIndicator (length n)
  let U := (range d).filter (fun a : ℕ => d.Coprime a)
  have hU : U.card = d.totient := (Nat.totient_eq_card_coprime d).symm
  have hCount (z : ℝ) : (∑ a ∈ U, w ((a : ℝ) / d + z)) =
      ((primitivePacketNumerators (length n) d z).card : ℝ) := by
    have hEq : U.filter (fun a : ℕ => (length n : ℝ) / 2 < packet (length n) ((a : ℝ) / d + z)) =
        primitivePacketNumerators (length n) d z := by
      ext a
      simp only [U, mem_filter, mem_range, mem_primitivePacketNumerators, and_assoc]
      exact and_congr Iff.rfl (and_congr Nat.coprime_comm Iff.rfl)
    change (∑ a ∈ U, if (length n : ℝ) / 2 < packet (length n) ((a : ℝ) / d + z)
      then (1 : ℝ) else 0) = _
    rw [← sum_filter, hEq, sum_const, nsmul_eq_mul, mul_one]
  have hAvg : (∑ j ∈ range d, ∑ a ∈ U, w ((a : ℝ) / d + ((j : ℝ) / d + β))) ≤
      (d : ℝ) * ((d.totient : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ)) := by
    calc
      _ = ∑ j ∈ range d,
          ((primitivePacketNumerators (length n) d ((j : ℝ) / d + β)).card : ℝ) :=
        sum_congr rfl fun j _ => hCount _
      _ ≤ ∑ _j ∈ range d, (d.totient : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ) :=
        sum_le_sum fun j _ => by
          simpa only [mul_comm (d.totient : ℝ)] using (div_le_iff₀ hφ).mp (hDensity d hlo hhi _)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [sum_comm] at hAvg
  have hRotate (a : ℕ) : (∑ j ∈ range d, w ((a : ℝ) / d + ((j : ℝ) / d + β))) =
      ∑ j ∈ range d, w ((j : ℝ) / d + β) :=
    periodic_grid_rotate hd (packetPeakIndicator_periodic (length n)) a β
  simp_rw [hRotate] at hAvg
  rw [sum_const, nsmul_eq_mul, hU] at hAvg
  have hWhole : (∑ j ∈ range d, w ((j : ℝ) / d + β)) =
      (((range d).filter (fun j : ℕ =>
        (length n : ℝ) / 2 < packet (length n) ((j : ℝ) / d + β))).card : ℝ) := by
    simp only [w, packetPeakIndicator, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hWhole] at hAvg
  apply (mul_le_mul_iff_of_pos_left hφ).mp
  exact hAvg.trans_eq (by ring)

theorem eventually_divisorCard_le_ambient_rpow {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ n →
      (q.divisors.card : ℝ) ≤ (n : ℝ) ^ κ := by
  obtain ⟨C, hC, hDiv⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (half_pos hκ)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrow := ((tendsto_rpow_atTop (half_pos hκ)).comp hNat).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow] with n hn hN
  intro q hq hqn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPow : (q : ℝ) ^ (κ / 2) ≤ (n : ℝ) ^ (κ / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg q) (Nat.cast_le.mpr hqn) (half_pos hκ).le
  calc
    _ ≤ C * (q : ℝ) ^ (κ / 2) := hDiv q hq.ne'
    _ ≤ (n : ℝ) ^ (κ / 2) * (n : ℝ) ^ (κ / 2) := mul_le_mul hN hPow (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hnR]; ring_nf

/-- Fraction of selected frequencies inside one actual primitive fiber. -/
noncomputable def primitiveFiberSelectionRatio {q s : ℕ} [NeZero q] [NeZero s]
    (hs : s ∣ q) (D : Set ℝ) (β : ℝ) (b : (ZMod s)ˣ) : ℝ := by
  classical
  exact ((univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b ∧
      ((a : ZMod q).val : ℝ) / q + β ∈ D)).card : ℝ) /
    ((univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b)).card : ℝ)

theorem primitiveFiberSelectionRatio_nonneg {q s : ℕ} [NeZero q] [NeZero s]
    (hs : s ∣ q) (D : Set ℝ) (β : ℝ) (b : (ZMod s)ˣ) :
    0 ≤ primitiveFiberSelectionRatio hs D β b := by unfold primitiveFiberSelectionRatio; positivity

theorem primitiveFiberSelectionRatio_measurable {q s : ℕ} [NeZero q] [NeZero s]
    (hs : s ∣ q) {D : Set ℝ} (hD : MeasurableSet D) (b : (ZMod s)ˣ) :
    Measurable (fun β => primitiveFiberSelectionRatio hs D β b) := by
  classical
  let f (a : (ZMod q)ˣ) (β : ℝ) : ℝ :=
    if ZMod.unitsMap hs a = b ∧ ((a : ZMod q).val : ℝ) / q + β ∈ D then 1 else 0
  have hm (a : (ZMod q)ˣ) : Measurable (f a) := by
    apply Measurable.ite _ measurable_const measurable_const
    exact (MeasurableSet.const (ZMod.unitsMap hs a = b)).inter (hD.preimage
      (show Measurable (fun x : ℝ => ((a : ZMod q).val : ℝ) / q + x) from
        measurable_const.add measurable_id))
  have he (β : ℝ) : primitiveFiberSelectionRatio hs D β b =
      (∑ a : (ZMod q)ˣ, f a β) /
        ((univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b)).card : ℝ) := by
    simp only [primitiveFiberSelectionRatio, f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [he]
  exact (Finset.measurable_sum _ (fun a _ => hm a)).div_const _

/-- Large primitive fibers have small half-packet density, uniformly in every
translate, including the shifts that occur in the frozen Dirichlet cells. -/
theorem eventually_primitiveFiberSelectionRatio_le :
    ∀ᶠ n : ℕ in atTop, ∀ (q s : ℕ) [NeZero q] [NeZero s] (hs : s ∣ q),
      q ≤ n → (n : ℝ) ^ (13 / 50 : ℝ) ≤ ((q / s : ℕ) : ℝ) →
      ∀ (D : Set ℝ), (∀ t ∈ D, (length n : ℝ) / 2 < packet (length n) t) →
      ∀ (β : ℝ) (b : (ZMod s)ˣ),
        primitiveFiberSelectionRatio hs D β b ≤ (n : ℝ) ^ (-(7 / 800000) : ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_packetGridNumerators_density_le,
    eventually_divisorCard_le_ambient_rpow (κ := 1 / 800000) (by norm_num)]
    with n hn hGrid hTau
  intro q s hq hs0 hs hqn hLower D hD β b
  let d := q / s
  let U := univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b)
  let A := univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b ∧
    ((a : ZMod q).val : ℝ) / q + β ∈ D)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hU : 0 < (U.card : ℝ) := by
    obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective hs b
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
  have hSize : (U.card : ℝ) * (s.totient : ℝ) = (q.totient : ℝ) := by
    exact_mod_cast primitiveUnitFiber_card_mul_totient hs b
  have hDSize : (d : ℝ) * (s : ℝ) = (q : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_cancel' hs
  have hRatio : (q : ℝ) / (q.totient : ℝ) ≤ (n : ℝ) ^ (1 / 800000 : ℝ) := by
    calc
      _ ≤ (q.divisors.card : ℝ) := by
        apply (div_le_iff₀ hφ).mpr
        rw [mul_comm]
        exact_mod_cast le_totient_mul_divisorCard (NeZero.pos q)
      _ ≤ _ := hTau q (NeZero.pos q) hqn
  have hFiber : (d : ℝ) / (U.card : ℝ) ≤ (n : ℝ) ^ (1 / 800000 : ℝ) := by
    have hc : (d : ℝ) ≤ ((q : ℝ) / q.totient) * (U.card : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hsR).mp
      calc
        _ = (q : ℝ) := hDSize
        _ = ((q : ℝ) / q.totient) * ((U.card : ℝ) * (s.totient : ℝ)) := by
          rw [hSize, div_mul_cancel₀ _ hφ.ne']
        _ ≤ ((q : ℝ) / q.totient) * ((U.card : ℝ) * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Nat.totient_le s)) (by positivity)) (by positivity)
        _ = _ := by ring
    exact ((div_le_iff₀ hU).mpr hc).trans hRatio
  have hdN : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((Nat.div_le_self q s).trans hqn)
  have hA : (A.card : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ) := by
    refine (Nat.cast_le.mpr (primitiveUnitFiber_filter_card_le_grid hs b β (· ∈ D))).trans ?_
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans
      (hGrid d hLower hdN (((b : ZMod s).val : ℝ) / q + β))
    intro k hk
    obtain ⟨hr, ht⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hr, hD _ (by simpa only [add_assoc] using ht)⟩
  change (A.card : ℝ) / (U.card : ℝ) ≤ _
  calc
    _ ≤ ((d : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ)) / (U.card : ℝ) :=
      div_le_div_of_nonneg_right hA hU.le
    _ = ((d : ℝ) / (U.card : ℝ)) * (n : ℝ) ^ (-(1 / 100000) : ℝ) := by ring
    _ ≤ (n : ℝ) ^ (1 / 800000 : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ) :=
      mul_le_mul_of_nonneg_right hFiber (by positivity)
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_packetGridNumerators_density_le
#print axioms Goldbach.PrivateResearch.eventually_primitiveFiberSelectionRatio_le
