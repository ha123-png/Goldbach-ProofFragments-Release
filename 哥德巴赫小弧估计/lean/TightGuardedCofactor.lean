import GuardedCofactorTarget

/-!
The grid estimate here starts from the short blocks in
`TightConductorPacketGrid.lean`. The primitive fiber count adapts the
argument in `LongConductorOddCofactor.lean` to the resulting grid bound.
-/

open Filter Finset MeasureTheory
open scoped Classical

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private noncomputable def halfBlockIndicator (j : ℕ) (t : ℝ) : ℝ :=
  if (j : ℝ) / 2 - 2 < packet j t then 1 else 0

private theorem halfBlockIndicator_nonneg (j : ℕ) (t : ℝ) :
    0 ≤ halfBlockIndicator j t := by unfold halfBlockIndicator; split <;> norm_num

private theorem halfBlock_grid_le {q j : ℕ} (hq : 0 < q) (hScale : 16 * (2 : ℝ)^j ≤ q)
    (β : ℝ) :
    (∑ a ∈ range q, halfBlockIndicator j ((a : ℝ) / q + β)) / q ≤
      2 * Real.exp (39 / 20) * (3340081 / 4000000 : ℝ)^j := by
  classical
  let A : Set ℝ := {t | (j : ℝ) / 2 - 3 < packet j t}
  let f := A.indicator (fun _ => (1 : ℝ))
  let x (a : ℕ) := (a : ℝ) / q + β
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const (by unfold packet; fun_prop)).measurableSet
  have hI (a b : ℝ) : IntervalIntegrable f volume a b := by
    exact ⟨(integrableOn_const measure_Ioc_lt_top.ne).indicator hA,
      (integrableOn_const measure_Ioc_lt_top.ne).indicator hA⟩
  have hPer : Function.Periodic f 1 := by
    intro t
    have h := packet_add_int j t 1
    simp only [Int.cast_one] at h
    simp only [f, A, Set.indicator, Set.mem_ofPred_eq, h]
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hStep (a : ℕ) : x (a + 1) = x a + 1 / q := by
    simp only [x, Nat.cast_add, Nat.cast_one, add_div]
    ring
  have hPart (a : ℕ) :
      halfBlockIndicator j (x a) / q ≤ ∫ t in x a..x (a+1), f t := by
    have hOrd : x a ≤ x (a+1) := by
      rw [hStep]
      exact le_add_of_nonneg_right (by positivity)
    have hPt (t : ℝ) (ht : t ∈ Set.Icc (x a) (x (a+1))) :
        halfBlockIndicator j (x a) ≤ f t := by
      by_cases ha : (j : ℝ)/2-2 < packet j (x a)
      · have hd : |x a - t| ≤ 1 / (q : ℝ) := by
          have hh := ht.2
          rw [hStep] at hh
          rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
          linarith only [hh]
        have hOsc : packet j (x a) - packet j t ≤ 1 := calc
          _ ≤ |packet j (x a) - packet j t| := le_abs_self _
          _ ≤ 16 * (2 : ℝ)^j * |x a - t| := packet_abs_sub_le _ _ _
          _ ≤ (q : ℝ) * (1/q) := mul_le_mul hScale hd (abs_nonneg _) hqR.le
          _ = 1 := by field_simp
        have htA : t ∈ A := by change (j : ℝ)/2-3 < packet j t; linarith only [hOsc,ha]
        simp only [halfBlockIndicator, ite_eq_left ha, f, Set.indicator_of_mem htA, le_refl]
      · rw [halfBlockIndicator, ite_eq_right ha]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hi := intervalIntegral.integral_mono_on hOrd
      (intervalIntegrable_const (c := halfBlockIndicator j (x a))) (hI _ _) hPt
    rw [intervalIntegral.integral_const, hStep, add_sub_cancel_left, smul_eq_mul, mul_comm,
      ← div_eq_mul_one_div] at hi
    simpa only [hStep] using hi
  rw [sum_div]
  apply (sum_le_sum (fun a _ => hPart a)).trans
  have hFold := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := q)
    (f := f) (fun a _ => hI _ _)
  have hx0 : x 0 = β := by simp [x]
  have hxq : x q = β + 1 := by dsimp [x]; rw [div_self hqR.ne']; ring
  rw [hFold, hx0, hxq, hPer.intervalIntegral_add_eq β 0]
  have hTail := ImprovedPacketTail.half_tail_with_slack j (3 : ℝ)
  rw [show (13/20 : ℝ)*3 = 39/20 by norm_num] at hTail
  simpa only [zero_add, f, A, Set.indicator, Set.mem_ofPred_eq] using hTail

private theorem odd_dilated_halfBlock_grid_le {q j : ℕ} (hq : 0 < q) (hOdd : q.Coprime 2)
    (hScale : 16 * (2 : ℝ)^j ≤ q) (v : ℕ) (β : ℝ) :
    (∑ a ∈ range q, halfBlockIndicator j ((2 : ℝ)^v * ((a : ℝ)/q + β))) ≤
      (q : ℝ) * (2 * Real.exp (39/20) * (3340081/4000000 : ℝ)^j) := by
  classical
  let s := (2 : ℝ)^v * β
  let f (t : ℝ) := halfBlockIndicator j (t+s)
  have hp : Function.Periodic f 1 := by
    intro t
    change halfBlockIndicator j (t+1+s) = halfBlockIndicator j (t+s)
    rw [show t+1+s = (t+s)+1 by ring]
    have h := packet_add_int j (t+s) 1
    simp only [Int.cast_one] at h
    simp only [halfBlockIndicator, h]
  have he := sum_periodic_coprime_grid hq (hOdd.pow_right v) hp
  simp only [Nat.cast_pow, Nat.cast_ofNat, f] at he
  simp_rw [mul_add]
  change (∑ a ∈ range q, halfBlockIndicator j ((2 : ℝ)^v * ((a : ℝ)/q) + s)) ≤ _
  rw [he]
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hq : 0 < (q : ℝ))).mp
    (halfBlock_grid_le hq hScale s)).trans_eq (mul_comm _ _)

private theorem halfBlock_count {m j : ℕ} (hj : 0 < j) (hB : j + 4 ≤ m/j)
    (t : ℝ) (ht : (m : ℝ)/2 - 2 < packet m t) :
    ((m/j : ℕ) : ℝ) ≤ ((j : ℝ)+2) *
      ∑ i ∈ range (m/j), halfBlockIndicator j ((2 : ℝ)^(i*j)*t) := by
  let b := m/j
  let r := m%j
  have hsplit : b*j+r=m := by dsimp only [b,r]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hPack : packet m t =
      (∑ i ∈ range b, packet j ((2 : ℝ)^(i*j)*t)) + packet r ((2 : ℝ)^(b*j)*t) := by
    calc
      _ = packet (b*j+r) t := congrArg (fun k => packet k t) hsplit.symm
      _ = _ := by rw [packet_prefix_tail, packet_eq_sum_equal_segments]
  have hEach (x : ℝ) : packet j x ≤ (j : ℝ)/2-2 + ((j : ℝ)+2)*halfBlockIndicator j x := by
    unfold halfBlockIndicator
    split
    · linarith only [packet_le_length j x, Nat.cast_nonneg (α := ℝ) j]
    · rename_i h
      simpa using le_of_not_gt h
  have hsum := sum_le_sum (s := range b) (fun i (_ : i ∈ range b) => hEach ((2 : ℝ)^(i*j)*t))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  rw [hPack] at ht
  have hR : (r : ℝ) < j := Nat.cast_lt.mpr (Nat.mod_lt m hj)
  have hm : (b : ℝ)*j+r=m := by exact_mod_cast hsplit
  have hb : (j : ℝ)+4 ≤ b := by exact_mod_cast hB
  have hTail := packet_le_length r ((2 : ℝ)^(b*j)*t)
  change (b : ℝ) ≤ _
  linarith only [ht, hTail, hsum, hR, hm, hb, Nat.cast_nonneg (α := ℝ) j]

/-- An odd grid tests near half-height on each short block, at a cost
linear in the block length. -/
theorem odd_shifted_packet_grid_half_blocks_le {m q j : ℕ} (hq : 0 < q)
    (hOdd : q.Coprime 2) (hj : 0 < j) (hB : j+4 ≤ m/j)
    (hScale : 16*(2 : ℝ)^j ≤ q) (β : ℝ) (w : ℝ → ℝ) (hw : ∀ t, w t ≤ 1)
    (hlow : ∀ t, packet m t ≤ (m : ℝ)/2-2 → w t ≤ 0) :
    (∑ a ∈ range q, w ((a : ℝ)/q+β)) ≤
      (q : ℝ) * (((j : ℝ)+2) * (2*Real.exp (39/20)*(3340081/4000000 : ℝ)^j)) := by
  let b := m/j
  let x (a : ℕ) := (a : ℝ)/q+β
  let f (a i : ℕ) := halfBlockIndicator j ((2 : ℝ)^(i*j)*x a)
  let C := 2*Real.exp (39/20)*(3340081/4000000 : ℝ)^j
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (by dsimp only [b]; omega)
  have hJ : 0 ≤ (j : ℝ)+2 := by positivity
  have hPt (a : ℕ) : (b : ℝ)*w (x a) ≤ ((j : ℝ)+2) * ∑ i ∈ range b, f a i := by
    by_cases ht : packet m (x a) ≤ (m : ℝ)/2-2
    · exact (mul_nonpos_of_nonneg_of_nonpos hb.le (hlow _ ht)).trans
        (mul_nonneg hJ (sum_nonneg (fun i _ => halfBlockIndicator_nonneg _ _)))
    · exact (mul_le_of_le_one_right hb.le (hw _)).trans
        (halfBlock_count hj hB _ (lt_of_not_ge ht))
  have hC (i : ℕ) : (∑ a ∈ range q, f a i) ≤ (q : ℝ)*C :=
    odd_dilated_halfBlock_grid_le hq hOdd hScale (i*j) β
  have hSum := sum_le_sum (s := range q) (fun a _ => hPt a)
  rw [← mul_sum, ← mul_sum, sum_comm (s := range q) (t := range b)] at hSum
  apply le_of_mul_le_mul_left ?_ hb
  calc
    _ ≤ _ := hSum
    _ ≤ ((j : ℝ)+2) * ((b : ℝ)*((q : ℝ)*C)) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum (fun i (_ : i ∈ range b) => hC i)).trans_eq (by simp)) hJ
    _ = _ := by dsimp only [C]; ring

end Goldbach.PrivateResearch

namespace Goldbach.PrivateResearch

private theorem primitiveFiberRatio_le_of_grid {q s : ℕ}
    [NeZero q] [NeZero s] (hs : s ∣ q)
    (D : Set ℝ) (β : ℝ) (b : (ZMod s)ˣ)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrid : ∀ γ : ℝ, (∑ a ∈ range (q/s), if (a : ℝ)/(q/s:ℕ)+γ ∈ D then
      (1:ℝ) else 0) ≤ (↑(q/s:ℕ):ℝ)*C) :
    primitiveFiberSelectionRatio hs D β b ≤ ((q : ℝ)/q.totient)*C := by
  classical
  let d := q/s
  let U := univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b)
  let A := univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hs a = b ∧
      ((a : ZMod q).val : ℝ)/q+β ∈ D)
  have hU : 0 < (U.card : ℝ) := by
    obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective hs b
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hSize : (U.card : ℝ) * (s.totient : ℝ) = (q.totient : ℝ) := by
    exact_mod_cast primitiveUnitFiber_card_mul_totient hs b
  have hDSize : (d : ℝ) * (s : ℝ) = (q : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_cancel' hs
  have hFiber : (d : ℝ) ≤ ((q : ℝ)/q.totient) * U.card := by
    apply (mul_le_mul_iff_of_pos_right hsR).mp
    calc
      _ = (q : ℝ) := hDSize
      _ = ((q : ℝ)/q.totient) * ((U.card : ℝ) * (s.totient : ℝ)) := by
        rw [hSize, div_mul_cancel₀ _ hφ.ne']
      _ ≤ ((q : ℝ)/q.totient) * ((U.card : ℝ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.totient_le s)) (by positivity)) (by positivity)
      _ = _ := by ring
  let w (t : ℝ) : ℝ := if t ∈ D then 1 else 0
  let γ := ((b : ZMod s).val : ℝ) / q + β
  have hA : (A.card : ℝ) ≤ (d : ℝ)*C := by
    refine (Nat.cast_le.mpr (primitiveUnitFiber_filter_card_le_grid hs b β (· ∈ D))).trans ?_
    simp only [add_assoc]
    simpa only [w,← sum_filter,sum_const,nsmul_eq_mul,mul_one,one_mul,γ,d,mul_assoc,mul_left_comm,mul_comm]
      using hGrid γ
  change (A.card : ℝ)/(U.card : ℝ) ≤ _
  apply (div_le_iff₀ hU).mpr
  calc
    _ ≤ (d : ℝ)*C := hA
    _ ≤ (((q : ℝ)/q.totient)*U.card)*C := mul_le_mul_of_nonneg_right hFiber hC
    _ = _ := by ring

end Goldbach.PrivateResearch

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

private theorem block_length_fits {k : ℕ} (hk : 32 ≤ k) :
    4 * ((120*k+4)*(120*k)) ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : 32 ≤ k
    · rw [pow_succ]
      apply le_trans _ (Nat.mul_le_mul_right 2 (ih hk'))
      nlinarith only [Nat.mul_le_mul_left k (show 3 ≤ k by omega), show 1 ≤ k by omega]
    · have he : k = 31 := by omega
      subst k
      norm_num

noncomputable def tightGridConstant : ℝ := 2 * Real.exp (39/20) * (2:ℝ)^30

private theorem tightGridConstant_nonneg : 0 ≤ tightGridConstant := by
  unfold tightGridConstant
  positivity

private theorem eventually_odd_cofactor_grid_le :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r.Coprime 2 → (conductorLogScale n)^124 ≤ r →
      ∀ (w : ℝ → ℝ), (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n : ℝ)/2-2 → w t ≤ 0) → ∀ β : ℝ,
      (∑ a ∈ range r, w ((a : ℝ)/r + β)) ≤
        (r : ℝ) * (tightGridConstant / (conductorLogScale n : ℝ)^29) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    conductorLogScale_tendsto.eventually_ge_atTop ((2:ℝ)^32)] with n hn hLarge
  intro r hOdd hr w hw hlow β
  let T := conductorLogScale n
  let k := Nat.log 2 T
  let j := 120*k
  have hT : 2 ≤ T := Nat.le_add_right 2 _
  have hT0 : 0 < T := by omega
  have hTr : 0 < (T:ℝ) := Nat.cast_pos.mpr hT0
  have hTk : (2:ℕ)^k ≤ T := Nat.pow_log_le_self 2 hT0.ne'
  have hk : 32 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (by exact_mod_cast hLarge)
  have hj : 0 < j := by dsimp only [j]; omega
  have hFit : 4*((j+4)*j) ≤ T := (block_length_fits hk).trans hTk
  have hLog : Nat.log 2 (n+2) ≤ Nat.log 2 n+1 := by
    rw [← Nat.log_mul_base Nat.one_lt_two (show n ≠ 0 by omega)]
    exact Nat.log_mono_right (by omega)
  have hM : T ≤ 2*length n+4 := by dsimp only [T,conductorLogScale,length]; omega
  have hBlocks : j+4 ≤ length n/j := by
    apply (Nat.le_div_iff_mul_le hj).mpr
    have hp : 2 ≤ (j+4)*j := by
      calc
        _ ≤ (j+4)*1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hj
    omega
  have hJ : (j:ℝ)+2 ≤ T := by
    exact_mod_cast (show j+2 ≤ T from calc
      _ ≤ (j+4)*1 := by omega
      _ ≤ (j+4)*j := Nat.mul_le_mul_left _ hj
      _ ≤ T := by omega)
  have hScale : 16*(2:ℝ)^j ≤ r := by
    have hr' : 16*(2:ℕ)^j ≤ r := calc
      _ ≤ T^4*T^120 := Nat.mul_le_mul
        (Nat.pow_le_pow_left hT 4)
        (by rw [show j = k*120 by dsimp only [j]; omega,pow_mul]; exact Nat.pow_le_pow_left hTk _)
      _ = T^124 := by rw [← pow_add]
      _ ≤ _ := hr
    exact_mod_cast hr'
  have hR0 : 0 < r := (pow_pos hT0 124).trans_le hr
  let c : ℝ := 3340081/4000000
  have hDecay : c^j ≤ ((2:ℝ)^(30*k))⁻¹ := calc
    _ = (c^4)^(30*k) := by rw [← pow_mul]; congr 1; dsimp only [j]; omega
    _ ≤ ((1:ℝ)/2)^(30*k) := pow_le_pow_left₀ (by norm_num [c]) (by norm_num [c]) _
    _ = _ := by rw [one_div,inv_pow]
  have hTup : (T:ℝ) ≤ 2*(2:ℝ)^k := by
    have hUp := (Nat.lt_pow_succ_log_self Nat.one_lt_two T).le
    change T ≤ (2:ℕ)^(k+1) at hUp
    rw [pow_succ, mul_comm] at hUp
    exact_mod_cast hUp
  have hPow : (T:ℝ)^30 ≤ (2:ℝ)^30 * (2:ℝ)^(30*k) := calc
    _ ≤ (2*(2:ℝ)^k)^30 := pow_le_pow_left₀ hTr.le hTup _
    _ = _ := by rw [mul_pow,←pow_mul,mul_comm k 30]
  have hDecay' : c^j ≤ (2:ℝ)^30/(T:ℝ)^30 := by
    apply (le_div_iff₀ (pow_pos hTr 30)).mpr
    calc
      _ ≤ ((2:ℝ)^(30*k))⁻¹ * ((2:ℝ)^30*(2:ℝ)^(30*k)) :=
        mul_le_mul hDecay hPow (by positivity) (by positivity)
      _ = _ := by field_simp
  have hBound := odd_shifted_packet_grid_half_blocks_le hR0 hOdd hj hBlocks hScale β w hw hlow
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r))
  change ((j:ℝ)+2)*(2*Real.exp (39/20)*c^j) ≤ _
  calc
    _ ≤ (T:ℝ)*(2*Real.exp (39/20)*((2:ℝ)^30/(T:ℝ)^30)) := by gcongr
    _ = _ := by unfold tightGridConstant; field_simp [hTr.ne']; ring

/-- Integer cutoff for the sharper conductor projection. -/
def tightConductorRowCutoff (T q : ℕ) : ℕ := q / (T^12*T^124)

/-- The sharper projection has uniformly small weight on every regular row. -/
theorem eventually_tight_short_conductor_weight_le :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, ∀ [NeZero q], q ≤ n →
      conductorRegular (conductorLogScale n) q → ∀ (S : Finset ℕ),
      (∀ a ∈ S, (length n : ℝ)/2-2 < packet (length n) ((a : ℝ)/q)) → ∀ a : ℕ,
      |staticLongShortConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
        q S a| ≤ tightGridConstant/(conductorLogScale n : ℝ)^4 := by
  filter_upwards [eventually_odd_cofactor_grid_le] with n hGrid
  intro q hq hqn hReg S hS a
  let T := conductorLogScale n
  let B := T^12
  let R := T^124
  let K := tightConductorRowCutoff T q
  have hT0 : 0<T := by unfold T conductorLogScale; omega
  have hTr : 0<(T:ℝ) := Nat.cast_pos.mpr hT0
  have hB : 0<B := pow_pos hT0 _
  have hR : 0<R := pow_pos hT0 _
  have hΦ : (q:ℝ)/q.totient ≤ (T:ℝ) := by
    apply (totient_ratio_le_one_add_natLog (NeZero.pos q)).trans
    exact_mod_cast (show 1+Nat.log 2 q ≤ T from by
      dsimp only [T,conductorLogScale]
      have := Nat.log_mono_right (b:=2) (show q ≤ n+2 by omega)
      omega)
  have hCard : (q.divisors.card:ℝ) ≤ (T:ℝ)^12 := by exact_mod_cast hReg.1
  have hCf : 0 ≤ tightGridConstant/(T:ℝ)^29 := div_nonneg tightGridConstant_nonneg (by positivity)
  have hRoot : (↑(K^2 : ℕ) : ℝ)^(1/2 : ℝ) = K := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) K)]
    norm_num
  have hF := @staticShortConductorWeight_le_of_fiber_budget (K^2) q hq S
    (((q:ℝ)/q.totient)*(tightGridConstant/(T:ℝ)^29))
    (mul_nonneg (by positivity) hCf)
  apply (hF ?_ a).trans
  · calc
      _ ≤ ((T:ℝ)^12)^2*((T:ℝ)*(tightGridConstant/(T:ℝ)^29)) := by gcongr
      _ = tightGridConstant/(T:ℝ)^4 := by field_simp [hTr.ne']
  intro s hs hCut hs₀ b
  rw [hRoot] at hCut
  have hsK : s ≤ q/(B*R) := by exact_mod_cast hCut
  have hSize : B*R ≤ q/s := by
    apply (Nat.le_div_iff_mul_le (NeZero.pos s)).mpr
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le (Nat.mul_pos hB hR)).mp hsK
  have hdPos : 0 < q/s := (Nat.mul_pos hB hR).trans_le hSize
  obtain ⟨k,r,hrOdd,he⟩ := Nat.exists_eq_two_pow_mul_odd hdPos.ne'
  have hdq : q/s ∣ q := Nat.div_dvd_of_dvd hs
  have hkq : 2^k ∣ q := dvd_trans (Dvd.intro r he.symm) hdq
  have hRr : R ≤ r := by
    exact Nat.le_of_mul_le_mul_left ((he ▸ hSize).trans
      (Nat.mul_le_mul_right r (regular_two_power_le hT0 hReg k hkq))) hB
  have hr0 : 0 < r := hR.trans_le hRr
  let D := staticNumeratorPointSet q S
  let w (t : ℝ) : ℝ := if t ∈ D then 1 else 0
  classical
  have hw (t : ℝ) : w t ≤ 1 := by dsimp only [w]; split <;> norm_num
  have hLow (t : ℝ) (ht : packet (length n) t ≤ (length n : ℝ)/2-2) : w t ≤ 0 := by
    have hnt : t ∉ D := by
      rintro ⟨z,hz,rfl⟩
      exact (not_lt_of_ge ht) (hS z hz)
    simp only [w,ite_eq_right hnt,le_refl]
  apply primitiveFiberRatio_le_of_grid hs D 0 b hCf
  intro γ
  rw [he]
  exact shifted_grid_count_le_of_cofactor (by positivity : 0<2^k) hr0 w
    (hGrid r (Nat.coprime_two_right.mpr hrOdd) hRr w hw hLow) γ

/-- The surviving terms have a strictly bounded gcd with the row modulus. -/
theorem tight_conductor_cutoff_lt_lag_iff {T q : ℕ} (hT : 0<T) (hq : 0<q) (h : ℤ) :
    tightConductorRowCutoff T q < staticLagAdditiveConductor q h ↔
      q.gcd h.natAbs < T^136 := by
  let g := q.gcd h.natAbs
  have hgq : g ∣ q := Nat.gcd_dvd_left q _
  have hProd : q/g*g=q := Nat.div_mul_cancel hgq
  have hPos : 0<q/g := Nat.div_pos (Nat.le_of_dvd hq hgq) (Nat.gcd_pos_of_pos_left _ hq)
  have hB : 0<T^12*T^124 := by positivity
  change q/(T^12*T^124)<q/g ↔ g<T^136
  rw [Nat.div_lt_iff_lt_mul hB]
  conv_lhs => lhs; rw [← hProd]
  rw [Nat.mul_lt_mul_left hPos,← pow_add]

noncomputable def tightGuardedCofactorRemainder (n : ℕ) (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
    ∑ a ∈ reducedNumerators q,
      staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
        q (A q) a * ‖frozenCubePrimeLogSeries n ((a : ℝ)/q)‖^2

/-- The signed row contribution is exactly a finite sum with the sharper gcd filter. -/
theorem tight_weighted_energy_eq_gcd_filtered_pairs {n q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, staticLongHighConductorWeight
      ((tightConductorRowCutoff (conductorLogScale n) q)^2) q S a *
      ‖frozenCubePrimeLogSeries n ((a:ℝ)/q)‖^2) =
    (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ (cubeRetainedPrimes n).filter (fun l : ℕ =>
      q.gcd (((p:ℤ)-l).natAbs) < (conductorLogScale n)^136),
      ((Real.log p : ℂ)*(Real.log l : ℂ)) * signedPrimitiveLag (q := q)
        (reducedNumerators q) (staticLongHighConductorWeight
          ((tightConductorRowCutoff (conductorLogScale n) q)^2) q S) ((p:ℤ)-l)).re := by
  have hT : 0 < conductorLogScale n := by unfold conductorLogScale; omega
  rw [weighted_energy_eq_conductor_filtered_pairs _ S hS]
  simp_rw [tight_conductor_cutoff_lt_lag_iff hT (NeZero.pos q)]

private theorem eventually_guarded_cofactor_remainders_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ regularLongDenominators n, ∀ a ∈ A q,
        (length n : ℝ)/2-2 < packet (length n) ((a : ℝ)/q)) →
      |guardedCofactorRemainder n A - tightGuardedCofactorRemainder n A| ≤ ε*(n:ℝ) := by
  let C : ℝ := 2*Real.log 4+1
  let D : ℝ := tightGridConstant+24*Real.exp 1
  have hD : 0 ≤ D := add_nonneg tightGridConstant_nonneg (by positivity)
  filter_upwards [eventually_staticCompleteCenterEnergy_le, eventually_long_denominators_large,
    eventually_tight_short_conductor_weight_le,
    conductorLogScale_tendsto.eventually_ge_atTop (D*C/ε)] with n hComplete hLong hTight hGrow
  intro A hA
  let T := conductorLogScale n
  let G := regularLongDenominators n
  let δ := D/(T:ℝ)^4
  let V (q a : ℕ) := ‖frozenCubePrimeLogSeries n ((a:ℝ)/q)‖^2
  let w (q a : ℕ) := staticLongHighConductorWeight ((conductorRowCutoff T q)^2) q (A q) a
    - staticLongHighConductorWeight ((tightConductorRowCutoff T q)^2) q (A q) a
  have hT : 2 ≤ T := Nat.le_add_right 2 _
  have hTr : (1:ℝ) ≤ T := by exact_mod_cast (show 1≤T by omega)
  have hTpos : 0 < (T:ℝ) := zero_lt_one.trans_le hTr
  have hδ : 0 ≤ δ := div_nonneg hD (by positivity)
  have hPoint (q : ℕ) (hq : q ∈ G) (a : ℕ) : |w q a| ≤ δ := by
    have hRow := hLong q (mem_filter.mp hq).1
    have hq0 : 0 < q := by omega
    let : NeZero q := ⟨hq0.ne'⟩
    have hOld := regular_shortConductorWeight_le hRow.2.1 hT (mem_filter.mp hq).2
      (A q) (hA q hq) a
    have hNew := hTight q hRow.2.1 (mem_filter.mp hq).2 (A q) (hA q hq) a
    change |w q a| ≤ (tightGridConstant+24*Real.exp 1)/(T:ℝ)^4
    rw [add_div]
    have hEq : w q a =
        staticLongShortConductorWeight ((tightConductorRowCutoff T q)^2) q (A q) a -
          staticLongShortConductorWeight ((conductorRowCutoff T q)^2) q (A q) a := by
      simp only [w, staticLongHighConductorWeight]; ring
    rw [hEq]
    exact (abs_sub _ _).trans (add_le_add hNew hOld)
  have hDiff : guardedCofactorRemainder n A - tightGuardedCofactorRemainder n A =
      ∑ q ∈ G, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q, w q a * V q a := by
    unfold guardedCofactorRemainder tightGuardedCofactorRemainder
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [← sub_mul]
  have hBase : |guardedCofactorRemainder n A - tightGuardedCofactorRemainder n A| ≤
      δ * staticPrimitiveSelectedEnergy n G reducedNumerators := by
    rw [hDiff]
    unfold staticPrimitiveSelectedEnergy
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro q hq
    have hWidth : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
    rw [abs_mul, abs_of_nonneg hWidth, mul_left_comm δ]
    apply mul_le_mul_of_nonneg_left _ hWidth
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro a _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ V q a from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hPoint q hq a) (sq_nonneg _)
  have hAll := hComplete G (fun q hq => by
    have hRow := (mem_filter.mp hq).1
    exact ⟨(hLong q hRow).1,(mem_Ioc.mp hRow).1,(hLong q hRow).2.1⟩)
  have hCut : D*C/(T:ℝ)^3 ≤ ε := by
    apply (div_le_iff₀ (pow_pos hTpos 3)).mpr
    have hp : (T:ℝ) ≤ (T:ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hTr (by decide : 1 ≤ 3)
    exact ((div_le_iff₀ hε).mp (hGrow.trans hp)).trans_eq (mul_comm _ _)
  calc
    _ ≤ δ * staticPrimitiveSelectedEnergy n G reducedNumerators := hBase
    _ ≤ δ * (C*n*(1+Real.log n)) := mul_le_mul_of_nonneg_left hAll hδ
    _ ≤ δ * (C*n*T) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (conductorLogScale_log_le n) (by dsimp only [C]; positivity)) hδ
    _ = (D*C/(T:ℝ)^3)*n := by dsimp [δ]; field_simp [hTpos.ne']
    _ ≤ ε*n := mul_le_mul_of_nonneg_right hCut (Nat.cast_nonneg _)

/-- The half-block projection costs an arbitrarily small linear margin
in the full frozen integral. -/
theorem eventually_mask_energy_le_tightGuardedCofactorRemainder {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ‖frozenCubePrimeLogSeries n u‖^2) t) ≤
        tightGuardedCofactorRemainder n (sharpGuardedHigherPeakNumerators n) + ε*(n:ℝ) := by
  have he : 0 < ε/2 := half_pos hε
  filter_upwards [eventually_mask_energy_le_guardedCofactorRemainder he,
    eventually_guarded_cofactor_remainders_close he] with n hOld hClose
  have hBound := hClose (sharpGuardedHigherPeakNumerators n) (fun q _ a ha => by
    have hGuarded := ((mem_intermediatePeakNumeratorsWithin n q a _).mp
      (mem_filter.mp ha).1).1
    have hSelected := (mem_filter.mp hGuarded).1
    have h := (mem_filter.mp hSelected).2.1
    linarith only [h])
  have hOneSide := (le_abs_self _).trans hBound
  linarith only [hOld,hOneSide]

/-- A strict linear bound on the sharper signed remainder suffices for the frozen target. -/
theorem frozenTargetOfTightGuardedCofactorMargin {c : ℝ} (hc : c < 1/2304)
    (hRows : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n = 6*k) →
      tightGuardedCofactorRemainder n (sharpGuardedHigherPeakNumerators n) ≤ c*(n:ℝ)) :
    leasedStatement := by
  let ε : ℝ := 1/2304-c
  have he : 0 < ε := sub_pos.mpr hc
  apply frozenTargetOfMaskEnergy
  filter_upwards [eventually_mask_energy_le_tightGuardedCofactorRemainder he, hRows]
    with n hEnergy hSigned
  intro hEven hSix
  have hEq : c*(n:ℝ)+ε*n = n/2304 := by dsimp [ε]; ring
  linarith only [hEnergy,hSigned hEven hSix,hEq]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.odd_shifted_packet_grid_half_blocks_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.tight_conductor_cutoff_lt_lag_iff
#print axioms Goldbach.PrivateResearch.FrozenFarey.tight_weighted_energy_eq_gcd_filtered_pairs
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_mask_energy_le_tightGuardedCofactorRemainder
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfTightGuardedCofactorMargin




