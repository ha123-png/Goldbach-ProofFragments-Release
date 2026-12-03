import TightGuardedCofactor

open Filter Finset
open scoped Classical

namespace Goldbach.PrivateResearch.FrozenFarey

open ImprovedPacketTail (length packet)

noncomputable def tightPowerGridConstant : ℝ := 2 * Real.exp (39/20) * (2:ℝ)^45

private theorem powerBlock_length_fits {k : ℕ} (hk : 32 ≤ k) :
    4 * ((123*k+4)*(123*k)) ≤ 2^k := by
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

/-- Using full blocks of fifty gives a rational certificate for the stronger
geometric decay. The block length remains below 123 log₂ T. -/
theorem eventually_odd_cofactor_grid_power_le :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r.Coprime 2 → (conductorLogScale n)^124 ≤ r →
      ∀ (w : ℝ → ℝ), (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n : ℝ)/2-2 → w t ≤ 0) → ∀ β : ℝ,
      (∑ a ∈ range r, w ((a : ℝ)/r + β)) ≤
        (r : ℝ) * (tightPowerGridConstant / (conductorLogScale n : ℝ)^(63/2 : ℝ)) := by
  have hLogLittle := conductorLogScale_tendsto.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).bound
      (by norm_num : (0:ℝ)<1/500))
  have hQuarterLarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    conductorLogScale_tendsto).eventually_ge_atTop (4:ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    conductorLogScale_tendsto.eventually_ge_atTop ((2:ℝ)^32), hLogLittle, hQuarterLarge]
    with n hn hLarge hSmall hQuarter
  intro r hOdd hr w hw hlow β
  let T := conductorLogScale n
  let k := Nat.log 2 T
  let H := (123*k)/50
  let j := 50*H
  have hT0 : 0 < T := by dsimp [T,conductorLogScale]; omega
  have hTr : 0 < (T:ℝ) := Nat.cast_pos.mpr hT0
  have hT16 : 16 ≤ T := by
    exact_mod_cast ((by norm_num : (16:ℝ) ≤ 2^32).trans hLarge)
  have hTk : (2:ℕ)^k ≤ T := Nat.pow_log_le_self 2 hT0.ne'
  have hk : 32 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (by exact_mod_cast hLarge)
  have hJUpper : j ≤ 123*k := by
    dsimp [j,H]
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hJLower : 123*k < j+50 := by
    have he := Nat.mod_add_div (123*k) 50
    have hlt := Nat.mod_lt (123*k) (by norm_num : (0:ℕ)<50)
    dsimp [j,H]
    omega
  have hj : 0 < j := by omega
  have hFit : 4*((j+4)*j) ≤ T :=
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.add_le_add_right hJUpper 4) hJUpper)).trans
      ((powerBlock_length_fits hk).trans hTk)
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
  have hLog2 : (1/2 : ℝ) ≤ Real.log 2 :=
    by linarith only [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hKLog : ((k:ℝ))*Real.log 2 ≤ Real.log (T:ℝ) := by
    have hpow : (2:ℝ)^k ≤ (T:ℝ) := by exact_mod_cast hTk
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hSmall : ‖Real.log (T:ℝ)‖ ≤ (1/500:ℝ) * ‖(T:ℝ)^(1/4:ℝ)‖ := hSmall
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))),
    Real.norm_of_nonneg (by positivity : 0 ≤ (T:ℝ)^(1/4:ℝ))] at hSmall
  have hQuarter : 4 ≤ (T:ℝ)^(1/4:ℝ) := hQuarter
  have hJ : (j:ℝ)+2 ≤ (T:ℝ)^(1/4:ℝ) := by
    have hK := mul_le_mul_of_nonneg_left hLog2 (Nat.cast_nonneg (α := ℝ) k)
    have hJcast : (j:ℝ) ≤ 123*(k:ℝ) := by exact_mod_cast hJUpper
    linarith only [hSmall,hQuarter,hK,hJcast,hKLog]
  have hScale : 16*(2:ℝ)^j ≤ r := by
    have hr' : 16*(2:ℕ)^j ≤ r := calc
      _ ≤ T*T^123 := Nat.mul_le_mul hT16
        ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hJUpper).trans (by
          rw [Nat.mul_comm 123 k,pow_mul]
          exact Nat.pow_le_pow_left hTk _))
      _ = T^124 := by ring
      _ ≤ _ := hr
    exact_mod_cast hr'
  have hR0 : 0 < r := (pow_pos hT0 124).trans_le hr
  let c : ℝ := 3340081/4000000
  have hDecay : c^j ≤ (2:ℝ)^(-((13*H:ℕ):ℝ)) := calc
    _ = (c^50)^H := by change c^(50*H) = _; rw [pow_mul]
    _ ≤ ((1:ℝ)/(2:ℝ)^13)^H :=
      pow_le_pow_left₀ (by dsimp [c]; positivity) (by norm_num [c]) _
    _ = _ := by
      rw [one_div,inv_pow,← pow_mul,Real.rpow_neg (by norm_num),Real.rpow_natCast]
  have hTup : (T:ℝ) ≤ (2:ℝ)^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two T).le
  have hExponent : -((13*H:ℕ):ℝ)+((k+1:ℕ):ℝ)*(127/4) ≤ 45 := by
    have hh : 123*(k:ℝ) < 50*(H:ℝ)+50 := by
      exact_mod_cast (show 123*k < 50*H+50 from hJLower)
    push_cast
    linarith only [hh,Nat.cast_nonneg (α := ℝ) k]
  have hPower : c^j * (T:ℝ)^(127/4:ℝ) ≤ (2:ℝ)^45 := calc
    _ ≤ (2:ℝ)^(-((13*H:ℕ):ℝ))*(((2:ℝ)^(k+1))^(127/4:ℝ)) :=
      mul_le_mul hDecay (Real.rpow_le_rpow hTr.le hTup (by norm_num)) (by positivity) (by positivity)
    _ = (2:ℝ)^(-((13*H:ℕ):ℝ)+((k+1:ℕ):ℝ)*(127/4)) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2), ← Real.rpow_add (by norm_num)]
    _ ≤ (2:ℝ)^((45:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hExponent
    _ = _ := Real.rpow_natCast _ _
  have hDecay' : c^j ≤ (2:ℝ)^45/(T:ℝ)^(127/4:ℝ) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hTr _)).mpr hPower
  have hBound := odd_shifted_packet_grid_half_blocks_le hR0 hOdd hj hBlocks hScale β w hw hlow
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r))
  change ((j:ℝ)+2)*(2*Real.exp (39/20)*c^j) ≤ _
  calc
    _ ≤ (T:ℝ)^(1/4:ℝ)*(2*Real.exp (39/20)*((2:ℝ)^45/(T:ℝ)^(127/4:ℝ))) := by
      gcongr <;> dsimp [c] <;> positivity
    _ = tightPowerGridConstant * ((T:ℝ)^(1/4:ℝ)/(T:ℝ)^(127/4:ℝ)) := by
      unfold tightPowerGridConstant
      ring
    _ = _ := by
      rw [← Real.rpow_sub hTr, show (1/4 : ℝ)-127/4 = -(63/2) by norm_num,
        Real.rpow_neg hTr.le] <;> simp only [div_eq_mul_inv]

/- The next module-local fiber comparison uses the same cardinality argument
   as the private comparison in TightGuardedCofactor. -/

private theorem primitiveFiberRatio_le_of_power_grid {q s : ℕ}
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

/-- The short projection on every regular long row saves thirteen halves
of the conductor logarithm, uniformly on any selected half-packet subset. -/
theorem eventually_tight_short_conductor_weight_power_le :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, ∀ [NeZero q], q ≤ n →
      conductorRegular (conductorLogScale n) q → ∀ (S : Finset ℕ),
      (∀ a ∈ S, (length n : ℝ)/2-2 < packet (length n) ((a : ℝ)/q)) → ∀ a : ℕ,
      |staticLongShortConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
        q S a| ≤ tightPowerGridConstant/(conductorLogScale n : ℝ)^(13/2:ℝ) := by
  filter_upwards [eventually_odd_cofactor_grid_power_le] with n hGrid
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
  have hCf : 0 ≤ tightPowerGridConstant/(T:ℝ)^(63/2:ℝ) := div_nonneg (by unfold tightPowerGridConstant; positivity) (by positivity)
  have hRoot : (↑(K^2 : ℕ) : ℝ)^(1/2 : ℝ) = K := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) K)]
    norm_num
  have hF := @staticShortConductorWeight_le_of_fiber_budget (K^2) q hq S
    (((q:ℝ)/q.totient)*(tightPowerGridConstant/(T:ℝ)^(63/2:ℝ)))
    (mul_nonneg (by positivity) hCf)
  apply (hF ?_ a).trans
  · calc
      _ ≤ ((T:ℝ)^12)^2*((T:ℝ)*(tightPowerGridConstant/(T:ℝ)^(63/2:ℝ))) := by gcongr
      _ = tightPowerGridConstant * ((T:ℝ)^((25:ℕ):ℝ)/(T:ℝ)^(63/2:ℝ)) := by
        rw [Real.rpow_natCast]
        ring
      _ = tightPowerGridConstant/(T:ℝ)^(13/2:ℝ) := by
        rw [← Real.rpow_sub hTr, show ((25:ℕ):ℝ)-63/2 = -(13/2) by norm_num,
          Real.rpow_neg hTr.le] <;> simp only [div_eq_mul_inv]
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
  apply primitiveFiberRatio_le_of_power_grid hs D 0 b hCf
  intro γ
  rw [he]
  exact shifted_grid_count_le_of_cofactor (by positivity : 0<2^k) hr0 w
    (hGrid r (Nat.coprime_two_right.mpr hrOdd) hRr w hw hLow) γ

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_odd_cofactor_grid_power_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_tight_short_conductor_weight_power_le
