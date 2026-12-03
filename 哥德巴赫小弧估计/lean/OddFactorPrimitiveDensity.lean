import RamanujanModelTail

open Filter Finset

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private theorem prod_le_card_mul_prod_sub_one (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card+1) * ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp : 2 ≤ p := hs p (mem_insert_self _ _)
    have hps : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have hsub : s ⊆ Ico 2 p := fun x hx =>
      mem_Ico.mpr ⟨hs x (mem_insert_of_mem hx),hmax x hx⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hmul : p*(s.card+1) ≤ (s.card+1+1)*(p-1) := by
      calc
        _ = (p-1+1)*(s.card+1) := congrArg (fun a : ℕ => a*(s.card+1)) (by omega)
        _ = (s.card+1)*(p-1)+(s.card+1) := by ring
        _ ≤ (s.card+1)*(p-1)+(p-1) := Nat.add_le_add_left (by omega) _
        _ = _ := by ring
    rw [prod_insert hps,prod_insert hps,card_insert_of_notMem hps]
    calc
      _ ≤ p*((s.card+1)*∏ x ∈ s, (x-1)) :=
        Nat.mul_le_mul_left p (ih (fun x hx => hs x (mem_insert_of_mem hx)))
      _ = (p*(s.card+1))*(∏ x ∈ s, (x-1)) := by ring
      _ ≤ ((s.card+1+1)*(p-1))*(∏ x ∈ s, (x-1)) := Nat.mul_le_mul_right _ hmul
      _ = _ := by ring

/-- Euler's product and an ordered-prime comparison bound the ratio by
the number of prime factors, with no power loss in the modulus. -/
theorem totient_ratio_le_one_add_natLog {q : ℕ} (hq : 0 < q) :
    (q:ℝ)/(q.totient:ℝ) ≤ 1 + (Nat.log 2 q:ℝ) := by
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hPrime (p : ℕ) (hp : p ∈ q.primeFactors) : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hprod := prod_le_card_mul_prod_sub_one q.primeFactors hPrime
  have hpos : 0 < ∏ p ∈ q.primeFactors, (p-1) := Finset.prod_pos (fun p hp => by
    have h := hPrime p hp
    omega)
  have hcard : q.primeFactors.card ≤ Nat.log 2 q := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    calc
      _ = ∏ _p ∈ q.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod hPrime
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hqφ : q ≤ (q.primeFactors.card+1)*q.totient := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = q.totient * ∏ p ∈ q.primeFactors, p := (Nat.totient_mul_prod_primeFactors q).symm
      _ ≤ q.totient*((q.primeFactors.card+1)*∏ p ∈ q.primeFactors, (p-1)) :=
        Nat.mul_le_mul_left _ hprod
      _ = _ := by ring
  apply (div_le_iff₀ hφ).mpr
  have hqφR : (q:ℝ) ≤ ((q.primeFactors.card:ℝ)+1)*(q.totient:ℝ) := by exact_mod_cast hqφ
  exact hqφR.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
    q.primeFactors.card+1 ≤ 1 + Nat.log 2 q)) hφ.le)

private theorem natLog_two_mul_log_two_le_log {d : ℕ} (hd : 0 < d) :
    (Nat.log 2 d:ℝ) * Real.log 2 ≤ Real.log (d:ℝ) := by
  have hp : (2:ℝ)^(Nat.log 2 d) ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hp

private theorem log_le_natLog_two_succ_mul_log (d : ℕ) (hd : 0 < d) :
    Real.log (d:ℝ) ≤ ((Nat.log 2 d:ℝ)+1) * Real.log 2 := by
  have hp : (d:ℝ) < (2:ℝ)^(Nat.log 2 d+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using
    Real.log_le_log (Nat.cast_pos.mpr hd) hp.le

private theorem log_two_le_four_fifths : Real.log 2 ≤ (4/5:ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  exact (by norm_num : (2:ℝ) ≤ 1+4/5+(4/5)^2/2).trans
    (Real.quadratic_le_exp_of_nonneg (by norm_num))

private theorem log_one_add_log_tendsto :
    Tendsto (fun n : ℕ => 1 + Real.log (n:ℝ)) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem eventually_log_factor_segment :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (1+Real.log (n:ℝ))^(1000:ℝ) ≤ (d:ℝ) →
      let j := min (length n/24) (Nat.log 2 d-4)
      0 < j ∧ 24 ≤ length n/j ∧ 16*(2:ℝ)^j ≤ d ∧
        Real.exp (3/50-(j:ℝ)/250) ≤ Real.exp 1/(1+Real.log (n:ℝ))^5 := by
  have hSlow := log_one_add_log_tendsto.eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound (show (0:ℝ)<1/60000 by norm_num))
  have hLlog := (Real.tendsto_log_atTop.comp log_one_add_log_tendsto).eventually_ge_atTop (1:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hSlow,hLlog] with n hn hSlowN hLlogN
  intro d hd
  let L := 1+Real.log (n:ℝ)
  let m := length n
  let D := Nat.log 2 d
  let j := min (m/24) (D-4)
  change 0 < j ∧ 24 ≤ m/j ∧ 16*(2:ℝ)^j ≤ d ∧ Real.exp (3/50-(j:ℝ)/250) ≤ Real.exp 1/L^5
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  have hLlogN : 1 ≤ Real.log L := hLlogN
  have hSlowN : ‖Real.log L‖ ≤ 1/60000 * ‖L^(1:ℝ)‖ := hSlowN
  rw [Real.norm_of_nonneg (zero_le_one.trans hLlogN),Real.rpow_one,Real.norm_of_nonneg hL.le] at hSlowN
  change L^(1000:ℝ) ≤ (d:ℝ) at hd
  have hLpow : 0 < L^(1000:ℝ) := Real.rpow_pos_of_pos hL _
  have hdR : 0 < (d:ℝ) := hLpow.trans_le hd
  have hd0 : 0 < d := Nat.cast_pos.mp hdR
  have hDlog : 1000 * Real.log L ≤ Real.log (d:ℝ) := by
    have h := Real.log_le_log hLpow hd
    simpa only [Real.log_rpow hL] using h
  have hDupper : Real.log (d:ℝ) ≤ ((D:ℝ)+1)*(4/5) :=
    (log_le_natLog_two_succ_mul_log d hd0).trans
      (mul_le_mul_of_nonneg_left log_two_le_four_fifths (by positivity))
  have hD4 : 4 ≤ D := by
    have h : (4:ℝ) ≤ D := by linarith only [hDlog,hDupper,hLlogN]
    exact_mod_cast h
  have hDbound : 1250*Real.log L-5 ≤ ((D-4:ℕ):ℝ) := by
    rw [Nat.cast_sub hD4]
    push_cast
    linarith only [hDlog,hDupper]
  have hNupper : Real.log (n:ℝ) ≤ (Nat.log 2 n:ℝ)+1 :=
    (log_le_natLog_two_succ_mul_log n (by omega)).trans (by
      have h := mul_le_mul_of_nonneg_left (log_two_le_four_fifths.trans (by norm_num : (4/5:ℝ) ≤ 1))
        (show 0 ≤ (Nat.log 2 n:ℝ)+1 by positivity)
      simpa only [mul_one] using h)
  have hCap : (Nat.log 2 n:ℝ) ≤ 48*((m/24:ℕ):ℝ)+47 := by
    have h : Nat.log 2 n ≤ 48*(m/24)+47 := by dsimp only [m,length]; omega
    exact_mod_cast h
  have hMbound : 1250*Real.log L-5 ≤ ((m/24:ℕ):ℝ) := by
    dsimp only [L] at hSlowN
    linarith only [hSlowN,hNupper,hCap]
  have hJbound : 1250*Real.log L-5 ≤ (j:ℝ) := by
    dsimp only [j]
    rw [Nat.cast_min]
    exact le_min hMbound hDbound
  have hjR : 0 < (j:ℝ) := by linarith only [hLlogN,hJbound]
  have hj : 0 < j := Nat.cast_pos.mp hjR
  have hjm : 24*j ≤ m := by
    have hj' : j ≤ m/24 := min_le_left _ _
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mp hj'
  have hjD : 4+j ≤ D := by
    have hj' : j ≤ D-4 := min_le_right _ _
    omega
  have hscale : 16*(2:ℝ)^j ≤ d := by
    calc
      _ = (2:ℝ)^(4+j) := by rw [pow_add]; norm_num
      _ ≤ (2:ℝ)^D := pow_le_pow_right₀ (by norm_num) hjD
      _ ≤ _ := by exact_mod_cast Nat.pow_log_le_self 2 hd0.ne'
  refine ⟨hj,(Nat.le_div_iff_mul_le hj).mpr hjm,hscale,?_⟩
  rw [← Real.exp_log (pow_pos hL 5), ← Real.exp_sub, Real.log_pow, Real.exp_le_exp]
  push_cast
  linarith only [hJbound]

/-- For the sharp block length, an odd factor at least the thousandth log power
gives five powers of saving on the complete shifted grid. -/
theorem eventually_large_odd_factor_full_grid_le :
    ∀ᶠ n : ℕ in atTop, ∀ {b d : ℕ}, 0 < b → d.Coprime 2 →
      (1+Real.log (n:ℝ))^(1000:ℝ) ≤ (d:ℝ) →
      ∀ (w : ℝ → ℝ), (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) → ∀ β : ℝ,
      (∑ a ∈ range (b*d), w ((a:ℝ)/(↑(b*d:ℕ):ℝ)+β)) ≤
        (↑(b*d:ℕ):ℝ)*(24*Real.exp 1/(1+Real.log (n:ℝ))^5) := by
  filter_upwards [eventually_log_factor_segment] with n hSegment
  intro b d hb hc hd w hw hlow β
  let j := min (length n/24) (Nat.log 2 d-4)
  obtain ⟨hj,hs,hscale,he⟩ := hSegment d hd
  have hdR : 0 < (d:ℝ) := (mul_pos (by norm_num) (pow_pos (by norm_num) _)).trans_le hscale
  have hd0 : 0 < d := Nat.cast_pos.mp hdR
  apply shifted_grid_count_le_of_cofactor hb hd0 w _ β
  intro s
  have hg := odd_shifted_packet_grid_average_le hd0 hc hj hs hscale s le_rfl w hw hlow
  have hGbound : (∑ a ∈ range d, w ((a:ℝ)/d+s))/d ≤ 24*Real.exp 1/(1+Real.log (n:ℝ))^5 := by
    calc
      _ ≤ 0+24*Real.exp (3/50-(j:ℝ)/250) := hg
      _ ≤ _ := by rw [zero_add,mul_div_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num)
  simpa only [mul_comm] using (div_le_iff₀ hdR).mp hGbound

/-- An arbitrary set of selected numerators has primitive-normalized weight
at most `48e/L^4` for moduli with a large odd factor. -/
theorem eventually_large_odd_factor_primitive_density_le :
    ∀ᶠ n : ℕ in atTop, ∀ {b d : ℕ}, 0 < b → d.Coprime 2 → b*d ≤ n →
      (1+Real.log (n:ℝ))^(1000:ℝ) ≤ (d:ℝ) →
      ∀ (A : Finset ℕ), A ⊆ range (b*d) → ∀ (w : ℝ → ℝ),
        (∀ t, 0 ≤ w t) → (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) → ∀ β : ℝ,
      (∑ a ∈ A, w ((a:ℝ)/(↑(b*d:ℕ):ℝ)+β)) / ((b*d).totient:ℝ) ≤
        48*Real.exp 1/(1+Real.log (n:ℝ))^4 := by
  filter_upwards [eventually_large_odd_factor_full_grid_le] with n hFull
  intro b d hb hc hqn hd A hA w hw₀ hw₁ hlow β
  let q := b*d
  let L := 1+Real.log (n:ℝ)
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_natCast_nonneg n]
  change L^(1000:ℝ) ≤ (d:ℝ) at hd
  have hLpow : 0 < L^(1000:ℝ) := Real.rpow_pos_of_pos hL _
  have hdR : 0 < (d:ℝ) := hLpow.trans_le hd
  have hd0 : 0 < d := Nat.cast_pos.mp hdR
  have hq0 : 0 < q := Nat.mul_pos hb hd0
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  have hLog : (Nat.log 2 q:ℝ)/2 ≤ Real.log (n:ℝ) := by
    calc
      _ = (Nat.log 2 q:ℝ)*(1/2) := by ring
      _ ≤ (Nat.log 2 q:ℝ)*Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ Real.log (q:ℝ) := natLog_two_mul_log_two_le_log hq0
      _ ≤ _ := Real.log_le_log (Nat.cast_pos.mpr hq0) (Nat.cast_le.mpr hqn)
  have hRatio : (q:ℝ)/(q.totient:ℝ) ≤ 2*L :=
    (totient_ratio_le_one_add_natLog hq0).trans (by dsimp only [L]; linarith only [hLog])
  have hA' : (∑ a ∈ A, w ((a:ℝ)/(q:ℝ)+β)) ≤ (q:ℝ)*(24*Real.exp 1/L^5) :=
    (sum_le_sum_of_subset_of_nonneg hA (fun a _ _ => hw₀ _)).trans
      (hFull hb hc hd w hw₁ hlow β)
  calc
    _ ≤ ((q:ℝ)*(24*Real.exp 1/L^5))/(q.totient:ℝ) := div_le_div_of_nonneg_right hA' hφ.le
    _ = ((q:ℝ)/(q.totient:ℝ))*(24*Real.exp 1/L^5) := by ring
    _ ≤ (2*L)*(24*Real.exp 1/L^5) := mul_le_mul_of_nonneg_right hRatio (by positivity)
    _ = _ := by change (2*L)*(24*Real.exp 1/L^5) = 48*Real.exp 1/L^4; field_simp; ring

theorem eventually_primitive_density_constant_le_inv_cube :
    ∀ᶠ n : ℕ in atTop,
      48*Real.exp 1/(1+Real.log (n:ℝ))^4 ≤ 1/(1+Real.log (n:ℝ))^3 := by
  filter_upwards [log_one_add_log_tendsto.eventually_ge_atTop (48*Real.exp 1)] with n hn
  let L := 1+Real.log (n:ℝ)
  have hL : 0 < L := (show 0 < 48*Real.exp 1 by positivity).trans_le hn
  change 48*Real.exp 1/L^4 ≤ 1/L^3
  apply (div_le_div_iff₀ (pow_pos hL 4) (pow_pos hL 3)).mpr
  rw [one_mul,show L^4 = L*L^3 by ring]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg hL.le 3)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.totient_ratio_le_one_add_natLog
#print axioms Goldbach.PrivateResearch.eventually_large_odd_factor_full_grid_le
#print axioms Goldbach.PrivateResearch.eventually_large_odd_factor_primitive_density_le
#print axioms Goldbach.PrivateResearch.eventually_primitive_density_constant_le_inv_cube
