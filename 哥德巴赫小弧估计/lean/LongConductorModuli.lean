import LongConductorOddCofactor
import Mathlib.NumberTheory.Harmonic.Bounds

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

def conductorLogScale (n : ℕ) : ℕ := 2 + Nat.log 2 (n+2)

def conductorRegular (T q : ℕ) : Prop :=
  q.divisors.card ≤ T^12 ∧ ¬ 2^(Nat.log 2 (T^12)+1) ∣ q

instance (T q : ℕ) : Decidable (conductorRegular T q) :=
  inferInstanceAs (Decidable (_ ∧ _))

def conductorRowCutoff (T q : ℕ) : ℕ := q / (T^12 * T^480000)

theorem conductorLogScale_log_le (n : ℕ) :
    1 + Real.log (n : ℝ) ≤ (conductorLogScale n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero,Real.log_zero,add_zero,conductorLogScale,zero_add]
    exact_mod_cast (show 1 ≤ 2 + Nat.log 2 2 by omega)
  let k := Nat.log 2 (n+2)
  have hpow : (n : ℝ) ≤ (2 : ℝ)^(k+1) := by
    exact_mod_cast (show n ≤ 2^(k+1) from (Nat.le_add_right n 2).trans
      (Nat.lt_pow_succ_log_self (by decide : 1<2) (n+2)).le)
  have hLog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hpow
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hLog
  have hOne := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : (0:ℝ) ≤ (k:ℝ)+1)
  change 1 + Real.log (n:ℝ) ≤ (↑(2+k : ℕ) : ℝ)
  push_cast
  linarith only [hLog,hOne,Nat.cast_nonneg (α := ℝ) k]

theorem regular_two_power_le {T q : ℕ} (hT : 0<T) (h : conductorRegular T q)
    (k : ℕ) (hk : 2^k ∣ q) : 2^k ≤ T^12 := by
  by_cases he : k ≤ Nat.log 2 (T^12)
  · exact (Nat.pow_le_pow_right (by decide : 0<2) he).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero 12 hT.ne'))
  · exact False.elim (h.2 ((pow_dvd_pow 2 (by omega : Nat.log 2 (T^12)+1 ≤ k)).trans hk))

/-- The divisor count averaged over all positive denominators up to n. -/
theorem sum_divisor_card_le_log (n : ℕ) :
    ∑ q ∈ Ioc 0 n, (q.divisors.card : ℝ) ≤ (n : ℝ)*(1+Real.log n) := by
  classical
  let I := Ioc 0 n
  have hRep (q : ℕ) (hq : q ∈ I) : q.divisors = I.filter (· ∣ q) := by
    ext d
    have hQ := mem_Ioc.mp hq
    simp only [mem_filter, Nat.mem_divisors, I,mem_Ioc]
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hQ.1,(Nat.le_of_dvd hQ.1 hd).trans hQ.2⟩,hd⟩
    · rintro ⟨_,hd⟩; exact ⟨hd,hQ.1.ne'⟩
  have hCount : ∑ q ∈ I, (q.divisors.card : ℝ) = ∑ d ∈ I, (↑(n/d : ℕ) : ℝ) := by
    calc
      _ = ∑ q ∈ I, ∑ d ∈ I, if d ∣ q then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro q hq
        rw [hRep q hq, ← sum_filter]; simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.Ioc_filter_dvd_card_eq_div]
  have hI : I = Icc 1 n := by ext d; simp only [I,mem_Ioc,mem_Icc]; omega
  calc
    _ = _ := hCount
    _ ≤ ∑ d ∈ I, (n:ℝ)*(d:ℝ)⁻¹ := by
      apply sum_le_sum; intro d hd
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (Nat.cast_pos.mpr (mem_Ioc.mp hd).1)).mpr
        (by exact_mod_cast Nat.div_mul_le_self n d)
    _ = (n : ℝ)*(harmonic n : ℝ) := by
      rw [← mul_sum,hI,harmonic_eq_sum_Icc]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (Nat.cast_nonneg _)

/-- The denominators where the two-part or the number of divisors is too
large are counted before applying any spectral test. -/
theorem exceptional_conductor_moduli_card_le (n T : ℕ) (hT : 0<T) :
    ((Ioc 0 n).filter (fun q => ¬ conductorRegular T q)).card * (T : ℝ)^12 ≤
      (n : ℝ)*(2+Real.log n) := by
  classical
  let I := Ioc 0 n
  let A := I.filter (fun q : ℕ => T^12 < q.divisors.card)
  let d := 2^(Nat.log 2 (T^12)+1)
  let B := I.filter (fun q : ℕ => d ∣ q)
  have hSub : I.filter (fun q => ¬ conductorRegular T q) ⊆ A ∪ B := by
    intro q hq
    obtain ⟨hi,hn⟩ := mem_filter.mp hq
    by_cases h : q.divisors.card ≤ T^12
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, Classical.byContradiction (fun ha => hn ⟨h,ha⟩)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,Nat.lt_of_not_ge h⟩)
  have hA : (A.card : ℝ)*(T:ℝ)^12 ≤ (n:ℝ)*(1+Real.log n) := by
    calc
      _ = ∑ _q ∈ A, (T:ℝ)^12 := by simp
      _ ≤ ∑ q ∈ A, (q.divisors.card:ℝ) := sum_le_sum (fun q hq => by exact_mod_cast (mem_filter.mp hq).2.le)
      _ ≤ ∑ q ∈ I, (q.divisors.card:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := sum_divisor_card_le_log n
  have hB : (B.card : ℝ)*(T:ℝ)^12 ≤ n := by
    change ((Ioc 0 n).filter (fun q => d ∣ q)).card * (T:ℝ)^12 ≤ n
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_left (n/d)
      (Nat.lt_pow_succ_log_self (by decide : 1<2) (T^12)).le) (Nat.div_mul_le_self n d))
  have hCnt : ((I.filter (fun q => ¬ conductorRegular T q)).card : ℝ) ≤ (A.card:ℝ)+B.card := by
    exact_mod_cast ((card_le_card hSub).trans (card_union_le _ _))
  have hBudget := mul_le_mul_of_nonneg_right hCnt (by positivity : (0:ℝ) ≤ (T:ℝ)^12)
  rw [add_mul] at hBudget
  linarith only [hBudget,hA,hB]

/-- On regular rows the full projection up to the row cutoff has uniform
weight O(T^{-4}), including for spectrum-dependent half-packet subsets. -/
theorem regular_shortConductorWeight_le {n q T : ℕ} [NeZero q] (hqn : q ≤ n)
    (hT : 2 ≤ T) (hReg : conductorRegular T q) (S : Finset ℕ)
    (hS : ∀ a ∈ S, (ImprovedPacketTail.length n : ℝ)/2-2 <
      ImprovedPacketTail.packet (ImprovedPacketTail.length n) ((a : ℝ)/q)) (a : ℕ) :
    |staticLongShortConductorWeight ((conductorRowCutoff T q)^2) q S a| ≤
      24 * Real.exp 1 / (T : ℝ)^4 := by
  have hT0 : 0<T := by omega
  have hTr : 0<(T:ℝ) := Nat.cast_pos.mpr hT0
  have hR : 2^48 ≤ T^480000 := (Nat.pow_le_pow_left hT 48).trans
    (Nat.pow_le_pow_right hT0 (by decide : 48 ≤ 480000))
  have hw := staticShortConductorWeight_le_of_bounded_two_part hqn
    (pow_pos hT0 12) hR (regular_two_power_le hT0 hReg) S hS a
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hCard : (q.divisors.card : ℝ) ≤ (T:ℝ)^12 := by exact_mod_cast hReg.1
  have hPhi : (q:ℝ)/q.totient ≤ (T:ℝ)^12 := by
    apply le_trans _ hCard
    apply (div_le_iff₀ hφ).mpr
    rw [mul_comm]
    exact_mod_cast le_totient_mul_divisorCard (NeZero.pos q)
  have hPow : (↑(T^480000 : ℕ) : ℝ)^(-(1/12000) : ℝ) = ((T:ℝ)^40)⁻¹ := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul hTr.le]
    rw [show ((480000:ℕ):ℝ)*(-(1/12000):ℝ) = -((40:ℕ):ℝ) by norm_num,
      Real.rpow_neg hTr.le,Real.rpow_natCast]
  rw [hPow] at hw
  apply hw.trans
  calc
    _ ≤ ((T:ℝ)^12)^2 * (24*Real.exp 1*(T:ℝ)^12*((T:ℝ)^40)⁻¹) := by gcongr
    _ = _ := by field_simp [hTr.ne']

/-- Orthogonality removes exactly the additive lags up to any integer
cutoff K, while keeping the prime summation range fixed at n. -/
theorem weighted_energy_eq_conductor_filtered_pairs {n q : ℕ} [NeZero q]
    (K : ℕ) (S : Finset ℕ) (hS : S ⊆ reducedNumerators q) :
    (∑ a ∈ reducedNumerators q, staticLongHighConductorWeight (K^2) q S a *
      ‖frozenCubePrimeLogSeries n ((a:ℝ)/q)‖^2) =
    (∑ p ∈ cubeRetainedPrimes n, ∑ l ∈ (cubeRetainedPrimes n).filter (fun l : ℕ =>
      K < staticLagAdditiveConductor q ((p:ℤ)-l)),
      ((Real.log p : ℂ)*(Real.log l : ℂ)) * signedPrimitiveLag (q := q)
        (reducedNumerators q) (staticLongHighConductorWeight (K^2) q S) ((p:ℤ)-l)).re := by
  classical
  have hRoot : (↑(K^2 : ℕ) : ℝ)^(1/2 : ℝ) = K := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) K)]; norm_num
  let w := staticLongHighConductorWeight (K^2) q S
  have hW : ∑ a ∈ reducedNumerators q, w a = 0 := staticLongHighConductorWeight_sum (NeZero.pos q) hS
  have hPair := frozen_primitive_covariance_eq_retained_prime_pairs (q := q) (reducedNumerators q)
    (fun a ha => (mem_filter.mp ha).2) w hW n 0
  have hPhase (k : ℤ) : integerFourierPhase k 0 = 1 := by simp [integerFourierPhase]
  simp only [add_zero,hPhase,mul_one] at hPair
  rw [hPair]
  apply congrArg Complex.re
  apply sum_congr rfl
  intro p _
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro l _
  by_cases hc : K < staticLagAdditiveConductor q ((p:ℤ)-l)
  · by_cases hd : 2 * ((p : ZMod q) - (l : ZMod q)) ≠ 0
    · simp only [ite_eq_left hc,ite_eq_left hd,w]
    · have hz := signedPrimitiveLag_eq_zero (reducedNumerators q)
        (fun a ha => (mem_filter.mp ha).2) w hW ((p : ℤ)-l)
        (by simpa only [Int.cast_sub,Int.cast_natCast,not_ne_iff] using hd)
      dsimp only [w] at hz
      simp only [ite_eq_left hc,ite_eq_right hd,hz,mul_zero]
  · have hLe : (staticLagAdditiveConductor q ((p:ℤ)-l) : ℝ) ≤
        (↑(K^2 : ℕ) : ℝ)^(1/2 : ℝ) := by rw [hRoot]; exact_mod_cast (le_of_not_gt hc)
    have hz := signedPrimitiveLag_staticLongHighConductor_eq_zero S hS ((p : ℤ)-l) hLe
    simp only [ite_eq_right hc,w,hz,mul_zero,ite_self]

theorem conductor_cutoff_lt_lag_iff_gcd_lt {T q : ℕ} (hT : 0<T) (hq : 0<q) (h : ℤ) :
    conductorRowCutoff T q < staticLagAdditiveConductor q h ↔
      q.gcd h.natAbs < T^480012 := by
  let g := q.gcd h.natAbs
  have hgq : g ∣ q := Nat.gcd_dvd_left q _
  have hProd : q/g*g=q := Nat.div_mul_cancel hgq
  have hPos : 0<q/g := Nat.div_pos (Nat.le_of_dvd hq hgq) (Nat.gcd_pos_of_pos_left _ hq)
  have hB : 0<T^12*T^480000 := by positivity
  change q/(T^12*T^480000)<q/g ↔ g<T^480012
  rw [Nat.div_lt_iff_lt_mul hB]
  conv_lhs => lhs; rw [← hProd]
  rw [Nat.mul_lt_mul_left hPos,← pow_add]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.sum_divisor_card_le_log
#print axioms Goldbach.PrivateResearch.FrozenFarey.exceptional_conductor_moduli_card_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.regular_shortConductorWeight_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.weighted_energy_eq_conductor_filtered_pairs
#print axioms Goldbach.PrivateResearch.FrozenFarey.conductor_cutoff_lt_lag_iff_gcd_lt
