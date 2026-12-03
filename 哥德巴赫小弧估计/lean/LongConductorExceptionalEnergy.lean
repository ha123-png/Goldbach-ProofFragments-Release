import LongConductorModuli
import StaticSingleDenominatorEnergy

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

theorem conductorLogScale_tendsto :
    Tendsto (fun n : ℕ => (conductorLogScale n : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hGrow : Tendsto (fun n : ℕ => 1+Real.log (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hGrow.eventually_ge_atTop b] with n hn
  exact hn.trans (conductorLogScale_log_le n)

/-- The entire positive selected energy on the discarded denominators,
including all peak heights, has an explicit finite logarithmic budget. -/
theorem irregularLong_selectedEnergy_le (n : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ q ∈ longDenominators n, A q ⊆ reducedNumerators q) :
    staticPrimitiveSelectedEnergy n
      ((longDenominators n).filter (fun q => ¬ conductorRegular (conductorLogScale n) q)) A ≤
      (4*Real.log 4/(conductorLogScale n : ℝ)^6)*(n:ℝ) := by
  classical
  let T := conductorLogScale n
  let P := enlargedCutoff n
  let G := (longDenominators n).filter (fun q => ¬conductorRegular T q)
  have hT : 2 ≤ T := Nat.le_add_right 2 _
  have ht : 0<(T:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL := conductorLogScale_log_le n
  change 1+Real.log (n:ℝ) ≤ (T:ℝ) at hL
  have hP : 0<P := by
    apply pow_pos
    exact Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_log_of_pow_le (by decide) (by simp))
  have hPT : P ≤ T^4 := Nat.pow_le_pow_left (by dsimp [T,conductorLogScale]; omega) 4
  have hSub : G ⊆ (Ioc 0 n).filter (fun q => ¬ conductorRegular T q) := by
    intro q hq
    have hg := (mem_filter.mp hq).1
    have hRange := mem_Ioc.mp hg
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hRange.1,hRange.2⟩,(mem_filter.mp hq).2⟩
  have hCard : (G.card:ℝ)*(T:ℝ)^12 ≤ 2*(n:ℝ)*T := by
    calc
      _ ≤ (((Ioc 0 n).filter (fun q => ¬conductorRegular T q)).card:ℝ)*(T:ℝ)^12 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) (by positivity)
      _ ≤ (n:ℝ)*(2+Real.log n) := exceptional_conductor_moduli_card_le n T (by omega)
      _ ≤ (n:ℝ)*(2*T) := mul_le_mul_of_nonneg_left (by linarith only [hL,show (2:ℝ)≤T by exact_mod_cast hT]) (by positivity)
      _ = _ := by ring
  have hRow (q : ℕ) (hq : q ∈ G) :
      staticDirichletWidth n q * (∑ a ∈ A q, ‖frozenCubePrimeLogSeries n ((a:ℝ)/q)‖^2) ≤
        2*Real.log 4*(T:ℝ)^5 := by
    have hg := (mem_filter.mp hq).1
    have hlo : n/P < q := (mem_Ioc.mp hg).1
    have hq0 := (Nat.zero_le _).trans_lt hlo
    have hk : n/q+1 ≤ P := by
      apply Nat.succ_le_of_lt
      exact (Nat.div_lt_iff_lt_mul hq0).mpr (by simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul hP).mp hlo)
    have hKR : (↑(n/q : ℕ):ℝ)+1 ≤ (T:ℝ)^4 := by exact_mod_cast hk.trans hPT
    calc
      _ ≤ staticDirichletWidth n q * (∑ a ∈ reducedNumerators q, ‖frozenCubePrimeLogSeries n ((a:ℝ)/q)‖^2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (hA q hg) (fun _ _ _ => sq_nonneg _))
          (by unfold staticDirichletWidth; positivity)
      _ ≤ _ := staticSingleDenominatorEnergy_le hq0 n
      _ ≤ 2*(T:ℝ)^4*Real.log 4*T := by gcongr; linarith only [hL]
      _ = _ := by ring
  change (∑ q ∈ G, _) ≤ _
  calc
    _ ≤ ∑ _q ∈ G, 2*Real.log 4*(T:ℝ)^5 := sum_le_sum hRow
    _ = (G.card:ℝ)*(2*Real.log 4*(T:ℝ)^5) := by simp
    _ = (G.card*(T:ℝ)^12)*(2*Real.log 4/(T:ℝ)^7) := by field_simp [ht.ne']
    _ ≤ (2*(n:ℝ)*T)*(2*Real.log 4/(T:ℝ)^7) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by change _ = (4*Real.log 4/(T:ℝ)^6)*(n:ℝ); field_simp [ht.ne']; ring

theorem eventually_irregularLong_selectedEnergy_le {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ q ∈ longDenominators n, A q ⊆ reducedNumerators q) →
      staticPrimitiveSelectedEnergy n
        ((longDenominators n).filter (fun q => ¬ conductorRegular (conductorLogScale n) q)) A ≤
      ε*(n:ℝ) := by
  filter_upwards [conductorLogScale_tendsto.eventually_ge_atTop (4*Real.log 4/ε)] with n hn
  intro A hA
  have hT : (1:ℝ) ≤ conductorLogScale n := by exact_mod_cast (show 1≤conductorLogScale n by unfold conductorLogScale; omega)
  have hPow := pow_le_pow_right₀ hT (by decide : 1≤6)
  rw [pow_one] at hPow
  have hPay : 4*Real.log 4/(conductorLogScale n:ℝ)^6 ≤ ε := by
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hT) 6)).mpr
    have hBound := (div_le_iff₀ hε).mp hn
    linarith only [hBound,mul_le_mul_of_nonneg_left hPow hε.le]
  exact (irregularLong_selectedEnergy_le n A hA).trans (mul_le_mul_of_nonneg_right hPay (Nat.cast_nonneg _))

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.irregularLong_selectedEnergy_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_irregularLong_selectedEnergy_le
