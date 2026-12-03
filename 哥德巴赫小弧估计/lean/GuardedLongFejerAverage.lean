import TightGuardedSingularSeries
import FejerPowerLeakage

open Filter Finset OAI.Problem337

namespace Goldbach.PrivateResearch.FrozenFarey

open GoldbachBeaumontParameters
open UnconditionalSmallDenominatorTail (exactDirichletRadius)
open ImprovedPacketTail (length packet)

/-- Reducing the nearest integer divided by the averaging step allows the
guard to be applied with a denominator no greater than that step. -/
theorem sharpGuard_integerDistance_nat_mul_ge {n q a d : ℕ}
    (ha : a ∈ sharpGuardedNumerators n q) (hd : 0 < d)
    (hdM : d ≤ n.sqrt) (hdQ : d ≤ denominatorCutoff n) :
    1/(2*((n.sqrt : ℝ)+1)) ≤ RealPhase.integerDistance ((d : ℝ)*((a : ℝ)/q)) := by
  classical
  let t := (a : ℝ)/q
  let u := (d : ℝ)*t
  let z := round u
  have haq : a < q := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_one hqR).mpr (Nat.cast_le.mpr haq.le)
  have hu₀ : 0 ≤ u := mul_nonneg hdR.le ht₀
  have hu₁ : u ≤ (d : ℝ) := mul_le_of_le_one_right hdR.le ht₁
  have hNear : |u-(z : ℝ)| ≤ 1/2 := abs_sub_round u
  have hz₀ : 0 ≤ z := by
    by_contra! hz
    have hzR : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith only [hu₀,hzR,hNear,le_abs_self (u-(z : ℝ))]
  have hz₁ : z ≤ (d : ℤ) := by
    by_contra! hz
    have hzR : (d : ℝ)+1 ≤ (z : ℝ) := by
      exact_mod_cast (show (d : ℤ)+1 ≤ z by omega)
    linarith only [hu₁,hzR,hNear,neg_le_abs (u-(z : ℝ))]
  let b := z.toNat
  let g := b.gcd d
  let c := b/g
  let s := d/g
  have hbz : (b : ℤ) = z := Int.toNat_of_nonneg hz₀
  have hbD : b ≤ d := by
    exact_mod_cast (show (b : ℤ) ≤ (d : ℤ) by rw [hbz]; exact hz₁)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right b hd
  have hgd : g ∣ d := Nat.gcd_dvd_right b d
  have hgb : g ∣ b := Nat.gcd_dvd_left b d
  have hs : 0 < s := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hsd : s ≤ d := Nat.div_le_self _ _
  have hcs : c ≤ s := Nat.div_le_div_right hbD
  have hCop : c.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have hGuard := (mem_filter.mp ha).2.2 s c hs (hsd.trans hdQ) (hsd.trans hdM) hcs hCop
  have hgR : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hM : 0 < (n.sqrt : ℝ)+1 := by positivity
  have hbG : (b : ℝ) = (c : ℝ)*(g : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hgb).symm
  have hdG : (d : ℝ) = (s : ℝ)*(g : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hgd).symm
  have hRatio : (b : ℝ)/d = (c : ℝ)/s := by
    rw [hbG,hdG,mul_div_mul_right _ _ hgR.ne']
  have hbzR : (b : ℝ) = (z : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℝ)) hbz
  have hScaled : (d : ℝ)*(t-(c : ℝ)/s) = u-(z : ℝ) := by
    dsimp only [u]
    rw [← hRatio, ← hbzR]
    field_simp [hdR.ne'] <;> ring
  change _ ≤ |u-(z : ℝ)|
  calc
    _ = (s : ℝ)*(exactDirichletRadius n.sqrt s/2) := by
      unfold exactDirichletRadius
      field_simp [hsR.ne',hM.ne'] <;> ring
    _ ≤ (d : ℝ)*(exactDirichletRadius n.sqrt s/2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsd) (by unfold exactDirichletRadius; positivity)
    _ ≤ (d : ℝ)*|t-(c : ℝ)/s| := mul_le_mul_of_nonneg_left hGuard.le hdR.le
    _ = |(d : ℝ)*(t-(c : ℝ)/s)| := by rw [abs_mul,abs_of_nonneg hdR.le]
    _ = _ := by rw [hScaled]

/-- Bounds the Fejér multiplier for any positive step under both guard cutoffs. -/
theorem normalizedFejer_mul_le_of_sharpGuard {n q a H d : ℕ}
    (ha : a ∈ sharpGuardedNumerators n q) (hH : 0 < H)
    (hd : 0 < d) (hdM : d ≤ n.sqrt) (hdQ : d ≤ denominatorCutoff n) :
    normalizedFejer H ((d : ℝ)*((a : ℝ)/q)) ≤ (((n.sqrt : ℝ)+1)/(H : ℝ))^2 := by
  have hm : 0 < (n.sqrt : ℝ)+1 := by positivity
  have h := normalizedFejer_le_of_integerDistance hH
    (show 0 < (1 : ℝ)/(2*((n.sqrt : ℝ)+1)) by positivity)
    (sharpGuard_integerDistance_nat_mul_ge ha hd hdM hdQ)
  refine h.trans_eq ?_
  congr 1
  field_simp [hm.ne',Nat.cast_ne_zero.mpr hH.ne'] <;> ring

/-- On all regular rows the product of the absolute projected selection
weight and the long averaging multiplier is bounded by a uniform fourth
inverse power of the logarithmic scale. -/
theorem eventually_guardedLongFejer_weight_le :
    ∀ᶠ n : ℕ in atTop, ∀ H d : ℕ, (n.sqrt+1)*(conductorLogScale n)^2 ≤ H →
      0 < d → d ≤ n.sqrt → d ≤ denominatorCutoff n →
      ∀ A : ℕ → Finset ℕ,
        (∀ q ∈ regularLongDenominators n, A q ⊆ sharpGuardedNumerators n q) →
        ∀ q ∈ regularLongDenominators n, ∀ a : ℕ,
          |staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
            q (A q) a| * normalizedFejer H ((d : ℝ)*((a : ℝ)/q)) ≤
          (2+tightGridConstant)/(conductorLogScale n : ℝ)^4 := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_long_denominators_large,
    eventually_selectedNumerators_density, eventually_tight_short_conductor_weight_le,
    eventually_tightConductorLog_pow_le 4 (show 0 < (7/100 : ℝ) by norm_num)]
    with n hn hLong hDensity hShort hScale
  intro H d hH hd hdM hdQ A hA q hq a
  let T := (conductorLogScale n : ℝ)
  let m := normalizedFejer H ((d : ℝ)*((a : ℝ)/q))
  let I : ℝ := if a ∈ A q then 1 else 0
  let K := tightConductorRowCutoff (conductorLogScale n) q
  let Q := staticLongShortConductorWeight (K^2) q (A q) a
  let ρ := staticPrimitiveRatio q (A q)
  have hTn : 0 < conductorLogScale n := by unfold conductorLogScale; omega
  have hT : 0 < T := Nat.cast_pos.mpr hTn
  have hH₀ : 0 < H := (Nat.mul_pos (by omega) (pow_pos hTn 2)).trans_le hH
  have hHR : (0 : ℝ) < H := Nat.cast_pos.mpr hH₀
  have hH' : ((n.sqrt : ℝ)+1)*T^2 ≤ (H : ℝ) := by
    dsimp only [T]
    exact_mod_cast hH
  have ht : (((n.sqrt : ℝ)+1)/(H : ℝ))^2 ≤ 1/T^4 := by
    have hRatio : ((n.sqrt : ℝ)+1)/(H : ℝ) ≤ 1/T^2 :=
      (div_le_div_iff₀ hHR (pow_pos hT 2)).mpr (by simpa only [one_mul] using hH')
    calc
      _ ≤ (1/T^2)^2 := pow_le_pow_left₀ (by positivity) hRatio 2
      _ = _ := by rw [div_pow,one_pow,← pow_mul] <;> norm_num
  have hm₀ : 0 ≤ m := normalizedFejer_nonneg _ _
  have hm₁ : m ≤ 1 := normalizedFejer_le_one hH₀ _
  have hI : 0 ≤ I := by dsimp only [I]; split <;> norm_num
  have hIm : I*m ≤ 1/T^4 := by
    by_cases ha : a ∈ A q
    · simp only [I,ite_eq_left ha,one_mul]
      exact (normalizedFejer_mul_le_of_sharpGuard (hA q hq ha) hH₀ hd hdM hdQ).trans ht
    · simp only [I,ite_eq_right ha,zero_mul]
      positivity
  have hRow := (mem_filter.mp hq).1
  have hRange := hLong q hRow
  have hq₀ : 0 < q := by omega
  let : NeZero q := ⟨hq₀.ne'⟩
  have hS : A q ⊆ selectedNumerators n q := (hA q hq).trans (filter_subset _ _)
  have hρ₀ : 0 ≤ ρ := by unfold ρ staticPrimitiveRatio; positivity
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDecay : (n : ℝ)^(-(7/100):ℝ) ≤ 1/T^4 := by
    rw [Real.rpow_neg hnR.le,← one_div]
    exact one_div_le_one_div_of_le (pow_pos hT 4) hScale
  have hρ : ρ ≤ 1/T^4 := by
    apply le_trans _ ((hDensity q hRow).trans hDecay)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hS)) (Nat.cast_nonneg _)
  have hQ : |Q| ≤ tightGridConstant/T^4 := by
    exact hShort q hRange.2.1 (mem_filter.mp hq).2 (A q) (fun b hb => by
      have h := (mem_filter.mp (hA q hq hb)).2.1
      linarith only [h]) a
  have hConstant : 0 ≤ tightGridConstant := by unfold tightGridConstant; positivity
  have hWeight :
      |staticLongHighConductorWeight (K^2) q (A q) a| ≤ I+(1+tightGridConstant)/T^4 := by
    unfold staticLongHighConductorWeight staticPrimitiveWeight
    change |I-ρ-Q| ≤ _
    have hBase : |I-ρ| ≤ I+ρ := by
      simpa only [abs_of_nonneg hI,abs_of_nonneg hρ₀] using abs_sub I ρ
    refine (abs_sub _ _).trans ((add_le_add hBase hQ).trans ?_)
    rw [add_div,add_assoc]
    exact add_le_add le_rfl (add_le_add hρ le_rfl)
  calc
    _ ≤ (I+(1+tightGridConstant)/T^4)*m := mul_le_mul_of_nonneg_right hWeight hm₀
    _ = I*m+((1+tightGridConstant)/T^4)*m := by ring
    _ ≤ 1/T^4+(1+tightGridConstant)/T^4 :=
      add_le_add hIm (mul_le_of_le_one_right (by positivity) hm₁)
    _ = _ := by rw [← add_div]; congr 1 <;> ring

/-- Absolute center energy of the true spectrum after insertion of the
averaging multiplier. -/
noncomputable def guardedLongFejerPrimeEnergy (n H d : ℕ) (A : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
    ∑ a ∈ reducedNumerators q,
      (|staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
        q (A q) a| * normalizedFejer H ((d : ℝ)*((a : ℝ)/q))) *
          ‖frozenCubePrimeLogSeries n ((a : ℝ)/q)‖^2

/-- The long local average of the true spectrum can be paid from the
complete row energy and the pointwise weighted bound. -/
theorem eventually_guardedLongFejerPrimeEnergy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H d : ℕ, (n.sqrt+1)*(conductorLogScale n)^2 ≤ H →
      0 < d → d ≤ n.sqrt → d ≤ denominatorCutoff n →
      ∀ A : ℕ → Finset ℕ,
        (∀ q ∈ regularLongDenominators n, A q ⊆ sharpGuardedNumerators n q) →
        guardedLongFejerPrimeEnergy n H d A ≤ ε*(n : ℝ) := by
  let C : ℝ := 2*Real.log 4+1
  let D : ℝ := (2+tightGridConstant)*C
  have hConstant : 0 ≤ tightGridConstant := by unfold tightGridConstant; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  filter_upwards [eventually_guardedLongFejer_weight_le, eventually_staticCompleteCenterEnergy_le,
    eventually_long_denominators_large, conductorLogScale_tendsto.eventually_ge_atTop (D/ε)]
    with n hPt hComplete hLong hGrow
  intro H d hH hd hdM hdQ A hA
  let G := regularLongDenominators n
  let T := (conductorLogScale n : ℝ)
  let δ := (2+tightGridConstant)/T^4
  have hTn : 1 ≤ conductorLogScale n := by unfold conductorLogScale; omega
  have hT : 1 ≤ T := Nat.cast_le.mpr hTn
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hBase : guardedLongFejerPrimeEnergy n H d A ≤
      δ*staticPrimitiveSelectedEnergy n G reducedNumerators := by
    unfold guardedLongFejerPrimeEnergy staticPrimitiveSelectedEnergy
    conv_rhs => rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hw : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
    rw [mul_left_comm δ]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [mul_sum]
    exact sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right
      (hPt H d hH hd hdM hdQ A hA q hq a) (sq_nonneg _))
  have hAll := hComplete G (fun q hq => by
    have hRow := (mem_filter.mp hq).1
    exact ⟨(hLong q hRow).1, (mem_Ioc.mp hRow).1, (hLong q hRow).2.1⟩)
  have hPay : D/T^3 ≤ ε := by
    apply (div_le_iff₀ (pow_pos hTp 3)).mpr
    have hp : T ≤ T^3 := by simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ 3)
    exact ((div_le_iff₀ hε).mp (hGrow.trans hp)).trans_eq (mul_comm _ _)
  calc
    _ ≤ δ*staticPrimitiveSelectedEnergy n G reducedNumerators := hBase
    _ ≤ δ*(C*(n : ℝ)*(1+Real.log n)) := mul_le_mul_of_nonneg_left hAll hδ
    _ ≤ δ*(C*(n : ℝ)*T) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (conductorLogScale_log_le n) (mul_nonneg hC (Nat.cast_nonneg _))) hδ
    _ = (D/T^3)*(n : ℝ) := by dsimp only [δ,D]; field_simp [hTp.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hPay (Nat.cast_nonneg _)

theorem eventually_sharpHigherPeakLongFejerPrimeEnergy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H d : ℕ, (n.sqrt+1)*(conductorLogScale n)^2 ≤ H →
      0 < d → d ≤ n.sqrt → d ≤ denominatorCutoff n →
      guardedLongFejerPrimeEnergy n H d (sharpGuardedHigherPeakNumerators n) ≤ ε*(n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_guardedLongFejerPrimeEnergy_le hε]
    with n hn hEnergy
  intro H d hH hd hdM hdQ
  exact hEnergy H d hH hd hdM hdQ _ (fun q _ a ha => ((mem_sharpGuardedHigherPeakNumerators hn).mp ha).1)

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.sharpGuard_integerDistance_nat_mul_ge
#print axioms Goldbach.PrivateResearch.FrozenFarey.normalizedFejer_mul_le_of_sharpGuard
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_guardedLongFejer_weight_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_guardedLongFejerPrimeEnergy_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_sharpHigherPeakLongFejerPrimeEnergy_le
