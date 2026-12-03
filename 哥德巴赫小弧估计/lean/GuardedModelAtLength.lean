import GuardedModelCenterSampling

open Filter Finset OAI.Problem337

namespace Goldbach.PrivateResearch.FrozenFarey

open GoldbachBeaumontParameters

private theorem eventually_guarded_model_variation_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B ≤ n,
      (4*(n:ℝ)^(-(7/4):ℝ))*(4*Real.pi*n*B)*ramanujanModelWeightMass n ≤ ε*n := by
  have hRoot := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_mul_logScale_power_le_rpow 9 (by norm_num) 2 (1/4) (by norm_num),
    hRoot.eventually_ge_atTop (16*Real.pi/ε)] with n hn hScale hGrow
  intro B hB
  have hn₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn₁
  have hLog : Nat.log 2 (n+2) ≤ logScale n := by
    change Nat.log 2 (n+2) ≤ Nat.log 2 (3*n+2)
    exact Nat.log_mono_right (by omega)
  have hT : (conductorLogScale n:ℝ) ≤ 3*(logScale n:ℝ) := by
    have hPos := logScale_pos n
    exact_mod_cast (show conductorLogScale n ≤ 3*logScale n by
      unfold conductorLogScale
      omega)
  have hT₂ : (conductorLogScale n:ℝ)^2 ≤ (n:ℝ)^(1/4:ℝ) := by
    calc
      _ ≤ (3*(logScale n:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2
      _ = 9*(logScale n:ℝ)^2 := by ring
      _ ≤ _ := hScale
  have hMass : ramanujanModelWeightMass n ≤ (n:ℝ)^(1/4:ℝ) := by
    have hBaseTwo : 1+(Nat.log 2 n:ℝ) ≤ (conductorLogScale n:ℝ) := by
      have h : Nat.log 2 n ≤ Nat.log 2 (n+2) := Nat.log_mono_right (by omega)
      have hN : 1+Nat.log 2 n ≤ conductorLogScale n := by unfold conductorLogScale; omega
      exact_mod_cast hN
    refine (ramanujanModelWeightMass_le n).trans ?_
    calc
      _ ≤ (conductorLogScale n:ℝ)*(conductorLogScale n:ℝ) :=
        mul_le_mul hBaseTwo (conductorLogScale_log_le n)
          (by have := Real.log_natCast_nonneg n; positivity) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← sq]; exact hT₂
  have hMul :
      (n:ℝ)^(-(7/4):ℝ) * n * n * (n:ℝ)^(1/4:ℝ) = (n:ℝ)^(1/2:ℝ) := by
    calc
      _ = (n:ℝ)^(-(7/4):ℝ) * (n:ℝ)^(1:ℝ) * (n:ℝ)^(1:ℝ) * (n:ℝ)^(1/4:ℝ) := by
        simp only [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num
  have hSquare : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ) = n := by
    rw [← Real.rpow_add hn₀]; norm_num
  have hBR : (B:ℝ) ≤ n := Nat.cast_le.mpr hB
  have hCoeff : 16*Real.pi ≤ ε*(n:ℝ)^(1/2:ℝ) := by
    change 16*Real.pi/ε ≤ (n:ℝ)^(1/2:ℝ) at hGrow
    have h := (div_le_iff₀ hε).mp hGrow
    simpa only [mul_comm] using h
  have hMassNonneg := ramanujanModelWeightMass_nonneg n
  calc
    _ ≤ (4*(n:ℝ)^(-(7/4):ℝ))*(4*Real.pi*n*n)*((n:ℝ)^(1/4:ℝ)) := by
      gcongr
    _ = 16*Real.pi*((n:ℝ)^(-(7/4):ℝ)*n*n*(n:ℝ)^(1/4:ℝ)) := by ring
    _ = 16*Real.pi*(n:ℝ)^(1/2:ℝ) := by rw [hMul]
    _ ≤ (ε*(n:ℝ)^(1/2:ℝ))*(n:ℝ)^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hn₀.le _)
    _ = _ := by rw [mul_assoc, hSquare]

private theorem sum_model_centers (G : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ×ℕ → ℝ) :
    (∑ z ∈ G.biUnion (fun q => (A q).image (Prod.mk q)), f z) =
      ∑ q ∈ G, ∑ a ∈ A q, f (q,a) := by
  classical
  rw [sum_biUnion (fun q _ r _ hqr => by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨a,_,ha⟩ := mem_image.mp hz
    obtain ⟨b,_,hb⟩ := mem_image.mp hz'
    exact hqr (congrArg Prod.fst (ha.trans hb.symm)))]
  exact sum_congr rfl fun q _ => sum_image (fun _ _ _ _ h => congrArg Prod.snd h)

/-- The positive model with the full linear cutoff has sublinear mass on
every regular guarded selection, uniformly in the interval length. -/
theorem eventually_guarded_selected_model_at_length_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : ℕ → Finset ℕ) (B : ℕ),
      (∀ q ∈ regularLongDenominators n, A q ⊆ sharpGuardedNumerators n q) → B ≤ n →
      (∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        ∑ a ∈ A q, truncatedPairModelEnergy B n ((a:ℝ)/q)) ≤ ε*n := by
  classical
  obtain ⟨C,hC,hCenter⟩ := eventually_guarded_model_center_band_le
  let e := ε/3
  have he : 0 < e := by unfold e; positivity
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hDecay := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/24000)).comp hCast
  have hChoose := (eventually_ge_atTop (2^49 : ℕ)).and
    (hDecay.eventually_lt_const (show 0 < e/(4*C) by positivity))
  obtain ⟨S,hS,hSmall⟩ := hChoose.exists
  have hGrow := (tendsto_rpow_atTop (by norm_num [sharpHalfPacketExponent] :
    (0:ℝ) < sharpHalfPacketExponent)).comp hCast
  filter_upwards [hCenter, eventually_selected_truncatedPairModelEnergy_le he,
    eventually_guarded_model_variation_le he, eventually_ge_atTop (1:ℕ),
    eventually_ge_atTop (S^2), eventually_ge_atTop S, logScale_tendsto.eventually_ge_atTop S,
    hGrow.eventually_ge_atTop ((S:ℝ)^4)] with n hCenter hLow hVar hn hSq hSN hLog hSG
  intro A B hA hB
  let G := regularLongDenominators n
  let Z := G.biUnion (fun q => (A q).image (Prod.mk q))
  let A₀ (q : ℕ) := if q ∈ G then A q else ∅
  let w := staticDirichletWidth n
  have hG : G ⊆ longDenominators n := filter_subset _ _
  have hZ : Z ⊆ sharpGuardedCenters n := by
    intro z hz
    obtain ⟨q,hq,hz⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_sharpGuardedCenters.mpr ⟨hG hq,hA q hq ha⟩
  have hA₀ (q : ℕ) (_ : q ∈ longDenominators n) :
      A₀ q ⊆ sharpGuardedNumerators n q := by
    by_cases hq : q ∈ G
    · simpa only [A₀,if_pos hq] using hA q hq
    · simp only [A₀,if_neg hq,empty_subset]
  have hP : S ≤ denominatorCutoff n :=
    hLog.trans (Nat.le_self_pow (by decide : (1000:ℕ) ≠ 0) _)
  have hLow := hLow A₀ B S hA₀ hP (Nat.le_sqrt'.mpr hSq) hSG
  have hLowEq :
      (∑ q ∈ longDenominators n, w q * ∑ a ∈ A₀ q, truncatedPairModelEnergy B S ((a:ℝ)/q)) =
        ∑ q ∈ G, w q * ∑ a ∈ A q, truncatedPairModelEnergy B S ((a:ℝ)/q) := by
    have hCut : (∑ q ∈ G, w q * ∑ a ∈ A₀ q, truncatedPairModelEnergy B S ((a:ℝ)/q)) =
        ∑ q ∈ longDenominators n, w q * ∑ a ∈ A₀ q, truncatedPairModelEnergy B S ((a:ℝ)/q) :=
      sum_subset hG (fun q _ hq => by simp [A₀,hq])
    rw [← hCut]
    exact sum_congr rfl fun q hq => by simp only [A₀,if_pos hq]
  change (∑ q ∈ longDenominators n, w q *
    ∑ a ∈ A₀ q, truncatedPairModelEnergy B S ((a:ℝ)/q)) ≤ e*n at hLow
  rw [hLowEq] at hLow
  have hBand := hCenter Z B S n hZ (hB.trans (Nat.le_succ n)) hS le_rfl
  change (∑ z ∈ G.biUnion (fun q => (A q).image (Prod.mk q)), w z.1 *
    pairModelBandEnergy B S n ((z.2:ℝ)/z.1)) ≤ _ at hBand
  rw [sum_model_centers G A] at hBand
  have hBandSmall :
      2*(C*((n:ℝ)+1)*(S:ℝ)^(-(1/24000):ℝ)) ≤ e*n := by
    have hnR : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
    have hSc : 0 ≤ (S:ℝ)^(-(1/24000):ℝ) := Real.rpow_nonneg (Nat.cast_nonneg S) _
    have hSmallLe : (S:ℝ)^(-(1/24000):ℝ) ≤ e/(4*C) := hSmall.le
    have hN : (n:ℝ)+1 ≤ 2*n := by linarith
    calc
      _ ≤ 2*(C*(2*n)*(e/(4*C))) := by gcongr
      _ = _ := by field_simp [hC.ne']; ring
  have hVar := hVar B hB
  have hSplit :
      (∑ q ∈ G, w q * ∑ a ∈ A q, truncatedPairModelEnergy B n ((a:ℝ)/q)) =
        (∑ q ∈ G, w q * ∑ a ∈ A q, truncatedPairModelEnergy B S ((a:ℝ)/q)) +
        (∑ q ∈ G, w q * ∑ a ∈ A q, pairModelBandEnergy B S n ((a:ℝ)/q)) := by
    simp only [← sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun q _ => congrArg (fun x : ℝ => w q*x)
      (sum_congr rfl fun a _ => (truncatedPairModelEnergy_add_band B hSN ((a:ℝ)/q)).symm)
  change (∑ q ∈ G, w q * ∑ a ∈ A q, truncatedPairModelEnergy B n ((a:ℝ)/q)) ≤ ε*n
  rw [hSplit]
  simp only [Prod.fst, Prod.snd, ← mul_sum] at hBand
  unfold e at *
  linarith only [hLow,hBand,hBandSmall,hVar]

/-- Absolute payment of the length cutoff on the actual high-conductor
weights of every regular guarded family. -/
theorem eventually_guarded_weighted_model_at_length_le
    (A : ℕ → ℕ → Finset ℕ) (B : ℕ → ℕ)
    (hA : ∀ n q, q ∈ regularLongDenominators n → A n q ⊆ sharpGuardedNumerators n q)
    (hB : ∀ᶠ n : ℕ in atTop, B n ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ q ∈ regularLongDenominators n, staticDirichletWidth n q *
        ∑ a ∈ reducedNumerators q,
          |staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
                q (A n q) a| * truncatedPairModelEnergy (B n) n ((a:ℝ)/q)) ≤ ε*n := by
  classical
  have hCutoffs : ∀ᶠ n : ℕ in atTop, B n ≤ n ∧ n ≤ n^16 := by
    filter_upwards [hB] with n hn
    exact ⟨hn,Nat.le_self_pow (by decide : (16:ℕ) ≠ 0) _⟩
  apply eventually_tight_weighted_model_abs_le_of_selected A B id
    (fun n q hq => (hA n q hq).trans (filter_subset _ _)) hCutoffs _ hε
  intro η hη
  filter_upwards [eventually_guarded_selected_model_at_length_le hη,hB] with n hModel hn
  exact hModel (A n) (B n) (hA n) hn

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_guarded_selected_model_at_length_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_guarded_weighted_model_at_length_le
