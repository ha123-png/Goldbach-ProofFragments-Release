import TightFejerKernelMultiplier
import GuardedLongFejerAverage
import RealPrimePairSpectrum
import TightSignedPrimeDifferenceTarget
import TightPrimeDifferenceAverageMargin

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

noncomputable def tightFejerAveragedKernel (n H d : ℕ) (h : ℤ) : ℝ :=
  ∑ p ∈ tightFejerShiftPairs H, tightFejerShiftWeight H p *
    tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n)
      (h+tightFejerShiftOffset d p)

private noncomputable def primeDiagonal (n : ℕ) : ℝ :=
  ∑ p ∈ cubeRetainedPrimes n, (Real.log p)^2

private theorem primeDiagonal_le (n : ℕ) :
    primeDiagonal n ≤ Real.log 4*n*Real.log n := by
  have h := frozenCubePrimeLogSeries_energy_chebyshev n
  rw [← intervalIntegral.integral_of_le zero_le_one] at h
  simp_rw [frozenCubePrimeLogSeries_eq_retained,residualPolynomial_eq_sum,
    finite_polynomial_parseval] at h
  simpa only [primeDiagonal,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

private theorem modelDiagonal_eq_mass (B J : ℕ) :
    truncatedPairModelDiagonal B J = ramanujanModelWeightMass J * B := by
  unfold truncatedPairModelDiagonal ramanujanModelWeightMass
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

private theorem retained_card_le (n : ℕ) : (frozenRamanujanIndices n).card ≤ n := by
  simpa only [tightModelLagLength,Nat.sub_zero] using tightModelLagLength_le n 0

private noncomputable def centerSum (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ regularLongDenominators n, staticDirichletWidth n q * ∑ a ∈ reducedNumerators q, f q a

private noncomputable def multiplier (n H d q a : ℕ) : ℝ :=
  staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
    q (sharpGuardedHigherPeakNumerators n q) a * normalizedFejer H ((d:ℝ)*((a:ℝ)/q))

private noncomputable def cutDeviation (n h : ℕ) : ℝ :=
  retainedPrimeDifferenceMass n h - (tightModelLagLength n h:ℝ)*primeDifferenceSingularSeriesCut h n

private theorem centerSum_mono (n : ℕ) {f g : ℕ → ℕ → ℝ}
    (h : ∀ q ∈ regularLongDenominators n, ∀ a ∈ reducedNumerators q, f q a ≤ g q a) :
    centerSum n f ≤ centerSum n g := by
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (sum_le_sum (h q hq))
    (by unfold staticDirichletWidth; positivity)

private theorem centerSum_add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    centerSum n (fun q a => f q a+g q a) = centerSum n f + centerSum n g := by
  simp only [centerSum,sum_add_distrib,mul_add]

private theorem abs_centerSum_le (n : ℕ) (f : ℕ → ℕ → ℝ) :
    |centerSum n f| ≤ centerSum n (fun q a => |f q a|) := by
  unfold centerSum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  have hw : 0 ≤ staticDirichletWidth n q := by unfold staticDirichletWidth; positivity
  rw [abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hw

private theorem fejerSpec_identity (n H d : ℕ) :
    let B := (frozenRamanujanIndices n).card
    ∑ h ∈ Icc 1 n, cutDeviation n h*tightFejerAveragedKernel n H d h =
      centerSum n (fun q a => multiplier n H d q a *
        (‖frozenCubePrimeLogSeries n ((a:ℝ)/q)‖^2 - truncatedPairModelEnergy B n ((a:ℝ)/q)
          - (primeDiagonal n-truncatedPairModelDiagonal B n))) := by
  let B := (frozenRamanujanIndices n).card
  let G := regularLongDenominators n
  let w := staticDirichletWidth n
  let m := multiplier n H d
  let Z (h q a : ℕ) := (integerFourierPhase h ((a:ℝ)/q)).re
  have hF (t : ℝ) : ‖frozenCubePrimeLogSeries n t‖^2 - truncatedPairModelEnergy B n t -
      (primeDiagonal n-truncatedPairModelDiagonal B n) =
      2*∑ h ∈ Icc 1 n, cutDeviation n h*(integerFourierPhase h t).re := by
    rw [frozenCubePrimeLogSeries_norm_sq_eq_positive_spectrum,
      truncatedPairModelEnergy_eq_positive_spectrum ((retained_card_le n).trans (Nat.le_succ n))]
    change primeDiagonal n + 2*_ - (truncatedPairModelDiagonal B n + 2*_) - _ = _
    simp only [cutDeviation,sub_mul,sum_sub_distrib,tightModelLagLength,B]
    ring
  have hK (h : ℕ) : tightFejerAveragedKernel n H d h =
      2*∑ q ∈ G, w q * ∑ a ∈ reducedNumerators q, m q a * Z h q a := by
    simpa only [tightFejerAveragedKernel,G,w,m,multiplier,Z,Int.cast_natCast] using
      tightDifferenceKernel_fejerAverage_eq n H (d:ℤ) (h:ℤ) (sharpGuardedHigherPeakNumerators n)
  dsimp only
  change _ = centerSum n (fun q a => m q a*_)
  simp_rw [hF]
  unfold centerSum
  simp_rw [hK,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by
    simp only [mul_sum]
    apply sum_congr rfl
    intro h _
    ring

private theorem fejer_prob_kernel_le (H d : ℕ → ℕ) (hH : ∀ᶠ n : ℕ in atTop, 0 < H n) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℤ, |tightFejerAveragedKernel n (H n) (d n) h| ≤
        (n:ℝ)^(-(1/20):ℝ) := by
  filter_upwards [hH,eventually_abs_tightDifferenceKernel_le_power] with n hn hK
  intro h
  unfold tightFejerAveragedKernel
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ tightFejerShiftPairs (H n), tightFejerShiftWeight (H n) p *
        (n:ℝ)^(-(1/20):ℝ) := by
      apply sum_le_sum
      intro p _
      rw [abs_mul,abs_of_nonneg (tightFejerShiftWeight_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hK _) (tightFejerShiftWeight_nonneg _ _)
    _ = _ := by rw [← sum_mul,sum_tightFejerShiftWeight_eq_one hn,one_mul]

private theorem higher_guard (n q : ℕ) :
    sharpGuardedHigherPeakNumerators n q ⊆ sharpGuardedNumerators n q := by
  intro a ha
  exact ((mem_intermediatePeakNumeratorsWithin n q a _).mp (mem_filter.mp ha).1).1

private theorem diagonal_bound (n : ℕ) :
    let B := (frozenRamanujanIndices n).card
    |primeDiagonal n-truncatedPairModelDiagonal B n| ≤ (Real.log 4+1)*n*(conductorLogScale n:ℝ)^2 := by
  let T := (conductorLogScale n:ℝ)
  let B := (frozenRamanujanIndices n).card
  have hT : 1 ≤ T := Nat.one_le_cast.mpr (by unfold conductorLogScale; omega)
  have hlog : Real.log n ≤ T := by linarith only [conductorLogScale_log_le n]
  have h2 : 1+(Nat.log 2 n:ℝ) ≤ T := by
    have h := Nat.log_mono_right (b:=2) (show n ≤ n+2 by omega)
    have hs : 1+Nat.log 2 n ≤ conductorLogScale n := by unfold conductorLogScale; omega
    exact_mod_cast hs
  have hmass : ramanujanModelWeightMass n ≤ T^2 := by
    refine (ramanujanModelWeightMass_le n).trans ?_
    rw [sq]
    exact mul_le_mul h2 (conductorLogScale_log_le n)
      (by have := Real.log_natCast_nonneg n; positivity) (zero_le_one.trans hT)
  have hB := retained_card_le n
  have hM : truncatedPairModelDiagonal B n ≤ T^2*n := by
    rw [modelDiagonal_eq_mass]
    exact mul_le_mul hmass (Nat.cast_le.mpr hB) (Nat.cast_nonneg _) (sq_nonneg _)
  have hP := (primeDiagonal_le n).trans
    (mul_le_mul_of_nonneg_left (hlog.trans (by nlinarith only [hT,sq_nonneg (T-1)] : T ≤ T^2))
      (by positivity : 0 ≤ Real.log 4*(n:ℝ)))
  have hp₀ : 0 ≤ primeDiagonal n := sum_nonneg fun _ _ => sq_nonneg _
  have hm₀ : 0 ≤ truncatedPairModelDiagonal B n := by
    rw [modelDiagonal_eq_mass]
    exact mul_nonneg (ramanujanModelWeightMass_nonneg _) (Nat.cast_nonneg _)
  change |primeDiagonal n-truncatedPairModelDiagonal B n| ≤ (Real.log 4+1)*n*T^2
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hp₀,abs_of_nonneg hm₀]
  linarith only [hP,hM]

private theorem eventually_fejerDiagonal_le (H d : ℕ → ℕ)
    (hLong : ∀ᶠ n : ℕ in atTop, (n.sqrt+1)*(conductorLogScale n)^2 ≤ H n ∧
      0<d n ∧ d n ≤ n.sqrt ∧ d n ≤ denominatorCutoff n) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, centerSum n (fun q a => |multiplier n (H n) (d n) q a| *
      |primeDiagonal n-truncatedPairModelDiagonal (frozenRamanujanIndices n).card n|) ≤ ε*n := by
  let C : ℝ := 2*(2+tightGridConstant)*(Real.log 4+1)
  filter_upwards [hLong,eventually_guardedLongFejer_weight_le,
    conductorLogScale_tendsto.eventually_ge_atTop (C/ε)] with n hlen hw hGrow
  let T := (conductorLogScale n:ℝ)
  have hT : 1 ≤ T := Nat.one_le_cast.mpr (by unfold conductorLogScale; omega)
  have hTp := zero_lt_one.trans_le hT
  let U := ((2+tightGridConstant)/T^4)*((Real.log 4+1)*n*T^2)
  have hC₀ : 0 ≤ tightGridConstant := by unfold tightGridConstant; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hPoint : ∀ q ∈ regularLongDenominators n, ∀ a ∈ reducedNumerators q,
      |multiplier n (H n) (d n) q a|*|primeDiagonal n-
        truncatedPairModelDiagonal (frozenRamanujanIndices n).card n| ≤ U := by
    intro q hq a _
    rw [multiplier,abs_mul,abs_of_nonneg (normalizedFejer_nonneg _ _)]
    exact mul_le_mul (hw (H n) (d n) hlen.1 hlen.2.1 hlen.2.2.1 hlen.2.2.2 _
      (fun s _ => higher_guard n s) q hq a) (diagonal_bound n) (abs_nonneg _) (by positivity)
  have hScale : C/T^2 ≤ ε := by
    apply (div_le_iff₀ (pow_pos hTp 2)).mpr
    have hg := (div_le_iff₀ hε).mp (hGrow.trans (by nlinarith only [hT,sq_nonneg (T-1)] : T ≤ T^2))
    linarith only [hg]
  calc
    _ ≤ centerSum n (fun _ _ => U) := centerSum_mono n hPoint
    _ = (∑ q ∈ regularLongDenominators n, staticDirichletWidth n q*(q.totient:ℝ))*U := by
      simp only [centerSum,sum_const,nsmul_eq_mul,reducedNumerators_card,sum_mul,mul_assoc]
    _ ≤ 2*U := mul_le_mul_of_nonneg_right (regularLongDenominators_width_totient_sum_le n) hU
    _ = C/T^2*n := by dsimp only [U,C]; field_simp [hTp.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg _)

private theorem eventually_fejerCutDeviation_le (H d : ℕ → ℕ)
    (hLong : ∀ᶠ n : ℕ in atTop, (n.sqrt+1)*(conductorLogScale n)^2 ≤ H n ∧
      0<d n ∧ d n ≤ n.sqrt ∧ d n ≤ denominatorCutoff n) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, |∑ h ∈ Icc 1 n, cutDeviation n h*tightFejerAveragedKernel n (H n) (d n) h| ≤ ε*n := by
  let B (n : ℕ) := (frozenRamanujanIndices n).card
  have he : 0 < ε/3 := div_pos hε (by norm_num)
  filter_upwards [hLong,eventually_sharpHigherPeakLongFejerPrimeEnergy_le he,
    eventually_guarded_weighted_model_at_length_le sharpGuardedHigherPeakNumerators B
      (fun n q _ => higher_guard n q) (Eventually.of_forall retained_card_le) he,
    eventually_fejerDiagonal_le H d hLong he] with n hl hTrue hModel hDiag
  have hpos : 0 < H n := (show 0 < (n.sqrt+1)*(conductorLogScale n)^2 by
    have : 0 < conductorLogScale n := by unfold conductorLogScale; omega
    positivity).trans_le hl.1
  let t (q a : ℕ) := (a:ℝ)/q
  let m := multiplier n (H n) (d n)
  let V (q a : ℕ) := ‖frozenCubePrimeLogSeries n (t q a)‖^2
  let M (q a : ℕ) := truncatedPairModelEnergy (B n) n (t q a)
  let D := primeDiagonal n - truncatedPairModelDiagonal (B n) n
  let W (q a : ℕ) := staticLongHighConductorWeight ((tightConductorRowCutoff (conductorLogScale n) q)^2)
    q (sharpGuardedHigherPeakNumerators n q) a
  have hm (q a : ℕ) : |m q a| = |W q a|*normalizedFejer (H n) ((d n:ℝ)*t q a) := by
    simp only [m,multiplier,W,t,abs_mul,abs_of_nonneg (normalizedFejer_nonneg _ _)]
  have hTrue' : centerSum n (fun q a => |m q a|*V q a) ≤ (ε/3)*n := by
    simp_rw [hm]
    exact hTrue (H n) (d n) hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
  have hM₀ (q a : ℕ) : 0 ≤ M q a := sum_nonneg fun s _ =>
    mul_nonneg (sq_nonneg _) (sum_nonneg fun b _ => sq_nonneg _)
  have hModel' : centerSum n (fun q a => |m q a|*M q a) ≤ (ε/3)*n := by
    refine (centerSum_mono n (g:=fun q a => |W q a|*M q a) fun q _ a _ => ?_).trans hModel
    rw [hm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (normalizedFejer_le_one hpos _)) (hM₀ q a)
  rw [fejerSpec_identity]
  change |centerSum n (fun q a => m q a*(V q a-M q a-D))| ≤ _
  refine (abs_centerSum_le _ _).trans ?_
  have hStep := centerSum_mono n (f:=fun q a => |m q a*(V q a-M q a-D)|)
    (g:=fun q a => (|m q a|*V q a+|m q a|*M q a)+|m q a|*|D|) (by
      intro q _ a _
      rw [abs_mul,← mul_add,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_sub _ _).trans (add_le_add_right ?_ _)
      simpa only [abs_of_nonneg (sq_nonneg _ : 0 ≤ V q a),abs_of_nonneg (hM₀ q a)] using abs_sub (V q a) (M q a))
  rw [centerSum_add,centerSum_add] at hStep
  change centerSum n (fun q a => |m q a|*|D|) ≤ _ at hDiag
  linarith only [hStep,hTrue',hModel',hDiag]

private theorem eventually_fejer_cut_error_le (H d : ℕ → ℕ)
    (hH : ∀ᶠ n : ℕ in atTop, 0<H n) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      |∑ h ∈ Icc 1 n, (tightPrimeDifferenceDeviation n h-cutDeviation n h)*
        tightFejerAveragedKernel n (H n) (d n) h| ≤ ε*n := by
  let N (n h : ℕ) := (tightModelLagLength n h:ℝ)
  let K (n h : ℕ) := tightFejerAveragedKernel n (H n) (d n) h
  have hnB (n h : ℕ) (_ : h ∈ Icc 1 n) : |N n h| ≤ n := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (tightModelLagLength_le n h)
  have hk : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Icc 1 n, |K n h| ≤ (n:ℝ)^(-(1/20):ℝ) := by
    filter_upwards [fejer_prob_kernel_le H d hH] with n hn
    exact fun h _ => hn h
  obtain ⟨C,_,hC⟩ := eventually_abs_weighted_primeDifferenceSingularSeries_sub_cut_at_length_le N K hnB hk
  have hg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/ε)
  filter_upwards [hC,hg,eventually_ge_atTop (1:ℕ)] with n hn hG hpos
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hpos
  have hEq :
      (∑ h ∈ Icc 1 n, (tightPrimeDifferenceDeviation n h-cutDeviation n h)*K n h) =
        -(∑ h ∈ Icc 1 n, (primeDifferenceSingularSeries h-primeDifferenceSingularSeriesCut h n)*N n h*K n h) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by unfold tightPrimeDifferenceDeviation cutDeviation N; ring
  change |∑ h ∈ Icc 1 n, (tightPrimeDifferenceDeviation n h-cutDeviation n h)*K n h| ≤ ε*n
  rw [hEq,abs_neg]
  refine hn.trans ?_
  calc
    C*(n:ℝ)^(99/100:ℝ) ≤ ((n:ℝ)^(1/100:ℝ)*ε)*(n:ℝ)^(99/100:ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hG) (Real.rpow_nonneg hnR.le _)
    _ = ε*((n:ℝ)^(1/100:ℝ)*(n:ℝ)^(99/100:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num

/-- For a long Fejér window, the full-series deviation paired with the
translated kernel has sublinear absolute value, including its diagonal correction. -/
theorem eventually_abs_tightFejerPrimeDeviation_le (H d : ℕ → ℕ)
    (hLong : ∀ᶠ n : ℕ in atTop, (n.sqrt+1)*(conductorLogScale n)^2 ≤ H n ∧
      0<d n ∧ d n ≤ n.sqrt ∧ d n ≤ denominatorCutoff n) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, |∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h *
      tightFejerAveragedKernel n (H n) (d n) h| ≤ ε*n := by
  have hH : ∀ᶠ n : ℕ in atTop, 0<H n := by
    filter_upwards [hLong] with n hn
    have ht : 0 < conductorLogScale n := by unfold conductorLogScale; omega
    exact (show 0 < (n.sqrt+1)*(conductorLogScale n)^2 by positivity).trans_le hn.1
  filter_upwards [eventually_fejer_cut_error_le H d hH (half_pos hε),
    eventually_fejerCutDeviation_le H d hLong (half_pos hε)] with n hTail hCut
  let K (h : ℕ) := tightFejerAveragedKernel n (H n) (d n) h
  have he : (∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h*K h) =
      (∑ h ∈ Icc 1 n, (tightPrimeDifferenceDeviation n h-cutDeviation n h)*K h) +
      ∑ h ∈ Icc 1 n, cutDeviation n h*K h := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change |∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h*K h| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hTail hCut).trans_eq ?_)
  ring

/-- Only the signed high-pass pairing on the undeleted output lags
remains. The filter on output lags includes all translated endpoints. -/
theorem frozenTargetOfFejerHighpassDeviation {γ c : ℝ} (hγ : γ < sharpHalfPacketExponent)
    (hc : c < 1/2304) (H d : ℕ → ℕ) (D : ℕ → Finset ℤ)
    (hLong : ∀ᶠ n : ℕ in atTop, (n.sqrt+1)*(conductorLogScale n)^2 ≤ H n ∧
      0<d n ∧ d n ≤ n.sqrt ∧ d n ≤ denominatorCutoff n)
    (hD : ∀ᶠ n : ℕ in atTop, ((D n).card:ℝ) ≤ (n:ℝ)^γ)
    (hSigned : ∀ᶠ n : ℕ in atTop, Even n → (∃ k : ℕ, n=6*k) →
      (∑ h ∈ tightTranslatedLagSupport n (tightFejerShiftPairs (H n)) (tightFejerShiftOffset (d n)) \ D n,
        tightHighpassPrimeDifferenceDeviation n false (tightFejerShiftPairs (H n))
          (tightFejerShiftWeight (H n)) (tightFejerShiftOffset (d n)) h *
          tightDifferenceKernel n (sharpGuardedHigherPeakNumerators n) h) ≤ c*n) :
    leasedStatement := by
  apply frozenTargetOfTightHighpassSparseMargin hγ hc (fun n => tightFejerShiftPairs (H n))
    (fun n => tightFejerShiftWeight (H n)) (fun n => tightFejerShiftOffset (d n)) D _ hD _ hSigned
  · filter_upwards [hLong] with n hn
    have ht : 0 < conductorLogScale n := by unfold conductorLogScale; omega
    have hp := (show 0 < (n.sqrt+1)*(conductorLogScale n)^2 by positivity).trans_le hn.1
    exact ⟨fun _ _ => tightFejerShiftWeight_nonneg _ _,sum_tightFejerShiftWeight_eq_one hp⟩
  · intro ε he
    filter_upwards [eventually_tightTruncatedRamanujanMass_le (half_pos he),
      eventually_abs_tightFejerPrimeDeviation_le H d hLong (half_pos he)] with n hM hE
    intro _ _
    have h := (le_abs_self _).trans hE
    change tightTruncatedRamanujanMass n +
      (∑ h ∈ Icc 1 n, tightPrimeDifferenceDeviation n h*tightFejerAveragedKernel n (H n) (d n) h) ≤ _
    linarith only [h,hM]

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_abs_tightFejerPrimeDeviation_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.frozenTargetOfFejerHighpassDeviation
