import Conjectures.Goldbach.PacketLagEnergyIdentity
import Conjectures.Goldbach.PacketMaskLogDecay
import Conjectures.Goldbach.PacketShortLagEnvelope

/-!
Private conditional reduction of L-goldbach-cut-aa389335d0fa4030a5630be5.
The long-lag bound is still an input. This file is not a solution to submit.
-/

namespace Goldbach.PrivateResearch.Aa389FromFullPacketLags

open MeasureTheory

noncomputable section

def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

def lowWeight (n k : ℕ) : ℝ := if k ^ 3 ≤ n then primeWeight k else 0

def highWeight (n k : ℕ) : ℝ := primeWeight k - lowWeight n k

def additiveCharacter (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

def primeSpectrum (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * additiveCharacter ((k : ℝ) * t)

def arcOrder (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2

def narrowArcs (n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ arcOrder n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (arcOrder n : ℝ) / ((q : ℝ) * n)}

def packetLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def packetMean (n : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (packetLength n),
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (packetLength n : ℝ)

def resonantMinorArcs (n : ℕ) : Set ℝ :=
  {t | t ∉ narrowArcs n ∧ (1 / 2 : ℝ) < packetMean n t}

def wideArcs (n : ℕ) (allowed : ℕ → Prop) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ arcOrder n ^ 2 ∧ a ≤ q ∧ a.Coprime q ∧ allowed q ∧
    |t - (a : ℝ) / q| ≤ (arcOrder n : ℝ) ^ 2 / ((q : ℝ) * n)}

def energyDensity (n : ℕ) (t : ℝ) : ℝ := ‖primeSpectrum n (highWeight n) t‖ ^ 2

def spikeThreshold (n : ℕ) : ℝ := (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4

def deepSpikeSet (n : ℕ) : Set ℝ :=
  (resonantMinorArcs n \ wideArcs n (fun _ => True)) ∩
    {t | spikeThreshold n < energyDensity n t}

def maskedIntegral (s : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  intervalIntegral (s.indicator f) (0 : ℝ) 1 volume

def maskArea (n : ℕ) : ℝ := maskedIntegral (resonantMinorArcs n) (fun _ => 1)

def cosineMoment (n h : ℕ) : ℝ :=
  maskedIntegral (resonantMinorArcs n) (fun t => Real.cos (2 * Real.pi * (h : ℝ) * t))

def correlation (n h : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1 - h), a k * a (k + h)

def shortEnergy (n : ℕ) : ℝ :=
  correlation n 0 (highWeight n) * cosineMoment n 0 +
    2 * ∑ h ∈ Finset.Icc 1 (min n (packetLength n ^ 2)),
      correlation n h (highWeight n) * cosineMoment n h

def longEnergy (n : ℕ) : ℝ :=
  2 * ∑ h ∈ Finset.Icc (packetLength n ^ 2 + 1) n,
    correlation n h (highWeight n) * cosineMoment n h

private theorem measurable_narrowArcs (n : ℕ) : MeasurableSet (narrowArcs n) := by
  simp only [narrowArcs, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  iterate 4 refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact measurableSet_le
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable) measurable_const

private theorem measurable_wideArcs (n : ℕ) (allowed : ℕ → Prop) :
    MeasurableSet (wideArcs n allowed) := by
  simp only [wideArcs, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  iterate 5 refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact measurableSet_le
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable) measurable_const

private theorem measurable_resonantMinorArcs (n : ℕ) :
    MeasurableSet (resonantMinorArcs n) := by
  have hc : Continuous (packetMean n) := by
    unfold packetMean
    fun_prop
  simp only [resonantMinorArcs, Set.ofPred_and]
  exact (measurable_narrowArcs n).compl.inter
    (measurableSet_lt measurable_const hc.measurable)

private theorem deepSpikeEnergy_le_fullEnergy (n : ℕ) :
    maskedIntegral (deepSpikeSet n) (energyDensity n) ≤
      maskedIntegral (resonantMinorArcs n) (energyDensity n) := by
  have hc : Continuous (energyDensity n) := by
    unfold energyDensity primeSpectrum additiveCharacter
    fun_prop
  have hB := measurable_resonantMinorArcs n
  have hD : MeasurableSet (deepSpikeSet n) :=
    (hB.diff (measurable_wideArcs n (fun _ => True))).inter
      (measurableSet_lt measurable_const hc.measurable)
  have integrable {s : Set ℝ} (hs : MeasurableSet s) :
      IntervalIntegrable (s.indicator (energyDensity n)) volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hc.intervalIntegrable (μ := volume) 0 1)).indicator hs
  unfold maskedIntegral
  apply intervalIntegral.integral_mono_on zero_le_one (integrable hD) (integrable hB)
  intro t _
  by_cases ht : t ∈ deepSpikeSet n
  · have htB : t ∈ resonantMinorArcs n := ht.1.1
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem htB]
  · rw [Set.indicator_of_notMem ht]
    exact Set.indicator_nonneg (fun x _ => sq_nonneg ‖primeSpectrum n (highWeight n) x‖) t

-- The same log comparison appears in Task17a78f24710ba10f4c21a84c_aux.len_upper.
private theorem packetLength_le (n : ℕ) (hn : 1 ≤ n) :
    (packetLength n : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 n) hp
  rw [Real.log_pow] at hl
  have half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlen : packetLength n ≤ 1 + Nat.log 2 n := by
    unfold packetLength
    omega
  have hlenR : (packetLength n : ℝ) ≤ 1 + (Nat.log 2 n : ℝ) := by exact_mod_cast hlen
  linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

private theorem highWeight_abs_le (n k : ℕ) (hk : k ≤ n) (hn : 1 ≤ n) :
    |highWeight n k| ≤ Real.log (n : ℝ) := by
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases hlo : k ^ 3 ≤ n
  · simpa [highWeight, lowWeight, hlo] using hnlog
  by_cases hp : k.Prime
  · have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hp.one_lt.le
    have hk₀ : 0 < (k : ℝ) := zero_lt_one.trans_le hk₁
    simpa [highWeight, lowWeight, primeWeight, hlo, hp, abs_of_nonneg (Real.log_nonneg hk₁)]
      using Real.log_le_log hk₀ (show (k : ℝ) ≤ n by exact_mod_cast hk)
  · simpa [highWeight, lowWeight, primeWeight, hlo, hp] using hnlog

theorem shortEnergy_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |shortEnergy n| ≤ ε * (n : ℝ) := by
  obtain ⟨N, hN⟩ := Conjectures.Goldbach.PacketMaskLogDecay 4 (ε / 18) (by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN := le_trans (le_max_left N 1) hn
  have hn₁ := le_trans (le_max_right N 1) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnlog := Real.log_nonneg hnR
  have hEnvelope : |shortEnergy n| ≤
      (1 + 2 * (packetLength n : ℝ) ^ 2) * ((n : ℝ) + 1) *
        Real.log (n : ℝ) ^ 2 * cosineMoment n 0 :=
    Conjectures.Goldbach.PacketShortLagEnvelope n (highWeight n) (Real.log (n : ℝ))
      hnlog (fun k hk => highWeight_abs_le n k hk hn₁)
  have hzero : cosineMoment n 0 = maskArea n := by simp [cosineMoment, maskArea]
  have hArea₀ : 0 ≤ maskArea n := by
    unfold maskArea maskedIntegral
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun t _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t)
  let x := 1 + Real.log (n : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hx₂ : 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have hL₂ : (packetLength n : ℝ) ^ 2 ≤ (2 * x) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (packetLength_le n hn₁) 2
  have hFactor : 1 + 2 * (packetLength n : ℝ) ^ 2 ≤ 9 * x ^ 2 := by nlinarith
  have hLog₂ : Real.log (n : ℝ) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ hnlog (by dsimp [x]; linarith) 2
  have hN₂ : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have hSmall : x ^ 4 * maskArea n ≤ ε / 18 := hN n hnN
  rw [hzero] at hEnvelope
  calc
    |shortEnergy n| ≤
        (1 + 2 * (packetLength n : ℝ) ^ 2) * ((n : ℝ) + 1) *
          Real.log (n : ℝ) ^ 2 * maskArea n := hEnvelope
    _ ≤ (9 * x ^ 2) * (2 * (n : ℝ)) * x ^ 2 * maskArea n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hFactor hN₂ (by positivity) (by positivity))
          hLog₂ (by positivity) (by positivity)) hArea₀
    _ = 18 * (n : ℝ) * (x ^ 4 * maskArea n) := by ring
    _ ≤ 18 * (n : ℝ) * (ε / 18) := mul_le_mul_of_nonneg_left hSmall (by positivity)
    _ = ε * (n : ℝ) := by ring

theorem deepSpikeEnergy_of_longEnergy {c : ℝ} (hc : c < 1 / 2304)
    (hLong : ∃ N : ℕ, ∀ n ≥ N, Even n → (∃ k : ℕ, n = 6 * k) →
      longEnergy n ≤ c * (n : ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → (∃ k : ℕ, n = 6 * k) →
      maskedIntegral (deepSpikeSet n) (energyDensity n) ≤ (n : ℝ) / 2304 := by
  obtain ⟨Nl, hNl⟩ := hLong
  obtain ⟨Ns, hNs⟩ := shortEnergy_eventually_le (1 / 2304 - c) (sub_pos.mpr hc)
  refine ⟨max Nl Ns, fun n hn he hmod => ?_⟩
  have hs := (le_abs_self (shortEnergy n)).trans (hNs n (le_trans (le_max_right Nl Ns) hn))
  have hl := hNl n (le_trans (le_max_left Nl Ns) hn) he hmod
  calc
    maskedIntegral (deepSpikeSet n) (energyDensity n) ≤
        maskedIntegral (resonantMinorArcs n) (energyDensity n) :=
      deepSpikeEnergy_le_fullEnergy n
    _ = shortEnergy n + longEnergy n :=
      Conjectures.Goldbach.PacketLagEnergyIdentity n (highWeight n)
    _ ≤ (1 / 2304 - c) * (n : ℝ) + c * (n : ℝ) := add_le_add hs hl
    _ = (n : ℝ) / 2304 := by ring

theorem frozenStatement_of_62b1e4
    (hLong : ∃ N : ℕ, ∀ n ≥ N, Even n → longEnergy n ≤ (n : ℝ) / 4608) :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
    have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I);
    have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5);
    have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
    have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)};
    have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ);
    have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8;
    have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ));
    have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9);
    have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11};
    have x11 : ℕ → (ℕ → Prop) → Set ℝ := fun (x11 : ℕ) (x12 : ℕ → Prop) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x4 x11 ^ (2 : ℕ) ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ x12 x14 ∧ |x13 - ↑x15 / ↑x14| ≤ ↑(x4 x11) ^ (2 : ℕ) / (↑x14 * ↑x11)};
    have x12 : ℕ → ℝ → ℝ := fun (x12 : ℕ) (x13 : ℝ) => ‖x3 x12 (x7 x12) x13‖ ^ (2 : ℕ);
    have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑x13 * ((1 : ℝ) + Real.log ↑x13) ^ (4 : ℕ);
    have x14 : Set ℝ → (ℝ → ℝ) → ℝ := fun (x14 : Set ℝ) (x15 : ℝ → ℝ) => intervalIntegral (x14.indicator x15) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume;
    ∃ (x15 : ℕ), ∀ x16 ≥ x15, Even x16 → (∃ (x19 : ℕ), x16 = (6 : ℕ) * x19) → x14 ((x10 x16 \ x11 x16 fun (x20 : ℕ) => True) ∩ {x20 : ℝ | x13 x16 < x12 x16 x20}) (x12 x16) ≤ ↑x16 / (2304 : ℝ) := by
  have hc : (1 / 4608 : ℝ) < 1 / 2304 := by norm_num
  apply deepSpikeEnergy_of_longEnergy hc
  obtain ⟨N, hN⟩ := hLong
  refine ⟨N, fun n hn he _ => ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using hN n hn he

end

end Goldbach.PrivateResearch.Aa389FromFullPacketLags
