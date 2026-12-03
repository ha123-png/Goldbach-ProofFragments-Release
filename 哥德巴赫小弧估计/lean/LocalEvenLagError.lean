import GridLagSmoothing
import HalfIntegerArcMass

open Filter Finset MeasureTheory OAI.Problem337

namespace Goldbach.PrivateResearch

noncomputable def localLagWidth (n : ℕ) : ℕ := ⌈16 * halfIntegerHeight n⌉₊
def localLagPower (n : ℕ) : ℕ := Nat.log 2 n + 1

noncomputable def localEvenLagMultiplier (n j : ℕ) : ℝ :=
  normalizedFejer (localLagWidth n) (0 - 2 * ((j : ℝ)/packetFejerMesh n)) ^ localLagPower n

noncomputable def localEvenLagError (n : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, (1 - localEvenLagMultiplier n j) * (dyadicLagRow n (logCutoffDyadicDepth n) j).re

private theorem halfIntegerArc_gap {x H : ℝ} (hx : x ∈ Set.Icc 0 1) (hH : 1 ≤ H)
    (hOut : x ∉ halfIntegerArc H) (a : ℤ) : 1/(8*H) ≤ |2*x - a| := by
  have hstep : 1/(8*H) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  by_cases hlo : 0 ≤ a
  · by_cases hhi : a ≤ 2
    · by_contra! he
      apply hOut
      refine ⟨a.toNat, by omega, ?_⟩
      have hcast : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hlo
      simpa only [hcast] using he.le
    · have ha : (3:ℝ) ≤ a := by exact_mod_cast (by omega : (3:ℤ) ≤ a)
      rw [abs_of_nonpos (by linarith only [hx.2,ha])]
      linarith only [hstep,hx.2,ha]
  · have ha : (a:ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ (-1:ℤ))
    rw [abs_of_nonneg (by linarith only [hx.1,ha])]
    linarith only [hstep,hx.1,ha]

theorem eventually_selected_grid_local_even_multiplier :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Set ℝ) (J : Finset ℕ), D ⊆ Set.Icc 0 1 →
      (∀ x ∈ D, x ∉ halfIntegerArc (halfIntegerHeight n)) →
      (∀ j ∈ J, ∃ x ∈ D, ∃ z : ℤ,
        |x - ((j:ℝ)/packetFejerMesh n + (z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) →
      ∀ j ∈ J, localEvenLagMultiplier n j ≤ (n:ℝ)^(-2:ℝ) := by
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 41/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 32
  filter_upwards [hGrow,eventually_ge_atTop (1:ℕ),
    eventually_logScale_le_rpow (ε:=1/100) (a:=1) (by norm_num) (by norm_num)]
    with n hG hn hLog D J hI hGood hBack j hj
  let H := halfIntegerHeight n
  let M := packetFejerMesh n
  let T := localLagWidth n
  let p := localLagPower n
  let c : ℝ := (j:ℝ)/M
  let u := 0-2*c
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 := zero_lt_one.trans_le hn1
  have hH : 1 ≤ H := one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg n))
  have hH0 := zero_lt_one.trans_le hH
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (packetFejerMesh_pos n)
  have hT : 16*H ≤ (T:ℝ) := Nat.le_ceil _
  have hT0 : 0 < (T:ℝ) := (by positivity : 0 < 16*H).trans_le hT
  have hScale : 32*H ≤ (M:ℝ) := calc
    _ ≤ (n:ℝ)^(41/100:ℝ) * ((n:ℝ)^(1/100:ℝ))^10 := by
      apply mul_le_mul hG (pow_le_pow_left₀ (by positivity) (by simpa only [one_mul] using hLog) _) (by positivity) (by positivity)
    _ = (n:ℝ)^(51/100:ℝ) := by rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]; norm_num
    _ ≤ _ := (rpow_lt_packetFejerMesh n).le
  obtain ⟨x,hx,z,hz⟩ := hBack j hj
  let b := round u
  have hsep := halfIntegerArc_gap (hI hx) hH (hGood x hx) (2*z-b)
  have htri : |2*x - ((2*z-b:ℤ):ℝ)| ≤ 2*|x-(c+z)| + |u-(b:ℝ)| := by
    calc
      _ = |2*(x-(c+z)) - (u-b)| := by congr 1; dsimp [u]; push_cast; ring
      _ ≤ |2*(x-(c+z))| + |u-b| := abs_sub _ _
      _ = _ := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have herr : 2*|x-(c+z)| ≤ 1/(16*H) := calc
    _ ≤ 2*(1/(M:ℝ)) := mul_le_mul_of_nonneg_left hz (by norm_num)
    _ ≤ _ := by field_simp; linarith only [hScale]
  have hd : 1/(16*H) ≤ RealPhase.integerDistance u := by
    change 1/(16*H) ≤ |u-(b:ℝ)|
    have he : 1/(8*H) = 2*(1/(16*H)) := by ring
    rw [he] at hsep
    linarith only [hsep,htri,herr]
  have hb : 1/(2*(T:ℝ)*(1/(16*H))) ≤ 1/2 := by
    field_simp
    linarith only [hT]
  have hF := normalizedFejer_le_of_integerDistance (Nat.cast_pos.mp hT0) (by positivity) hd
  have hsmall : normalizedFejer T u ≤ (1/2:ℝ)^2 := hF.trans (pow_le_pow_left₀ (by positivity) hb 2)
  have hp : (n:ℝ) ≤ (2:ℝ)^p := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  change normalizedFejer T u ^ p ≤ _
  calc
    _ ≤ ((1/2:ℝ)^2)^p := pow_le_pow_left₀ (normalizedFejer_nonneg ..) hsmall p
    _ = (((2:ℝ)^p)^2)⁻¹ := by rw [one_div, inv_pow, inv_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := by rw [Real.rpow_neg hn0.le,Real.rpow_two]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hn0.le hp 2)

/-- Removing the exceptional half-integer arcs leaves a triangular lag filter
on even integer shifts. The denominator-energy premise is the official one. -/
theorem eventually_localEvenLagError_controls_peak_mass
    (hOfficial : LateStepOfficialArcEnergy) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (D : Set ℝ),
      (n : ℝ)^(1 + 2601 / 20000 : ℝ) ≤ y → MeasurableSet D →
      D ⊆ halfPacketWindow (ImprovedPacketTail.length n) → HasNearRootResidualPeaks n y D →
      ∃ J : Finset ℕ, J ⊆ range (packetFejerMesh n) ∧
        (∀ j ∈ J, ∃ x ∈ D \ halfIntegerArc (halfIntegerHeight n), ∃ z : ℤ,
          |x - ((j:ℝ)/packetFejerMesh n + (z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) ∧
        (∫ t in (0:ℝ)..1, shiftedFejerPowerSum (packetFejerMesh n) J 64 t) ≤
          2*(n:ℝ)^(-(3/25):ℝ) ∧
        (1/4:ℝ)^64 * (y*volume.real D) ≤
          512*(ε*n/(1+Real.log n)^2 + localEvenLagError n J) := by
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [eventually_halfIntegerArc_peak_mass_of_official_arc_energy hOfficial hη,
    eventually_logCutoff_dyadicPrimePairError_controls_peak_mass hη,
    eventually_abs_dyadicPairError_sub_grid_filter_le hη, eventually_selected_grid_local_even_multiplier]
    with n hBad hPeak hFilter hMult y D hy hMeas hWindow hPeaks
  let A := halfIntegerArc (halfIntegerHeight n)
  let G := D \ A
  have hA : MeasurableSet A := measurableSet_halfIntegerArc _
  have hG : MeasurableSet G := hMeas.diff hA
  have hDom : D ⊆ Set.Icc 0 1 := fun t ht => ⟨(hWindow ht).1.1.le,(hWindow ht).1.2⟩
  have hGD : G ⊆ D := Set.sdiff_subset
  have hFin : volume D ≠ ⊤ := ((measure_mono hDom).trans_lt measure_Icc_lt_top).ne
  have hvol : volume.real (D ∩ A) + volume.real G = volume.real D := measureReal_inter_add_sdiff hA hFin
  obtain ⟨J,hJ,hBack,hMean,hm⟩ := hPeak y G hy hG (hGD.trans hWindow)
    (fun x hx => hPeaks x (hGD hx))
  have hb := hBad y D hy hPeaks hMeas hDom
  change y * volume.real (D ∩ A) ≤ _ at hb
  have hg := hFilter J (logCutoffDyadicDepth n) (localEvenLagMultiplier n) hJ
    (fun j hj => ⟨pow_nonneg (normalizedFejer_nonneg ..) _,
      hMult G J (hGD.trans hDom) (fun _ ht => ht.2) hBack j hj⟩)
  have hg' := (abs_le.mp hg).2
  change rectangularDyadicWeightedPrimePairError n J (logCutoffDyadicDepth n) - localEvenLagError n J ≤ _ at hg'
  refine ⟨J,hJ,hBack,hMean,?_⟩
  let P := (1/4:ℝ)^64
  have hP : P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnon : 0 ≤ y * volume.real (D ∩ A) := mul_nonneg
    ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hy) measureReal_nonneg
  have h1 := (mul_le_of_le_one_left hnon hP).trans hb
  rw [← hvol,mul_add,mul_add]
  change P*(y*volume.real G) ≤ _ at hm
  change P*(y*volume.real (D ∩ A)) + P*(y*volume.real G) ≤ _
  have hb0 : 0 ≤ ε * n / (1+Real.log n)^2 := by positivity
  have hquarter : η*n/(1+Real.log n)^2 = (ε*n/(1+Real.log n)^2)/4 := by dsimp only [η]; ring
  rw [hquarter] at hm hg' h1
  linarith only [hm,hg',h1,hb0]

/-- The integer shifts in the averaging measure have the same parity as h. -/
theorem localEvenLag_phase_difference (n : ℕ) (h : ℤ) (hh : Even h) (x : ℝ) :
    let T := localLagWidth n
    let p := localLagPower n
    let B : ℤ := (p : ℤ) * ((T : ℤ)-1)
    ((1-normalizedFejer T (0-2*x)^p : ℝ):ℂ) * integerFourierPhase h x =
      ∑ u ∈ Icc (-B) B, (centeredFejerPowerCoeff T p u : ℂ) *
        (integerFourierPhase h x - integerFourierPhase (h+2*u) x) := by
  intro T p B
  obtain ⟨k,hk⟩ := hh
  have hH : 1 ≤ halfIntegerHeight n := one_le_pow₀ (by linarith only [Real.log_natCast_nonneg n])
  have hT : 0 < T := Nat.ceil_pos.mpr (by positivity)
  have he (v : ℤ) : integerFourierPhase v (2*x) = integerFourierPhase (2*v) x := by
    unfold integerFourierPhase
    congr 1
    push_cast
    ring
  have hd := one_sub_smoother_mul_phase hT p k (2*x)
  simp_rw [he] at hd
  simpa only [hk, ← two_mul, mul_add] using hd

theorem localEvenLag_support_bound (n : ℕ) :
    ((2 * localLagPower n * (localLagWidth n - 1) : ℕ) : ℝ) ≤
      32 * ((Nat.log 2 n : ℝ) + 1) * (1 + Real.log n)^10 := by
  have hH : 1 ≤ halfIntegerHeight n := one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg n))
  have hT : 0 < localLagWidth n := Nat.ceil_pos.mpr (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 16 * halfIntegerHeight n by positivity)
  have hgap : ((localLagWidth n : ℝ) - 1) ≤ 16 * halfIntegerHeight n := by
    change (localLagWidth n : ℝ) < 16*halfIntegerHeight n+1 at hceil
    linarith only [hceil]
  simp only [Nat.cast_mul, Nat.cast_sub (Nat.succ_le_iff.mpr hT), Nat.cast_one, Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2*(localLagPower n:ℝ))).trans_eq
  simp only [localLagPower, Nat.cast_add, Nat.cast_one, halfIntegerHeight]
  ring

#print axioms eventually_localEvenLagError_controls_peak_mass
#print axioms localEvenLag_phase_difference

end Goldbach.PrivateResearch


