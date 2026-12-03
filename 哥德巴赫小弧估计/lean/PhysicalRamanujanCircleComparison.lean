import GuardedModelCircleTail
import PrimeDifferenceRamanujanTail

open Filter Finset MeasureTheory OAI.Problem337
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The absolute cross terms of a finite coherent sum cost at most the
separation bound times the two coefficient masses and the individual L1 budget. -/
theorem integral_abs_coherent_sq_sub_diagonal_le {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (F : ι → ℝ → ℂ) {M L : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i ∈ s, Continuous (F i))
    (hL : ∀ i ∈ s, (∫ t in (0 : ℝ)..1, ‖F i t‖) ≤ L)
    (hSep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ t,
      ‖F i t‖ * ‖F j t‖ ≤ M * (‖F i t‖ + ‖F j t‖)) :
    (∫ t in (0 : ℝ)..1, |‖∑ i ∈ s, c i * F i t‖^2 -
      ∑ i ∈ s, ‖c i * F i t‖^2|) ≤ 2 * M * (∑ i ∈ s, ‖c i‖)^2 * L := by
  classical
  let C := ∑ i ∈ s, ‖c i‖
  let A (t : ℝ) := ∑ i ∈ s, ‖c i‖ * ‖F i t‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  have hPoint (t : ℝ) : |‖∑ i ∈ s, c i * F i t‖^2 -
      ∑ i ∈ s, ‖c i * F i t‖^2| ≤ (2 * M * C) * A t := by
    let z (i : ι) := c i * F i t
    let Q (i j : ι) := (z i * conj (z j)).re
    have hDiag (i : ι) : Q i i = ‖z i‖^2 := by
      simp only [Q,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
    have hExpand : ‖∑ i ∈ s, z i‖^2 = ∑ i ∈ s, ∑ j ∈ s, Q i j := by
      calc
        _ = ((∑ i ∈ s, z i) * conj (∑ j ∈ s, z j)).re := by
          simp only [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
        _ = _ := by simp only [Q,map_sum,sum_mul,mul_sum,Complex.re_sum]
    have hOff : ‖∑ i ∈ s, z i‖^2 - ∑ i ∈ s, ‖z i‖^2 =
        ∑ i ∈ s, ∑ j ∈ s, if j = i then 0 else Q i j := by
      rw [hExpand,← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      calc
        _ = ∑ j ∈ s, (Q i j - if j = i then ‖z i‖^2 else 0) := by
          rw [sum_sub_distrib]
          simp [hi]
        _ = _ := by
          apply sum_congr rfl
          intro j _
          by_cases hji : j = i
          · subst j
            simp [hDiag]
          · simp [hji]
    have hRow (i : ι) :
        (∑ j ∈ s, ‖c i‖ * ‖c j‖ * (M * (‖F i t‖ + ‖F j t‖))) =
          M * ((‖c i‖ * ‖F i t‖) * C + ‖c i‖ * A t) := by
      calc
        _ = ∑ j ∈ s, M * ((‖c i‖ * ‖F i t‖) * ‖c j‖ +
            ‖c i‖ * (‖c j‖ * ‖F j t‖)) := by
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := by
          rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
    change |‖∑ i ∈ s, z i‖^2 - ∑ i ∈ s, ‖z i‖^2| ≤ _
    rw [hOff]
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, |if j = i then 0 else Q i j| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * (M * (‖F i t‖ + ‖F j t‖)) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        by_cases hji : j = i
        · rw [if_pos hji,abs_zero]
          positivity
        · rw [if_neg hji]
          calc
            |Q i j| ≤ ‖z i * conj (z j)‖ := Complex.abs_re_le_norm _
            _ = ‖c i‖ * ‖c j‖ * (‖F i t‖ * ‖F j t‖) := by
              simp only [z,norm_mul,Complex.norm_conj]
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hSep i hi j hj hji.symm t) (by positivity)
      _ = M * (A t * C + C * A t) := by
        rw [show _ = ∑ i ∈ s, M * ((‖c i‖ * ‖F i t‖) * C + ‖c i‖ * A t) from
          sum_congr rfl fun i _ => hRow i, ← mul_sum, sum_add_distrib,
          ← sum_mul, ← sum_mul]
      _ = _ := by ring
  have hCoherent : Continuous (fun t : ℝ => ∑ i ∈ s, c i * F i t) :=
    continuous_finsetSum s (fun i hi => continuous_const.mul (hF i hi))
  have hDiagonal : Continuous (fun t : ℝ => ∑ i ∈ s, ‖c i * F i t‖^2) :=
    continuous_finsetSum s (fun i hi => (continuous_const.mul (hF i hi)).norm.pow 2)
  have hA : Continuous A :=
    continuous_finsetSum s (fun i hi => continuous_const.mul (hF i hi).norm)
  have hIA : (∫ t in (0 : ℝ)..1, A t) ≤ C * L := by
    have hterm (i : ι) (hi : i ∈ s) :
        IntervalIntegrable (fun t => ‖c i‖ * ‖F i t‖) volume 0 1 :=
      (continuous_const.mul (hF i hi).norm).intervalIntegrable _ _
    unfold A
    rw [intervalIntegral.integral_finsetSum hterm]
    simp_rw [intervalIntegral.integral_const_mul]
    change _ ≤ (∑ i ∈ s, ‖c i‖) * L
    rw [← sum_mul]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hL i hi) (norm_nonneg _))
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (2 * M * C) * A t :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_abs.comp ((hCoherent.norm.pow 2).sub hDiagonal)).intervalIntegrable 0 1)
        ((continuous_const.mul hA).intervalIntegrable 0 1) (fun t _ => hPoint t)
    _ ≤ (2 * M * C) * (C * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hIA (by positivity)
    _ = _ := by ring

private noncomputable def physicalDirichlet (B : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range B, RealPhase.phase ((k : ℝ) * x)

private theorem physicalDirichlet_continuous (B : ℕ) : Continuous (physicalDirichlet B) := by
  unfold physicalDirichlet RealPhase.phase
  fun_prop

private theorem physicalDirichlet_l1_le (B : ℕ) (u : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖physicalDirichlet B (t-u)‖) ≤ Real.sqrt B := by
  by_cases hB : B = 0
  · simp [hB,physicalDirichlet]
  have hParseval : (∫ t in (0 : ℝ)..1, flatIntervalEnergy B t) = B := by
    unfold flatIntervalEnergy
    have h := finite_polynomial_parseval (range B) (fun _ => 1)
    simpa only [RealPhase.phase, mul_comm Complex.I, one_mul, norm_one, one_pow,
      sum_const, card_range, nsmul_eq_mul, mul_one] using h
  have hSq : (∫ t in (0 : ℝ)..1, ‖physicalDirichlet B (t-u)‖^2) = B := by
    change (∫ t in (0 : ℝ)..1, flatIntervalEnergy B (t-u)) = B
    rw [intervalIntegral.integral_comp_sub_right]
    have h := (flatIntervalEnergy_periodic B).intervalIntegral_add_eq (0-u) 0
    rw [show (0:ℝ)-u+1=1-u by ring,zero_add] at h
    exact h.trans hParseval
  let y (t : ℝ) := ‖physicalDirichlet B (t-u)‖
  change (∫ t in (0 : ℝ)..1, y t ^ 2) = B at hSq
  let m := Real.sqrt (B : ℝ)
  have hm : 0 < m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB))
  have hmSq : m^2 = (B : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy : Continuous y := ((physicalDirichlet_continuous B).comp
    (continuous_id.sub continuous_const)).norm
  have hi := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := fun t => (2*m)*y t) (g := fun t => y t ^ 2 + m^2) (by norm_num)
    ((continuous_const.mul hy).intervalIntegrable _ _)
    (((hy.pow 2).add continuous_const).intervalIntegrable _ _)
    (fun t _ => by nlinarith only [sq_nonneg (y t-m)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hy.pow 2).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_const,sub_zero,one_smul,hSq,hmSq] at hi
  change (∫ t in (0 : ℝ)..1, y t) ≤ m
  by_contra! h
  have h' := mul_lt_mul_of_pos_left h (show 0 < 2*m by positivity)
  nlinarith only [hi,h',hmSq]

private theorem physicalDirichlet_product_le {D : ℝ} (hD : 0 < D) {u v : ℝ}
    (hsep : ∀ m : ℤ, 1/D ≤ |u-v-m|) (B : ℕ) (t : ℝ) :
    ‖physicalDirichlet B (t-u)‖ * ‖physicalDirichlet B (t-v)‖ ≤
      D * (‖physicalDirichlet B (t-u)‖ + ‖physicalDirichlet B (t-v)‖) := by
  let x := t-u
  let y := t-v
  have hdist : 1/D ≤ RealPhase.integerDistance x + RealPhase.integerDistance y := by
    have h := hsep (round y - round x)
    have he : u-v-((round y-round x : ℤ) : ℝ) = (y-round y)-(x-round x) := by
      dsimp only [x,y]
      push_cast
      ring
    rw [he] at h
    exact h.trans ((abs_sub _ _).trans_eq (add_comm _ _))
  have hBound (z : ℝ) (hz : 1/(2*D) ≤ RealPhase.integerDistance z) :
      ‖physicalDirichlet B z‖ ≤ D := by
    have hpos := (show (0 : ℝ) < 1/(2*D) by positivity).trans_le hz
    have h := RealPhase.norm_sum_phase_le_envelope z B
    rw [RealPhase.envelope,ite_eq_right hpos.ne'] at h
    refine h.trans ((min_le_right _ _).trans ?_)
    apply (div_le_iff₀ (show 0 < 2*RealPhase.integerDistance z by positivity)).mpr
    have hh := (div_le_iff₀ (show 0 < 2*D by positivity)).mp hz
    nlinarith only [hh]
  change ‖physicalDirichlet B x‖ * ‖physicalDirichlet B y‖ ≤ _
  by_cases h : 1/(2*D) ≤ RealPhase.integerDistance x
  · exact (mul_le_mul_of_nonneg_right (hBound x h) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hD.le)
  · have hy : 1/(2*D) ≤ RealPhase.integerDistance y := by
      have he : 1/D = 2*(1/(2*D)) := by field_simp [hD.ne']
      rw [he] at hdist
      linarith only [hdist,lt_of_not_ge h]
    exact (mul_le_mul_of_nonneg_left (hBound y hy) (norm_nonneg _)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (norm_nonneg _)) hD.le)

private abbrev PhysicalCenter := Σ _ : ℕ, ℕ

private def physicalCenters (J : ℕ) : Finset PhysicalCenter :=
  (Icc 1 J).sigma reducedNumerators

private noncomputable def physicalCenter (r : PhysicalCenter) : ℝ := (r.2 : ℝ) / r.1

private noncomputable def physicalWeight (r : PhysicalCenter) : ℝ :=
  (μ r.1 : ℝ) / (r.1.totient : ℝ)

private theorem physicalCenters_separated {J : ℕ} {r s : PhysicalCenter}
    (hr : r ∈ physicalCenters J) (hs : s ∈ physicalCenters J) (hrs : r ≠ s)
    (m : ℤ) : 1/(J : ℝ)^2 ≤ |physicalCenter r-physicalCenter s-m| := by
  obtain ⟨q,a⟩ := r
  obtain ⟨d,b⟩ := s
  obtain ⟨hqJ,ha⟩ := mem_sigma.mp hr
  obtain ⟨hdJ,hb⟩ := mem_sigma.mp hs
  have hq : 0 < q := (mem_Icc.mp hqJ).1
  have hd : 0 < d := (mem_Icc.mp hdJ).1
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨haq,hac⟩ := mem_filter.mp ha
  obtain ⟨hbd,hbc⟩ := mem_filter.mp hb
  have ha0 : 0 ≤ (a : ℝ)/q := by positivity
  have hb0 : 0 ≤ (b : ℝ)/d := by positivity
  have ha1 : (a : ℝ)/q < 1 := (div_lt_one hqR).mpr (Nat.cast_lt.mpr (mem_range.mp haq))
  have hb1 : (b : ℝ)/d < 1 := (div_lt_one hdR).mpr (Nat.cast_lt.mpr (mem_range.mp hbd))
  let k : ℤ := (a : ℤ)*d-(b : ℤ)*q-m*q*d
  have he : (a : ℝ)/q-(b : ℝ)/d-m = (k : ℝ)/((q : ℝ)*d) := by
    dsimp [k]
    push_cast
    field_simp [hqR.ne',hdR.ne'] <;> ring
  have hk : k ≠ 0 := by
    intro hk
    rw [hk,Int.cast_zero,zero_div] at he
    have hm₁ : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    have hm₂ : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    have hm : m = 0 := by omega
    have hCross : a*d = b*q := by
      have h : (a : ℤ)*d = (b : ℤ)*q := by simpa [k,hm,sub_eq_zero] using hk
      exact_mod_cast h
    have hqd : q ∣ d := hac.symm.dvd_of_dvd_mul_left ⟨b,hCross.trans (Nat.mul_comm b q)⟩
    have hdq : d ∣ q := hbc.symm.dvd_of_dvd_mul_left ⟨a,hCross.symm.trans (Nat.mul_comm a d)⟩
    obtain rfl := Nat.dvd_antisymm hqd hdq
    have hab := Nat.eq_of_mul_eq_mul_right hq hCross
    exact hrs (by rw [hab])
  change 1/(J : ℝ)^2 ≤ |(a : ℝ)/q-(b : ℝ)/d-m|
  rw [he,abs_div,abs_of_pos (mul_pos hqR hdR)]
  calc
    _ ≤ 1/((q : ℝ)*d) := by
      apply one_div_le_one_div_of_le (mul_pos hqR hdR)
      rw [sq]
      exact mul_le_mul (Nat.cast_le.mpr (mem_Icc.mp hqJ).2)
        (Nat.cast_le.mpr (mem_Icc.mp hdJ).2) hdR.le (Nat.cast_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hk) (by positivity)

private theorem physicalWeight_sum_le (J : ℕ) :
    (∑ r ∈ physicalCenters J, |physicalWeight r|) ≤ J := by
  unfold physicalCenters
  rw [sum_sigma]
  calc
    _ ≤ ∑ _q ∈ Icc 1 J, (1 : ℝ) := by
      apply sum_le_sum
      intro q hq
      have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr
        (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
      have hμ : |(μ q : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
      simp only [physicalWeight,abs_div,abs_of_pos hφ,sum_const,reducedNumerators_card,nsmul_eq_mul]
      calc
        (q.totient : ℝ) * (|(μ q : ℝ)|/(q.totient : ℝ)) = |(μ q : ℝ)| := by field_simp [hφ.ne']
        _ ≤ _ := hμ
    _ = _ := by simp [Nat.card_Icc]

private noncomputable def physicalTerm (b B : ℕ) (r : PhysicalCenter) (t : ℝ) : ℂ :=
  RealPhase.phase ((b : ℝ)*(t-physicalCenter r)) * physicalDirichlet B (t-physicalCenter r)

private theorem norm_physicalTerm (b B : ℕ) (r : PhysicalCenter) (t : ℝ) :
    ‖physicalTerm b B r t‖ = ‖physicalDirichlet B (t-physicalCenter r)‖ := by
  rw [physicalTerm,norm_mul,RealPhase.norm_phase,one_mul]

/-- The coherent spectrum of the physical Ramanujan model on the integer
interval starting at b and containing B terms. -/
noncomputable def physicalRamanujanSpectrum (b B J : ℕ) (t : ℝ) : ℂ :=
  ∑ r ∈ physicalCenters J, (physicalWeight r : ℂ) * physicalTerm b B r t

/-- The physical coefficient, written with the negative additive phase. -/
noncomputable def physicalRamanujanCoefficient (J x : ℕ) : ℂ :=
  ∑ r ∈ physicalCenters J, (physicalWeight r : ℂ) *
    RealPhase.phase (-(x : ℝ)*physicalCenter r)

theorem physicalRamanujanCoefficient_eq_ramanujan (J x : ℕ) :
    physicalRamanujanCoefficient J x = ∑ q ∈ Icc 1 J,
      (((μ q : ℝ)/(q.totient : ℝ) : ℝ) : ℂ) * primeDifferenceRamanujanSum q x := by
  have hRow (q : ℕ) :
      (∑ a ∈ reducedNumerators q, RealPhase.phase (-(x : ℝ)*((a : ℝ)/q))) =
        conj (primeDifferenceRamanujanSum q x) := by
    unfold primeDifferenceRamanujanSum reducedNumerators
    rw [map_sum]
    apply sum_congr rfl
    intro a _
    rw [← Complex.exp_conj]
    unfold RealPhase.phase
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  unfold physicalRamanujanCoefficient physicalCenters
  rw [sum_sigma]
  apply sum_congr rfl
  intro q _
  simp only [physicalWeight,physicalCenter]
  rw [← mul_sum,hRow]
  by_cases hq : Squarefree q
  · rw [primeDifferenceRamanujanSum_eq_of_squarefree hq]
    simp
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

theorem physicalRamanujanSpectrum_eq_coefficients (b B J : ℕ) (t : ℝ) :
    physicalRamanujanSpectrum b B J t = ∑ k ∈ range B,
      physicalRamanujanCoefficient J (b+k) * RealPhase.phase (((b+k : ℕ) : ℝ)*t) := by
  unfold physicalRamanujanSpectrum physicalRamanujanCoefficient physicalTerm physicalDirichlet
  simp only [mul_sum,sum_mul,Nat.cast_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro r _
  let u := physicalCenter r
  calc
    _ = (physicalWeight r : ℂ) * RealPhase.phase (((b : ℝ)+k)*(t-u)) := by
      rw [← RealPhase.phase_add]
      congr 2
      dsimp only [u]
      ring
    _ = _ := by
      rw [mul_assoc,← RealPhase.phase_add]
      congr 2
      dsimp only [u]
      ring

private theorem physicalTerm_continuous (b B : ℕ) (r : PhysicalCenter) :
    Continuous (physicalTerm b B r) := by
  unfold physicalTerm
  apply Continuous.mul
  · unfold RealPhase.phase; fun_prop
  · exact (physicalDirichlet_continuous B).comp (continuous_id.sub continuous_const)

private theorem physicalRamanujan_diagonal (b B J : ℕ) (t : ℝ) :
    (∑ r ∈ physicalCenters J, ‖(physicalWeight r : ℂ) * physicalTerm b B r t‖^2) =
      truncatedPairModelEnergy B J t := by
  unfold physicalCenters truncatedPairModelEnergy
  rw [sum_sigma]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_physicalTerm]
  rfl

/-- For a cutoff J, the whole-circle L1 discrepancy between the coherent
Ramanujan square and its positive diagonal is at most 2 J^4 sqrt(B). -/
theorem physicalRamanujan_circle_abs_le (b B : ℕ) {J : ℕ} (hJ : 0 < J) :
    (∫ t in (0 : ℝ)..1, |‖physicalRamanujanSpectrum b B J t‖^2 -
      truncatedPairModelEnergy B J t|) ≤ 2*(J : ℝ)^4*Real.sqrt B := by
  have h := integral_abs_coherent_sq_sub_diagonal_le (physicalCenters J)
    (fun r => (physicalWeight r : ℂ)) (physicalTerm b B)
    (M := (J : ℝ)^2) (L := Real.sqrt B) (by positivity) (fun r _ => physicalTerm_continuous b B r)
    (fun r _ => by simpa only [norm_physicalTerm] using physicalDirichlet_l1_le B (physicalCenter r))
    (fun r hr s hs hrs t => by
      simp only [norm_physicalTerm]
      exact physicalDirichlet_product_le (by positivity) (physicalCenters_separated hr hs hrs) B t)
  simp only [physicalRamanujan_diagonal,Complex.norm_real,Real.norm_eq_abs] at h
  refine h.trans ?_
  calc
    _ ≤ 2*(J : ℝ)^2*(J : ℝ)^2*Real.sqrt B := by
      gcongr
      exact physicalWeight_sum_le J
    _ = _ := by ring

/-- A bounded measurable mask pays the positive model on the mask and
the whole-circle bound for the separated frequencies. -/
theorem physicalRamanujan_circle_weighted_le (b B : ℕ) {J : ℕ} (hJ : 0 < J)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1) :
    (∫ t in (0 : ℝ)..1, w t * ‖physicalRamanujanSpectrum b B J t‖^2) ≤
      (∫ t in (0 : ℝ)..1, w t * truncatedPairModelEnergy B J t) +
        2*(J : ℝ)^4*Real.sqrt B := by
  let H (t : ℝ) := ‖physicalRamanujanSpectrum b B J t‖^2
  let M := truncatedPairModelEnergy B J
  have hH : Continuous H := by
    exact (continuous_finsetSum (physicalCenters J)
      (fun r _ => continuous_const.mul (physicalTerm_continuous b B r))).norm.pow 2
  have hM : Continuous M := by
    have hD : Continuous (fun t : ℝ => ∑ r ∈ physicalCenters J,
        ‖(physicalWeight r : ℂ) * physicalTerm b B r t‖^2) :=
      continuous_finsetSum _ (fun r _ => (continuous_const.mul (physicalTerm_continuous b B r)).norm.pow 2)
    simpa only [physicalRamanujan_diagonal] using hD
  have hWI (f : ℝ → ℝ) (hf : Continuous f) :
      IntervalIntegrable (fun t => w t*f t) volume 0 1 := by
    refine (hf.norm.intervalIntegrable 0 1).mono_fun' (hw.mul hf.measurable).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hw₀ t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw₁ t)
  have hAbs : IntervalIntegrable (fun t => |H t-M t|) volume 0 1 :=
    (continuous_abs.comp (hH.sub hM)).intervalIntegrable _ _
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, w t * M t + |H t-M t| := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hWI H hH) ((hWI M hM).add hAbs)
      intro t _
      have h := (mul_le_mul_of_nonneg_left (le_abs_self (H t-M t)) (hw₀ t)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (hw₁ t))
      rw [mul_sub] at h
      linarith only [h]
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (hWI M hM) hAbs]
      exact add_le_add_left (physicalRamanujan_circle_abs_le b B hJ) _

/-- The coherent comparison error is sublinear for a power cutoff
up to n^(1/10), uniformly in the position and length of the interval. -/
theorem eventually_physicalRamanujan_circle_error_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B J : ℕ, B ≤ n+1 → (J : ℝ) ≤ (n : ℝ)^(1/10 : ℝ) →
      2*(J : ℝ)^4*Real.sqrt B ≤ ε*n := by
  have hGrowth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hGrowth.eventually_ge_atTop (4/ε)] with n hn hGrow
  intro B J hB hJ
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  change 4/ε ≤ (n : ℝ)^(1/10 : ℝ) at hGrow
  have hCoeff : 4 ≤ ε*(n : ℝ)^(1/10 : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hGrow
  have hJ4 : (J : ℝ)^4 ≤ (n : ℝ)^(2/5 : ℝ) := by
    calc
      _ ≤ ((n : ℝ)^(1/10 : ℝ))^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 4
      _ = _ := by rw [← Real.rpow_mul_natCast hn₀.le]; norm_num
  have hSqrt : Real.sqrt B ≤ 2*Real.sqrt n := by
    have hBR : (B : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hB
    calc
      _ ≤ Real.sqrt (4*(n : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hBR,hn₁])
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        rw [show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  calc
    _ ≤ 2*(n : ℝ)^(2/5 : ℝ)*(2*Real.sqrt n) := by gcongr
    _ = 4*(n : ℝ)^(9/10 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ = 4*((n : ℝ)^(2/5 : ℝ)*(n : ℝ)^(1/2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
    _ ≤ (ε*(n : ℝ)^(1/10 : ℝ))*(n : ℝ)^(9/10 : ℝ) :=
      mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hn₀.le _)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hn₀]; norm_num

#print axioms integral_abs_coherent_sq_sub_diagonal_le
#print axioms physicalRamanujanCoefficient_eq_ramanujan
#print axioms physicalRamanujanSpectrum_eq_coefficients
#print axioms physicalRamanujan_circle_abs_le
#print axioms physicalRamanujan_circle_weighted_le
#print axioms eventually_physicalRamanujan_circle_error_le

end Goldbach.PrivateResearch.FrozenFarey
