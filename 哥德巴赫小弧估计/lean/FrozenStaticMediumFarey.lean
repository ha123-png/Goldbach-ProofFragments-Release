import HalfHighFareyLayerBudget
import HalfHighFareyLayerScale
import LongFareyPhysicalWidth

open Filter Finset
open scoped Topology

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private noncomputable def physicalFareyCenters (n R : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 R).sigma (selectedHalfHighNumerators n)).map
    (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding

private theorem mem_physicalFareyCenters {n R s b : ℕ} :
    (s, b) ∈ physicalFareyCenters n R ↔ s ∈ Icc 1 R ∧ b ∈ selectedHalfHighNumerators n s := by
  rw [physicalFareyCenters]
  constructor
  · intro h
    obtain ⟨⟨q,a⟩, hqa, heq⟩ := mem_map.mp h
    change (q,a) = (s,b) at heq
    cases heq
    exact mem_sigma.mp hqa
  · rintro ⟨hs,hb⟩
    exact mem_map.mpr ⟨⟨s,b⟩, mem_sigma.mpr ⟨hs,hb⟩, rfl⟩

private theorem physicalFareyCenters_rightEnd_not_mem (n R : ℕ) :
    (1, 1) ∉ physicalFareyCenters n R := by
  classical
  intro h
  have h' := (mem_filter.mp (mem_physicalFareyCenters.mp h).2).1
  exact (not_lt_of_ge le_rfl) (mem_range.mp h')

private theorem physicalFareyCenters_sum (n R : ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ physicalFareyCenters n R, f z.1) =
      ∑ s ∈ Icc 1 R, ((selectedHalfHighNumerators n s).card : ℝ) * f s := by
  rw [physicalFareyCenters, sum_map]
  change (∑ z ∈ (Icc 1 R).sigma (selectedHalfHighNumerators n), f z.1) = _
  simp only [sum_sigma, sum_const, nsmul_eq_mul]

/-- The sum of static row widths charged to any nonnegative bounded height.
The physical cover counts each reduced center at most once. -/
private theorem staticRowHeight_le_physicalWidth {n : ℕ} (hn : 1 ≤ n)
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 n) (A : ℕ → Finset ℕ)
    (S : Finset (ℕ × ℕ)) (radius : (ℕ × ℕ) → ℝ)
    (hRadius : ∀ z ∈ S, 0 ≤ radius z)
    (hInv : ∀ z ∈ S, ∀ q ∈ Q, 1 / (q : ℝ) ≤ radius z)
    (hCover : ∀ q ∈ Q, ∀ a ∈ A q, ∃ z ∈ S,
      |(a : ℝ) / q - (z.2 : ℝ) / z.1| ≤ radius z)
    (V : ℕ → ℕ → ℝ) {Y : ℝ} (hY : 0 ≤ Y) (hV : ∀ q ∈ Q, ∀ a ∈ A q, V q a ≤ Y) :
    (∑ q ∈ Q, (2 / (((n : ℝ) + 1) * (q : ℝ))) * ∑ a ∈ A q, V q a) ≤
      6 * Y * ∑ z ∈ S, radius z := by
  classical
  let w (q : ℕ) : ℝ := 2 / (((n : ℝ) + 1) * (q : ℝ))
  let B (z : ℕ × ℕ) (q : ℕ) := (A q).filter (fun a : ℕ =>
    |(a : ℝ) / q - (z.2 : ℝ) / z.1| ≤ radius z)
  have hRow (q : ℕ) (hq : q ∈ Q) : (A q).card ≤ ∑ z ∈ S, (B z q).card := by
    have hSub : A q ⊆ S.biUnion (fun z => B z q) := by
      intro a ha
      obtain ⟨z, hz, hDist⟩ := hCover q hq a ha
      exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨ha, hDist⟩⟩
    exact (card_le_card hSub).trans card_biUnion_le
  have hw (q : ℕ) : 0 ≤ w q := by dsimp [w]; positivity
  have hAll (z : ℕ × ℕ) (hz : z ∈ S) :
      (∑ q ∈ Q, w q * ((B z q).card : ℝ)) ≤ 6 * radius z :=
    longFareyPhysicalWidth_le_of_inv_le hn (hRadius z hz) ((z.2 : ℝ) / z.1) Q hQ
      (hInv z hz) (B z) (fun _ _ _ ha => (mem_filter.mp ha).2)
  change (∑ q ∈ Q, w q * ∑ a ∈ A q, V q a) ≤ _
  calc
    _ ≤ ∑ q ∈ Q, w q * (((A q).card : ℝ) * Y) := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (hw q)
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (hV q hq)
    _ = Y * (∑ q ∈ Q, w q * ((A q).card : ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ Y * (∑ q ∈ Q, w q * ∑ z ∈ S, ((B z q).card : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun q hq => ?_) hY
      have h : ((A q).card : ℝ) ≤ ∑ z ∈ S, ((B z q).card : ℝ) := by exact_mod_cast hRow q hq
      exact mul_le_mul_of_nonneg_left h (hw q)
    _ = Y * (∑ z ∈ S, ∑ q ∈ Q, w q * ((B z q).card : ℝ)) := by
      congr 1
      simp_rw [mul_sum]
      exact sum_comm
    _ ≤ Y * (∑ z ∈ S, 6 * radius z) := mul_le_mul_of_nonneg_left (sum_le_sum hAll) hY
    _ = _ := by rw [← mul_sum]; ring

/-- Static true-prime energy at the row width, for arbitrary
rows whose mesh spacing is at most the smallest relevant physical radius. -/
theorem frozenStaticMediumFarey_explicit {n : ℕ} (hn : 4 ≤ n)
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 n) (A : ℕ → Finset ℕ)
    (hInv : ∀ q ∈ Q, (1 : ℝ) / q ≤ 1 / (n : ℝ) ^ (24 / 25 : ℝ))
    (hHalf : ∀ q ∈ Q, ∀ a ∈ A q, (length n : ℝ) / 2 < packet (length n) ((a : ℝ) / q))
    (hHeight : ∀ q ∈ Q, ∀ a ∈ A q,
      ‖frozenPrimeSpectrum n ((a : ℝ) / q)‖ ^ 2 ≤ (n : ℝ) ^ (146 / 125 : ℝ))
    (hPhysical : ∀ q ∈ Q, ∀ a ∈ A q,
      ∃ s ∈ Icc 1 ⌊(n : ℝ) ^ (23 / 50 : ℝ)⌋₊, ∃ b ≤ s, b.Coprime s ∧
        |(a : ℝ) / q - (b : ℝ) / s| ≤ 1 / ((s : ℝ) * Real.sqrt n)) :
    (∑ q ∈ Q, (2 / (((n : ℝ) + 1) * (q : ℝ))) *
      ∑ a ∈ A q, ‖frozenPrimeSpectrum n ((a : ℝ) / q)‖ ^ 2) ≤
        3 * (4 + 8 * Real.exp (109 / 5)) * (n : ℝ) ^ (499 / 500 : ℝ) := by
  classical
  let R : ℕ := ⌊(n : ℝ) ^ (23 / 50 : ℝ)⌋₊
  let S₀ := physicalFareyCenters n R
  let S := insert (1,1) S₀
  let radius (z : ℕ × ℕ) : ℝ := 1 / ((z.1 : ℝ) * Real.sqrt n)
  let Y := (n : ℝ) ^ (146 / 125 : ℝ)
  let C : ℝ := 2 * Real.exp (109 / 5)
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hR : (R : ℝ) ≤ (n : ℝ) ^ (23 / 50 : ℝ) := Nat.floor_le (by positivity)
  have hS (z : ℕ × ℕ) (hz : z ∈ S) :
      0 < z.1 ∧ (z.1 : ℝ) ≤ (n : ℝ) ^ (23 / 50 : ℝ) := by
    rcases mem_insert.mp hz with rfl | hz₀
    · exact ⟨by decide, Real.one_le_rpow hn₁ (by norm_num)⟩
    · obtain ⟨s, b⟩ := z
      have hs := mem_Icc.mp ((mem_physicalFareyCenters.mp hz₀).1)
      exact ⟨hs.1, (Nat.cast_le.mpr hs.2).trans hR⟩
  have hRadius (z : ℕ × ℕ) : 0 ≤ radius z := by dsimp [radius]; positivity
  have hFloorInv (z : ℕ × ℕ) (hz : z ∈ S) :
      1 / (n : ℝ) ^ (24 / 25 : ℝ) ≤ radius z := by
    obtain ⟨hs, hsU⟩ := hS z hz
    dsimp only [radius]
    refine one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.mpr hs) (Real.sqrt_pos.2 hn₀)) ?_
    calc
      _ ≤ (n : ℝ) ^ (23 / 50 : ℝ) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hsU (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]; norm_num
  have hCover (q : ℕ) (hq : q ∈ Q) (a : ℕ) (ha : a ∈ A q) :
      ∃ z ∈ S, |(a : ℝ) / q - (z.2 : ℝ) / z.1| ≤ radius z := by
    obtain ⟨s, hs, b, hbs, hc, hdist⟩ := hPhysical q hq a ha
    by_cases hlt : b < s
    · have hNear : |(a : ℝ) / q - (b : ℝ) / s| ≤ 1 / Real.sqrt n := by
        refine hdist.trans (one_div_le_one_div_of_le (by positivity) ?_)
        exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (Nat.one_le_cast.mpr (mem_Icc.mp hs).1)
      have hb : b ∈ selectedHalfHighNumerators n s := by
        unfold selectedHalfHighNumerators
        exact mem_filter.mpr ⟨mem_range.mpr hlt, hc, (a : ℝ) / q, hNear, hHalf q hq a ha⟩
      exact ⟨(s,b), mem_insert_of_mem (mem_physicalFareyCenters.mpr ⟨hs,hb⟩), hdist⟩
    · have heq : b = s := le_antisymm hbs (le_of_not_gt hlt)
      subst b
      have hs₁ : s = 1 := by simpa [Nat.Coprime] using hc
      subst s
      exact ⟨(1,1), mem_insert_self (1,1) S₀, hdist⟩
  have hBound := staticRowHeight_le_physicalWidth (by omega : 1 ≤ n) Q hQ A S radius
    (fun z _ => hRadius z) (fun z hz q hq => (hInv q hq).trans (hFloorInv z hz)) hCover
    (fun q a => ‖frozenPrimeSpectrum n ((a : ℝ) / q)‖ ^ 2) (show 0 ≤ Y by positivity) hHeight
  have hSum : (∑ z ∈ S, radius z) = (1 / Real.sqrt n) *
      ((∑ s ∈ Icc 1 R, ((selectedHalfHighNumerators n s).card : ℝ) / s) + 1) := by
    rw [sum_insert (physicalFareyCenters_rightEnd_not_mem n R)]
    rw [physicalFareyCenters_sum n R (fun s => 1 / ((s : ℝ) * Real.sqrt n))]
    dsimp only [radius, Prod.fst, Nat.cast_one]
    have hRow : (∑ s ∈ Icc 1 R, ((selectedHalfHighNumerators n s).card : ℝ) *
          (1 / ((s : ℝ) * Real.sqrt n))) = (1 / Real.sqrt n) *
          ∑ s ∈ Icc 1 R, ((selectedHalfHighNumerators n s).card : ℝ) / s := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (mem_Icc.mp hs).1
      field_simp [hs₀.ne', (Real.sqrt_pos.2 hn₀).ne']
    rw [hRow]
    ring
  have hHarmonic := selectedHalfHigh_harmonic_bound hn R
  have hY : Y = ((n : ℝ) ^ (73 / 125 : ℝ)) ^ 2 := by
    dsimp only [Y]
    rw [pow_two, ← Real.rpow_add hn₀]
    norm_num
  have hRoot : 1 / Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) / n := by
    rw [← Real.sqrt_eq_rpow]
    apply (div_eq_div_iff (Real.sqrt_pos.2 hn₀).ne' hn₀.ne').2
    simpa only [one_mul] using (Real.mul_self_sqrt hn₀.le).symm
  have hPower := halfHighFareyLayer_explicit_bound (C := C) hn₁ (by positivity)
  have hEnd : 2 * Y * (1 / Real.sqrt (n : ℝ)) ≤ 2 * (n : ℝ) ^ (499 / 500 : ℝ) := by
    have hProd : Y * (1 / Real.sqrt (n : ℝ)) = (n : ℝ) ^ (167 / 250 : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn₀.le]
      dsimp only [Y]
      rw [← Real.rpow_add hn₀]
      norm_num
    rw [mul_assoc, hProd]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by norm_num)
  have hW : 0 ≤ 2 * C * (n : ℝ) ^ (-(13 / 100) : ℝ) := by positivity
  have hSub : (∑ s ∈ Icc 1 R, ((selectedHalfHighNumerators n s).card : ℝ) / s) ≤
      (n : ℝ) ^ (1 / 4 : ℝ) + 2 * C * (n : ℝ) ^ (-(13 / 100) : ℝ) * (n : ℝ) ^ (23 / 50 : ℝ) :=
    hHarmonic.trans (add_le_add_right (mul_le_mul_of_nonneg_left hR hW) _)
  have hMain : 2 * Y * (1 / Real.sqrt (n : ℝ)) *
        ((n : ℝ) ^ (1 / 4 : ℝ) + 2 * C * (n : ℝ) ^ (-(13 / 100) : ℝ) * (n : ℝ) ^ (23 / 50 : ℝ)) ≤
      (2 + 4 * C) * (n : ℝ) ^ (499 / 500 : ℝ) := by
    rw [hY, hRoot]
    exact hPower
  calc
    _ ≤ 6 * Y * (∑ z ∈ S, radius z) := hBound
    _ ≤ 6 * Y * ((1 / Real.sqrt (n : ℝ)) *
        ((n : ℝ) ^ (1 / 4 : ℝ) + 2 * C * (n : ℝ) ^ (-(13 / 100) : ℝ) * (n : ℝ) ^ (23 / 50 : ℝ) + 1)) := by
      rw [hSum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hSub _) (by positivity))
        (by positivity)
    _ ≤ 3 * ((2 + 4 * C) * (n : ℝ) ^ (499 / 500 : ℝ) + 2 * (n : ℝ) ^ (499 / 500 : ℝ)) := by
      linear_combination 3 * hMain + 3 * hEnd
    _ = _ := by dsimp [C]; ring

private theorem eventually_staticMedium_logCutoff_le :
    ∀ᶠ n : ℕ in atTop, (((Nat.log 2 (n + 2)) ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 25 : ℝ) := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hAsymptotic := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 25)).comp_tendsto hCast).bound
    (c := (1 / 256 : ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1,
    hAsymptotic] with n hn hLog hSmall
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLg : 1 ≤ Real.log (n : ℝ) := hLog
  have h4 : Real.log (n : ℝ) ^ 4 ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (1 / 25 : ℝ) := by
    change ‖Real.log (n : ℝ) ^ (4 : ℝ)‖ ≤
      (1 / 256 : ℝ) * ‖(n : ℝ) ^ (1 / 25 : ℝ)‖ at hSmall
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hnR _)] using hSmall
  let k := Nat.log 2 (n + 2)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hTwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hBinary : (2 : ℝ) ^ k ≤ (n : ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have hLogBinary := Real.log_le_log (by positivity) (hBinary.trans (by linarith only [hTwo] :
    (n : ℝ) + 2 ≤ 2*n))
  rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn₀.ne'] at hLogBinary
  have hK : (k : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
    have hLower : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9.le]
    linarith only [hLogBinary, Real.log_two_lt_d9.le,
      mul_le_mul_of_nonneg_left hLower (Nat.cast_nonneg (α := ℝ) k)]
  have hCut : ((k ^ 4 : ℕ) : ℝ) ≤ 16 * (1 + Real.log (n : ℝ)) ^ 4 := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (2 * (1 + Real.log (n : ℝ))) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg k) hK 4
      _ = _ := by ring
  have h16 : 16 * (1 + Real.log (n : ℝ)) ^ 4 ≤ 256 * Real.log (n : ℝ) ^ 4 := by
    calc
      _ ≤ 16 * (2 * Real.log (n : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hLg]) (by linarith only [hLg]) 4) (by norm_num)
      _ = _ := by ring
  apply hCut.trans (h16.trans _)
  linarith only [h4]

/-- The actual long denominator cutoff satisfies the required grid spacing.
This form has the same finite row weights as the static center energy. -/
theorem eventually_frozenStaticMediumFarey_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset ℕ) (A : ℕ → Finset ℕ),
      Q ⊆ Ioc (n / (Nat.log 2 (n + 2)) ^ 4) n →
      (∀ q ∈ Q, ∀ a ∈ A q, (length n : ℝ) / 2 < packet (length n) ((a : ℝ) / q)) →
      (∀ q ∈ Q, ∀ a ∈ A q,
        ‖frozenPrimeSpectrum n ((a : ℝ) / q)‖ ^ 2 ≤ (n : ℝ) ^ (146 / 125 : ℝ)) →
      (∀ q ∈ Q, ∀ a ∈ A q,
        ∃ s ∈ Icc 1 ⌊(n : ℝ) ^ (23 / 50 : ℝ)⌋₊, ∃ b ≤ s, b.Coprime s ∧
          |(a : ℝ) / q - (b : ℝ) / s| ≤ 1 / ((s : ℝ) * Real.sqrt n)) →
      (∑ q ∈ Q, (2 / (((n : ℝ) + 1) * (q : ℝ))) *
        ∑ a ∈ A q, ‖frozenPrimeSpectrum n ((a : ℝ) / q)‖ ^ 2) ≤ ε * (n : ℝ) := by
  let C : ℝ := 3 * (4 + 8 * Real.exp (109 / 5))
  have hDecay : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 500) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 500)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hCD : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 / 500) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul C
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_staticMedium_logCutoff_le,
    hCD.eventually_lt_const hε] with n hn hCut hSmall
  intro Q A hLong hHalf hHeight hPhysical
  let P : ℕ := (Nat.log 2 (n + 2)) ^ 4
  have hP : 0 < P := pow_pos (Nat.log_pos (by decide) (by omega)) _
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp04 : 0 < (n : ℝ) ^ (1 / 25 : ℝ) := Real.rpow_pos_of_pos hn₀ _
  have hprod : (n : ℝ) ^ (24 / 25 : ℝ) * (n : ℝ) ^ (1 / 25 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn₀]
    norm_num
  have hQ : Q ⊆ Icc 1 n := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (hLong hq)
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hlo), hhi⟩
  have hInv (q : ℕ) (hq : q ∈ Q) : (1 : ℝ) / q ≤ 1 / (n : ℝ) ^ (24 / 25 : ℝ) := by
    have hNat : n < q * P := (Nat.div_lt_iff_lt_mul hP).mp (mem_Ioc.mp (hLong hq)).1
    have hReal : (n : ℝ) ≤ (q : ℝ) * (P : ℝ) := by exact_mod_cast hNat.le
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn₀ _)
    apply (mul_le_mul_iff_of_pos_right hp04).mp
    rw [hprod]
    exact hReal.trans (mul_le_mul_of_nonneg_left hCut (Nat.cast_nonneg _))
  refine (frozenStaticMediumFarey_explicit hn Q hQ A hInv hHalf hHeight hPhysical).trans ?_
  change C * (n : ℝ) ^ (499 / 500 : ℝ) ≤ ε * (n : ℝ)
  rw [show (499 / 500 : ℝ) = -(1 / 500 : ℝ) + 1 by norm_num, Real.rpow_add_one hn₀.ne', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hSmall.le hn₀.le

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenStaticMediumFarey_explicit
#print axioms Goldbach.PrivateResearch.eventually_frozenStaticMediumFarey_le
