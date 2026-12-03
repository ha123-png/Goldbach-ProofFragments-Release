import AffineShortGroup
import TwoSidedGridCover

namespace MertensHighSquares

open Real MertensPiPsi MertensGridEdges MertensGlobalLmo

abbrev shortMacroCount : ℕ := 2359

def shortStep (s : Fin 24) : ℕ := s.val + 9

theorem shortStep_bounds (s : Fin 24) : 9 ≤ shortStep s ∧ shortStep s ≤ 32 := by
  have hs := s.isLt
  unfold shortStep
  omega

def shortMacroIndex (m : ℕ) : ℕ := min highPast (highFirst + 4095 * m)

def shortMacroGroups (m : ℕ) (s : Fin 24) : ℕ :=
  (shortMacroIndex (m + 1) - shortMacroIndex m + shortStep s - 1) / shortStep s

def shortMacroBucket (m : ℕ) (s : Fin 24) (j : ℕ) : ℕ :=
  min (shortMacroIndex (m + 1)) (shortMacroIndex m + shortStep s * j)

def shortFineBoundary (k : ℕ) : ℕ :=
  if k = highFirst then 100000692369
  else if k = highPast then 10^12 + 1
  else macroFloor k + 1

def shortLiStart (m : ℕ) : ℕ := max gridLiStart (macroFloor (shortMacroIndex m))

def shortLiEnd (m : ℕ) : ℕ := min gridLiEnd (macroCeil (shortMacroIndex (m + 1)))

private theorem shortMacroIndex_mono : Monotone shortMacroIndex := by
  intro m n h
  unfold shortMacroIndex
  exact min_le_min (le_refl _) (by omega)

theorem shortMacroBucket_zero (m : ℕ) (s : Fin 24) :
    shortMacroBucket m s 0 = shortMacroIndex m := by
  simp only [shortMacroBucket, Nat.mul_zero, Nat.add_zero]
  exact min_eq_right (shortMacroIndex_mono (Nat.le_succ m))

theorem shortMacroBucket_end (m : ℕ) (s : Fin 24) :
    shortMacroBucket m s (shortMacroGroups m s) = shortMacroIndex (m + 1) := by
  let w := shortMacroIndex (m + 1) - shortMacroIndex m
  let t := shortStep s
  have ht : 0 < t := (by decide : 0 < 9).trans_le (shortStep_bounds s).1
  have hmono : shortMacroIndex m ≤ shortMacroIndex (m + 1) := shortMacroIndex_mono (Nat.le_succ m)
  have hdiv := Nat.mod_add_div (w + t - 1) t
  have hmod := Nat.mod_lt (w + t - 1) ht
  have hceil : w ≤ t * ((w + t - 1) / t) := by omega
  apply min_eq_left
  have hw : shortMacroIndex (m + 1) = shortMacroIndex m + w := by dsimp only [w]; omega
  change shortMacroIndex (m + 1) ≤ shortMacroIndex m + t * ((w + t - 1) / t)
  exact hw.le.trans (Nat.add_le_add_left hceil _)

theorem cover_by_short_macros {P : ℕ → Prop} (steps : ℕ → Fin 24)
    (hcheck : ∀ m < shortMacroCount, ∀ j < shortMacroGroups m (steps m), ∀ n : ℕ,
      shortFineBoundary (shortMacroBucket m (steps m) j) ≤ n →
      n < shortFineBoundary (shortMacroBucket m (steps m) (j + 1)) → P n)
    (n : ℕ) (hlo : 100000692368 < n) (hhi : n ≤ 10^12) : P n := by
  have h0 : shortFineBoundary (shortMacroIndex 0) = 100000692369 := by decide +kernel
  have hEnd : shortFineBoundary (shortMacroIndex shortMacroCount) = 10^12 + 1 := by decide +kernel
  refine of_adjacent_groups (fun m => shortFineBoundary (shortMacroIndex m))
    (groups := shortMacroCount) ?_
    (by simpa only [h0] using Nat.succ_le_of_lt hlo)
    (by simpa only [hEnd] using Nat.lt_succ_of_le hhi)
  intro m hm p hp hp'
  exact of_adjacent_groups (fun j => shortFineBoundary (shortMacroBucket m (steps m) j))
    (groups := shortMacroGroups m (steps m)) (hcheck m hm)
    (by simpa only [shortMacroBucket_zero] using hp)
    (by simpa only [shortMacroBucket_end] using hp')

def shortSelectedAnchor (k : ℕ) : ℕ :=
  if k = highPast then shortFineBoundary k - 1 else shortFineBoundary k

def shortSelectedBucket (k : ℕ) : ℕ :=
  if k = highPast then highPast - 1 else k

def shortSelectedRequired (k C : ℕ) : ℕ := C + if k = highPast then 0 else 1

structure ShortAnchorCheck (k C : ℕ) (R : ℤ) : Prop where
  lowerRange : 10000 ≤ shortSelectedAnchor k
  upperRange : shortSelectedAnchor k ≤ 10^12
  labelFits : shortSelectedBucket k + 1 < 2^27
  labelGate : lowerGate density precision 27 (shortSelectedBucket k) (shortSelectedAnchor k) = true
  residualBound : R ≤ residual (shortSelectedBucket k)
  rounding : (shortSelectedRequired k C : ℚ) - 1 < anchorAffine (shortSelectedAnchor k) R

theorem ShortAnchorCheck.sound {k C : ℕ} {R : ℤ} (cert : ShortAnchorCheck k C R) :
    C ≤ Nat.primeCounting (shortFineBoundary k - 1) := by
  have hPos : 0 < shortSelectedAnchor k := (by decide : 0 < 10000).trans_le cert.lowerRange
  have hIdx := index_of_grid_gate hPos cert.labelFits cert.labelGate
  have hc := inclusive_count_of_residual cert.lowerRange cert.upperRange hIdx cert.residualBound cert.rounding
  by_cases h : k = highPast
  · simpa [shortSelectedAnchor, shortSelectedRequired, h] using hc
  · apply strict_prefix_of_leading_count
    simpa [shortSelectedAnchor, shortSelectedRequired, h] using hc

structure ShortGridCertificate (model : ShortPrimeModel) (β : ℝ) (m u v Cleft Cright : ℕ) where
  K : ℕ
  slope : ℚ
  lower : gridLiStart ≤ shortLiStart m
  ordered : shortLiStart m ≤ shortLiEnd m
  upper : shortLiEnd m ≤ gridLiEnd
  left : shortLiStart m ≤ u
  right : v ≤ shortLiEnd m
  positiveLog : 0 < gridLogLower (shortLiStart m)
  inverseLog : 1 / ((gridLogLower (shortLiStart m) : ℝ) / gridLogScale) ≤ (slope : ℝ)
  allowance : (K : ℝ) * ((gridLogUpper (shortLiEnd m) : ℝ) / gridLogScale) ≤
    2964e-9 * shortLiStart m + β * ((shortLiStart m).sqrt : ℝ) - 28
  check : ShortAffineCheck model (shortLiStart m) u v Cleft Cright
    ((gridLiUpper (shortLiStart m) : ℝ) - K) (slope : ℝ)

theorem ShortGridCertificate.sound {model : ShortPrimeModel} {β : ℝ} {m u v Cleft Cright : ℕ}
    (cert : ShortGridCertificate model β m u v Cleft Cright)
    (hStart : model.first ≤ gridLiStart) (hβ : 0 ≤ β)
    (hLeft : Cleft ≤ Nat.primeCounting (u - 1)) (hRight : Cright ≤ Nat.primeCounting v) :
    ∀ n : ℕ, u ≤ n → n ≤ v → RelaxedHighCountBound β n := by
  let a := shortLiStart m
  let b := shortLiEnd m
  have ha : 2 ≤ a := (by decide : 2 ≤ gridLiStart).trans cert.lower
  have hL := (grid_log_bounds a cert.lower (cert.ordered.trans cert.upper)).1
  have hLogB := (grid_log_bounds b (cert.lower.trans cert.ordered) cert.upper).2.1
  have hLi := (grid_li_bounds a cert.lower (cert.ordered.trans cert.upper)).1
  have hRoot : (a.sqrt : ℝ) ≤ √(a : ℝ) :=
    le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' a)
  have hK : (cert.K : ℝ) * log (b : ℝ) ≤ highCountDeficit β a := by
    have hmul := mul_le_mul_of_nonneg_left hLogB (Nat.cast_nonneg (α := ℝ) cert.K)
    have hrs := mul_le_mul_of_nonneg_left hRoot hβ
    have hs := cert.allowance
    change (cert.K : ℝ) * ((gridLogUpper b : ℝ) / gridLogScale) ≤
      2964e-9 * a + β * (a.sqrt : ℝ) - 28 at hs
    unfold highCountDeficit
    linarith only [hmul, hrs, hs]
  have hL0 : (0 : ℝ) < (gridLogLower a : ℝ) / gridLogScale :=
    div_pos (by exact_mod_cast cert.positiveLog) (by norm_num [gridLogScale])
  have hs0 := (one_div_nonneg.mpr hL0.le).trans cert.inverseLog
  apply short_group_of_line (ha.trans cert.left) (hStart.trans (cert.lower.trans cert.left))
    hs0 hLeft hRight cert.check
  intro n hun hnv
  exact macroLine_upper_of_tangent ha (cert.left.trans hun) (hnv.trans cert.right)
    hβ hL0 hL hLi cert.inverseLog hK

theorem high_of_short_macro_certificates (steps : ℕ → Fin 24) (models : ℕ → ShortPrimeModel)
    (C : ℕ → ℕ) (R : ℕ → ℤ)
    (hModels : ∀ m < shortMacroCount, (models m).first ≤ gridLiStart)
    (anchors : ∀ m < shortMacroCount, ∀ j ≤ shortMacroGroups m (steps m),
      ShortAnchorCheck (shortMacroBucket m (steps m) j)
        (C (shortMacroBucket m (steps m) j)) (R (shortMacroBucket m (steps m) j)))
    (checks : ∀ m < shortMacroCount, ∀ j < shortMacroGroups m (steps m),
      ShortGridCertificate (models m) 1.914 m
        (shortFineBoundary (shortMacroBucket m (steps m) j))
        (shortFineBoundary (shortMacroBucket m (steps m) (j + 1)) - 1)
        (C (shortMacroBucket m (steps m) j)) (C (shortMacroBucket m (steps m) (j + 1))))
    (n : ℕ) (hlo : 100000692368 < n) (hhi : n ≤ 10^12) : RelaxedHighCountBound 1.914 n := by
  refine cover_by_short_macros (P := RelaxedHighCountBound 1.914) steps ?_ n hlo hhi
  intro m hm j hj x hx hx'
  exact (checks m hm j hj).sound (hModels m hm) (by norm_num)
    (anchors m hm j hj.le).sound (anchors m hm (j + 1) (Nat.succ_le_of_lt hj)).sound x hx (by omega)

private def step16 : Fin 24 := ⟨7, by decide⟩

theorem short153_macro1440_coordinates :
    shortStep step16 = 16 ∧ shortMacroGroups 1440 step16 = 256 ∧
    shortMacroBucket 1440 step16 236 = 112135778 ∧
    shortMacroBucket 1440 step16 237 = 112135794 ∧
    shortFineBoundary 112135778 = 408292501577 ∧
    shortFineBoundary 112135794 = 408294059092 ∧
    shortLiStart 1440 = 407925094127 ∧ shortLiEnd 1440 = 408323555656 := by
  decide +kernel

/-- The tightest selected group in the numerical run with model 153 and the
per-macro step choice. The arithmetic is checked without count assumptions. -/
noncomputable def short153_macro1440_certificate :
    ShortGridCertificate short153 1.914 1440 408292501577 408294059091
      15891284614 15891343205 := by
  have hA := short153_macro1440_coordinates.2.2.2.2.2.2.1
  have hB := short153_macro1440_coordinates.2.2.2.2.2.2.2
  have hLogA : gridLogLower 407925094127 = 26734349391791441 := by decide +kernel
  have hLogB : gridLogUpper 408323555656 = 26735325735060263 := by decide +kernel
  have hU : gridLiUpper 407925094127 = 15877588629 := by decide +kernel
  have hRoot : (407925094127 : ℕ).sqrt = 638690 := by decide +kernel
  refine ⟨90947, 627553 / 16777216, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by rw [hA, hLogA]; decide,
    ?_, ?_, ?_⟩
  · rw [hA, hLogA]
    norm_num [gridLogScale]
  · rw [hB, hLogB, hA, hRoot]
    norm_num [gridLogScale]
  · rw [hA, hU]
    apply ShortAffineCheck.crossing (t := 408293678653)
    all_goals norm_num [intervalCrossing, intervalRight, short153, ShortPrimeModel.of_scaled,
      macroLine, clampGroupIndex, max_def, min_def, Rat.cast_div, Rat.cast_natCast]

theorem short153_macro1440_of_residuals
    (hLeft : (28366608254 : ℤ) ≤ residual 112135778)
    (hRight : (28366712404 : ℤ) ≤ residual 112135794) :
    ∀ n : ℕ, 408292501577 ≤ n → n ≤ 408294059091 → RelaxedHighCountBound 1.914 n := by
  have hl : 15891284615 ≤ Nat.primeCounting 408292501577 :=
    inclusive_count_of_residual (by decide) (by decide)
      (index_of_grid_gate (by decide) (by decide) (by decide +kernel)) hLeft
      (by norm_num [anchorAffine, slopeQ, errorQ])
  have hr : 15891343206 ≤ Nat.primeCounting 408294059092 :=
    inclusive_count_of_residual (by decide) (by decide)
      (index_of_grid_gate (by decide) (by decide) (by decide +kernel)) hRight
      (by norm_num [anchorAffine, slopeQ, errorQ])
  exact short153_macro1440_certificate.sound (by decide) (by norm_num)
    (strict_prefix_of_leading_count hl)
    (strict_prefix_of_leading_count (u := 408294059092) (C := 15891343205) hr)

-- One five-bit offset from 9 per macro, least significant macro first.
private def packed153Steps : ℕ :=
  0x1ce739ce6318c639ce7318c7398c739ce731ce731ce839ce739ce83a0e74210739d0741ce7398c7318a6318c6318c6298c6318c639ce7314a5318a5318c6318a6318e6314c6318c631cc739ce631ce74210741ce739d08420e739cc63a0e631ce8420e739ce74210841d0842108420e8421084210842108421294a5294a52a4a549425094a52842107420e739ce7420e73a1084210839ce741ce83a1095294a529294a5294a5494a52942108421094a10842508425084a5294a108420e7420e7318c6318c6318c5318c6318a5294a5294a4210842108429084214a631cc639ce741ce7398c6318c639ce739d06318a5294c5294c739ce74212839ce741cc6318c731ce739ce7398e6318c6318c731ce84210739cc731ce739ce841ce7398c6318e739ce7420e7318c6318c6318c6318c639ce739ce7398e7318e739cc739ce8425084210842528421073a0e7318e739d0839ce7398c739d2952d6b529294a9494a52952508421094a5294a54a5294a5294b5294a529494a5294a5294a5294a5294a94a5a94a4a52a5294a5296c5ad6b5256b529294a5284a52941ce7398e7398e73a108421294a0e742107398e7398e839ce639ce741ce7318e631cc631ce731d07420e73a10941ce731cc739cc739cc639d0839ce7398e739d073a508425494a1094a5294a109421074a5294a1084a9294a129421094a5294a12a5294a52949421094a10952949421295294a52d4a5294b5a94a5ad6b5ad6a5294949ce741d0839ce739ce7398c631ce7398e739ce6318c6318e73a107318c7318e7398e739ce9398c52908321084210a5294c639ce742108420e7318e639cc739ce6314c73a107398c7421094a96a525295292842129421073a1294254b5ad6b5294a5252842108420e73a10842108421084a94a5a9294252a5ad494a94a5ad8b5b1ad62d6b5ad6b5ad6a4a5294a5084a54a5316c635cd6b58b5b1ad6b5cd631ae739cd6b5ad6b5ce7be0f7358b5ad8c6358c6318c52d8c6318b5ad6b5a96a525294214a4a5084a1294210842109421294a5084252839ce739ce739ce73a1093a10942528421084a1294a506318c739d0739ce739ce73a0e7318e731ce639cc531cc63a1294a52b5ad6c5a92a4a5283a0e8421084a1094a1294a1084a528425284a1084a9494a94a4a52841d0741ce6298e7398e73a0e74a1094a94a5a94a4a0e84210849ce7399084210739d08421295ad6a5ad284a0e73a1294a4e739d094a94a5294a5b18d6318c6318c62d4a635ad73e10841f083e10839ae6b5ce7358c5ad6c63169421083a10739cc6318c6318c6421284a96c6b18a52d4a5ad694a94a5316a5296b52dad631ac6b18b5ad6a5318c62d6a6358c6b5ad6318d6b16c525295292a5ad495296b5b18c5adac62d8c6316c735ac62d6b5b16b6318b52d6b5a5284a54b5ad8d7c6108c1ee739ce7316a52d8a52949421084a54a4a52b5252a529694a507420e839cc6318c73a12841d094a5294254a4a52941d073a12a5b14a5254a5298b62d6c6316b52d6a5298c6358c62d694a98a52d8c6b18b525284a56c5ad284ad4a5294a5a54a5294b5ad6c6356a4a908421294210941d4839ce7318e739cc6298e6314c8520e741ce84a1294a5295296b5ad4b6b58c6316a5b16c5b1495296b5ad6c631cd6b16b5296b5254739d08398a4214c84ad4a4a54b5adac639cf83def7c210842328c6739ca52942107b98e6b5ad6b18b62d6c62d6b6b56b5a92a525295316a5a94b6316b5296b5b18c631ce7bdcd5b1494252a5b18d6b58b6316a5296b5b1ad6b5af7b9f08c5ee73def739ce7bdcf7c6108c2528ca528ca518c611841ac62d8d6b5ad6b16b635aa5318c6318c6b9cf7c6307c21083df0841ef7b58b62d8b6b5ac62d27394a5214a4210c739cc95a54a4a0e752d4a5ad8b5298b6316b5294a5ad8c6358a5b16b6318b5a908420c6298c639ce6294a4194c6294a52108410c22100210882008c43108820844218c8529084314c618c64214c731d095ad6b635ef84652842107bdcf7bdf08ca55a56b5b5ed7ad6b4a5ab5b5ad5a4a328ce3083e10

private def packed153Digit (m : ℕ) : ℕ := (packed153Steps >>> (5 * m)) % 32

def selected153Step (m : ℕ) : Fin 24 :=
  ⟨packed153Digit m % 24, Nat.mod_lt _ (by decide)⟩

theorem selected153_schedule_count :
    (∀ i : Fin shortMacroCount, packed153Digit i.val < 24) ∧
    ((List.range shortMacroCount).map (fun m => shortMacroGroups m (selected153Step m))).sum = 547322 ∧
    shortStep (selected153Step 1440) = 16 := by
  decide +kernel

end MertensHighSquares

#print axioms MertensHighSquares.shortMacroBucket_end
#print axioms MertensHighSquares.cover_by_short_macros
#print axioms MertensHighSquares.ShortAnchorCheck.sound
#print axioms MertensHighSquares.ShortGridCertificate.sound
#print axioms MertensHighSquares.high_of_short_macro_certificates
#print axioms MertensHighSquares.short153_macro1440_coordinates
#print axioms MertensHighSquares.short153_macro1440_certificate
#print axioms MertensHighSquares.short153_macro1440_of_residuals
#print axioms MertensHighSquares.selected153_schedule_count
