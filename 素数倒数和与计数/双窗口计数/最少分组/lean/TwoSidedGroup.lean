import LeadingAnchorTransfer

namespace MertensHighSquares

open Real Set MertensPiPsi

noncomputable def wheelRight (W v C : ℕ) (x : ℝ) : ℝ :=
  C - (Nat.totient W : ℝ) * (1 + ((v : ℝ) - x) / W)

noncomputable def wheelCrossing (W v Cleft Cright : ℕ) : ℝ :=
  v - ((Cright : ℝ) - Cleft - Nat.totient W) * W / Nat.totient W

noncomputable def macroLine (a : ℕ) (I s x : ℝ) : ℝ :=
  I + s * (x - a)

def clampGroupIndex (u v : ℕ) (t : ℤ) : ℤ :=
  max (u : ℤ) (min (v : ℤ) t)

theorem right_prime_count_of_wheel {W n v C : ℕ} (hW : W ≠ 0) (hWn : W ≤ n)
    (hnv : n ≤ v) (hC : C ≤ Nat.primeCounting v) :
    wheelRight W v C n ≤ (Nat.primeCounting n : ℝ) := by
  have hc := Nat.primeCounting_add_le hW hWn (v - n)
  have hsum : n + (v - n) = v := by omega
  rw [hsum] at hc
  have hn : (C : ℝ) ≤ (Nat.primeCounting n : ℝ) +
      (Nat.totient W : ℝ) * ((((v - n) / W : ℕ) : ℝ) + 1) := by
    exact_mod_cast hC.trans hc
  have hW0 : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero hW
  have hdiv : (((v - n) / W : ℕ) : ℝ) ≤ ((v : ℝ) - n) / W := by
    apply (le_div_iff₀ hW0).mpr
    rw [← Nat.cast_sub hnv]
    exact_mod_cast Nat.div_mul_le_self (v - n) W
  have hg := mul_le_mul_of_nonneg_left (add_le_add_right hdiv 1)
    (Nat.cast_nonneg (α := ℝ) (Nat.totient W))
  unfold wheelRight
  linarith only [hn, hg]

private theorem wheelRight_change (W v C : ℕ) (x y : ℝ) :
    wheelRight W v C y - wheelRight W v C x =
      ((Nat.totient W : ℝ) / W) * (y - x) := by
  unfold wheelRight
  ring

private theorem macroLine_change (a : ℕ) (I s x y : ℝ) :
    macroLine a I s y - macroLine a I s x = s * (y - x) := by
  unfold macroLine
  ring

theorem wheelRight_at_crossing {W v Cleft Cright : ℕ} (hW : W ≠ 0)
    (hφ : 0 < Nat.totient W) :
    wheelRight W v Cright (wheelCrossing W v Cleft Cright) = Cleft := by
  have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast hW
  have hφ0 : (Nat.totient W : ℝ) ≠ 0 := by exact_mod_cast hφ.ne'
  unfold wheelRight wheelCrossing
  field_simp [hW0, hφ0]
  ring

/-- A certificate may supply the floor of the real crossing as a signed integer.
Clamping the two tested integers handles a crossing outside the group. -/
theorem macroLine_le_two_sided_of_crossing {W v u Cleft Cright a n : ℕ} {t : ℤ}
    {I s : ℝ} (hW : W ≠ 0) (hφ : 0 < Nat.totient W)
    (hs : 0 ≤ s) (hsW : s ≤ (Nat.totient W : ℝ) / W)
    (ht : (t : ℝ) ≤ wheelCrossing W v Cleft Cright)
    (ht' : wheelCrossing W v Cleft Cright ≤ (t : ℝ) + 1)
    (h0 : let p := (clampGroupIndex u v t : ℝ)
      macroLine a I s p ≤ max (Cleft : ℝ) (wheelRight W v Cright p))
    (h1 : let p := (clampGroupIndex u v (t + 1) : ℝ)
      macroLine a I s p ≤ max (Cleft : ℝ) (wheelRight W v Cright p))
    (hun : u ≤ n) (hnv : n ≤ v) :
    macroLine a I s n ≤ max (Cleft : ℝ) (wheelRight W v Cright n) := by
  have huI : (u : ℤ) ≤ (n : ℤ) := by exact_mod_cast hun
  have hvI : (n : ℤ) ≤ (v : ℤ) := by exact_mod_cast hnv
  have hWφ : (0 : ℝ) ≤ (Nat.totient W : ℝ) / W := hs.trans hsW
  have he := wheelRight_at_crossing (v := v) (Cleft := Cleft) (Cright := Cright) hW hφ
  by_cases hnt : (n : ℤ) ≤ t
  · let p := clampGroupIndex u v t
    have hnpI : (n : ℤ) ≤ p := le_max_of_le_right (le_min hvI hnt)
    have hptI : p ≤ t := max_le (huI.trans hnt) (min_le_right ..)
    have hnp : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnpI
    have hpt : (p : ℝ) ≤ (t : ℝ) := by exact_mod_cast hptI
    have hchange := wheelRight_change W v Cright p (wheelCrossing W v Cleft Cright)
    have hnon := mul_nonneg hWφ (sub_nonneg.mpr (hpt.trans ht))
    have hright : wheelRight W v Cright p ≤ Cleft := by
      linarith only [hchange, hnon, he]
    change macroLine a I s p ≤ max (Cleft : ℝ) (wheelRight W v Cright p) at h0
    rw [max_eq_left hright] at h0
    have htarget := macroLine_change a I s n p
    have hnon' := mul_nonneg hs (sub_nonneg.mpr hnp)
    exact (show macroLine a I s n ≤ (Cleft : ℝ) by
      linarith only [h0, htarget, hnon']).trans (le_max_left ..)
  · let p := clampGroupIndex u v (t + 1)
    have htn : t + 1 ≤ (n : ℤ) := by omega
    have hpnI : p ≤ (n : ℤ) := max_le huI ((min_le_right ..).trans htn)
    have htpI : t + 1 ≤ p := le_max_of_le_right (le_min (htn.trans hvI) le_rfl)
    have hpn : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpnI
    have htp : (t : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast htpI
    have hchange := wheelRight_change W v Cright (wheelCrossing W v Cleft Cright) p
    have hnon := mul_nonneg hWφ (sub_nonneg.mpr (ht'.trans htp))
    have hright : (Cleft : ℝ) ≤ wheelRight W v Cright p := by
      linarith only [hchange, hnon, he]
    change macroLine a I s p ≤ max (Cleft : ℝ) (wheelRight W v Cright p) at h1
    rw [max_eq_right hright] at h1
    have htarget := macroLine_change a I s p n
    have hright' := wheelRight_change W v Cright p n
    have hmul := mul_le_mul_of_nonneg_right hsW (sub_nonneg.mpr hpn)
    exact (show macroLine a I s n ≤ wheelRight W v Cright n by
      linarith only [h1, htarget, hright', hmul]).trans (le_max_right ..)

theorem two_sided_group_of_line {β I s : ℝ} {W a u v Cleft Cright : ℕ} {t : ℤ}
    (hu : 2 ≤ u) (hWu : W ≤ u) (hW : W ≠ 0) (hφ : 0 < Nat.totient W)
    (hCleft : Cleft ≤ Nat.primeCounting (u - 1)) (hCright : Cright ≤ Nat.primeCounting v)
    (hs : 0 ≤ s) (hsW : s ≤ (Nat.totient W : ℝ) / W)
    (ht : (t : ℝ) ≤ wheelCrossing W v Cleft Cright)
    (ht' : wheelCrossing W v Cleft Cright ≤ (t : ℝ) + 1)
    (h0 : let p := (clampGroupIndex u v t : ℝ)
      macroLine a I s p ≤ max (Cleft : ℝ) (wheelRight W v Cright p))
    (h1 : let p := (clampGroupIndex u v (t + 1) : ℝ)
      macroLine a I s p ≤ max (Cleft : ℝ) (wheelRight W v Cright p))
    (hUpper : ∀ n : ℕ, u ≤ n → n ≤ v →
      li standardOffset n - highCountDeficit β n / log n ≤ macroLine a I s n) :
    ∀ n : ℕ, u ≤ n → n ≤ v → RelaxedHighCountBound β n := by
  intro n hun hnv
  have hleft : (Cleft : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
    exact_mod_cast hCleft.trans (Nat.monotone_primeCounting ((Nat.sub_le u 1).trans hun))
  have hright := right_prime_count_of_wheel hW (hWu.trans hun) hnv hCright
  have hbound := macroLine_le_two_sided_of_crossing hW hφ hs hsW ht ht' h0 h1 hun hnv
  have hπ := (hUpper n hun hnv).trans (hbound.trans (max_le hleft hright))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hu.trans hun
  have hlog := log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hn2)
  have hd : -(highCountDeficit β n / log n) ≤ discrepancy standardOffset n := by
    unfold discrepancy piCount
    rw [Nat.floor_natCast]
    linarith only [hπ]
  have h := mul_le_mul_of_nonneg_right hd hlog.le
  rw [neg_mul, div_mul_cancel₀ _ hlog.ne'] at h
  exact h

-- The tangent estimate is the focused-import version of GridLiAffine.li_upper_tangent.
private theorem upper_tangent_at {a x L : ℝ} (ha : 2 ≤ a) (hax : a ≤ x)
    (hL0 : 0 < L) (hL : L ≤ log a) :
    li standardOffset x ≤ li standardOffset a + (x - a) / L := by
  have hd (t : ℝ) (ht : t ∈ Icc a x) := li_hasDerivAt standardOffset (ha.trans ht.1)
  have hc : ContinuousOn (li standardOffset) (Icc a x) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hD : DifferentiableOn ℝ (li standardOffset) (interior (Icc a x)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hder (t : ℝ) (ht : t ∈ interior (Icc a x)) :
      deriv (li standardOffset) t ≤ 1 / L := by
    have hmem := interior_subset ht
    rw [(hd t hmem).deriv]
    exact one_div_le_one_div_of_le hL0 (hL.trans (log_le_log (by linarith only [ha]) hmem.1))
  have h := (convex_Icc a x).image_sub_le_mul_sub_of_deriv_le hc hD hder
    a ⟨le_rfl, hax⟩ x ⟨hax, le_rfl⟩ hax
  have he : (1 / L) * (x - a) = (x - a) / L := by
    rw [mul_comm, mul_one_div]
  rw [he] at h
  linarith only [h]

theorem macroLine_upper_of_tangent {β L U s : ℝ} {a b K n : ℕ}
    (ha : 2 ≤ a) (han : a ≤ n) (hnb : n ≤ b)
    (hβ : 0 ≤ β) (hL0 : 0 < L) (hL : L ≤ log (a : ℝ))
    (hU : li standardOffset (a : ℝ) ≤ U) (hs : 1 / L ≤ s)
    (hK : (K : ℝ) * log (b : ℝ) ≤ highCountDeficit β a) :
    li standardOffset n - highCountDeficit β n / log n ≤ macroLine a (U - K) s n := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
  have ht := upper_tangent_at haR hanR hL0 hL
  have hk := group_allowance_of_endpoints ha hβ hK n han hnb
  have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hanR)
  rw [mul_comm (1 / L), mul_one_div] at hm
  unfold macroLine
  linarith only [ht, hk, hU, hm]

theorem two_sided_group_of_tangent {β L U s : ℝ} {W a b u v K Cleft Cright : ℕ} {t : ℤ}
    (ha : 2 ≤ a) (hau : a ≤ u) (hvb : v ≤ b) (hWu : W ≤ u)
    (hW : W ≠ 0) (hφ : 0 < Nat.totient W)
    (hCleft : Cleft ≤ Nat.primeCounting (u - 1)) (hCright : Cright ≤ Nat.primeCounting v)
    (hβ : 0 ≤ β) (hL0 : 0 < L) (hL : L ≤ log (a : ℝ))
    (hU : li standardOffset (a : ℝ) ≤ U)
    (hs : 1 / L ≤ s) (hsW : s ≤ (Nat.totient W : ℝ) / W)
    (hK : (K : ℝ) * log (b : ℝ) ≤ highCountDeficit β a)
    (ht : (t : ℝ) ≤ wheelCrossing W v Cleft Cright)
    (ht' : wheelCrossing W v Cleft Cright ≤ (t : ℝ) + 1)
    (h0 : let p := (clampGroupIndex u v t : ℝ)
      macroLine a (U - K) s p ≤ max (Cleft : ℝ) (wheelRight W v Cright p))
    (h1 : let p := (clampGroupIndex u v (t + 1) : ℝ)
      macroLine a (U - K) s p ≤ max (Cleft : ℝ) (wheelRight W v Cright p)) :
    ∀ n : ℕ, u ≤ n → n ≤ v → RelaxedHighCountBound β n := by
  have hs0 := (one_div_nonneg.mpr hL0.le).trans hs
  apply two_sided_group_of_line (ha.trans hau) hWu hW hφ hCleft hCright hs0 hsW ht ht' h0 h1
  intro n hun hnv
  exact macroLine_upper_of_tangent ha (hau.trans hun) (hnv.trans hvb) hβ hL0 hL hU hs hK

private theorem wheel210_totient : Nat.totient 210 = 48 := by decide +kernel

theorem group4095_arithmetic :
    (109917008648 : ℝ) ≤ wheelCrossing 210 109917049345 4508824852 4508834202 ∧
    wheelCrossing 210 109917049345 4508824852 4508834202 ≤ (109917008649 : ℝ) ∧
    macroLine 109826753464 4505274566 (659945 / 16777216) 109917008648 + 6983 / 256 ≤
      max (4508824852 : ℝ) (wheelRight 210 109917049345 4508834202 109917008648) ∧
    macroLine 109826753464 4505274566 (659945 / 16777216) 109917008649 + 6983 / 256 ≤
      max (4508824852 : ℝ) (wheelRight 210 109917049345 4508834202 109917008649) := by
  norm_num [wheelCrossing, wheelRight, macroLine, wheel210_totient, max_def]

theorem group4095_of_anchors
    (hLeft : 4508824853 ≤ Nat.primeCounting 109916813490)
    (hRight : 4508834203 ≤ Nat.primeCounting 109917049346)
    (hLog : (25422169983305003 / 1000000000000000 : ℝ) ≤ log 109826753464)
    (hLogB : log (109934032317 : ℝ) ≤ 25423146325576002 / 1000000000000000)
    (hLi : li standardOffset (109826753464 : ℝ) ≤ 4505312318) :
    ∀ n : ℕ, 109916813490 ≤ n → n ≤ 109917049345 → RelaxedHighCountBound 1.914 n := by
  have hCleft : 4508824852 ≤ Nat.primeCounting (109916813490 - 1) :=
    strict_prefix_of_leading_count hLeft
  have hCright : 4508834202 ≤ Nat.primeCounting 109917049345 :=
    strict_prefix_of_leading_count (u := 109917049346) (C := 4508834202) hRight
  have hRoot : (331401 : ℝ) ≤ √(109826753464 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  have hK : (37752 : ℝ) * log (109934032317 : ℝ) ≤ highCountDeficit 1.914 109826753464 := by
    have hs := mul_le_mul_of_nonneg_left hLogB (by norm_num : (0 : ℝ) ≤ 37752)
    have hr := mul_le_mul_of_nonneg_left hRoot (by norm_num : (0 : ℝ) ≤ 1.914)
    norm_num [highCountDeficit] at hs ⊢
    linarith only [hs, hr]
  obtain ⟨ht, ht', h0, h1⟩ := group4095_arithmetic
  apply two_sided_group_of_tangent (W := 210) (a := 109826753464) (b := 109934032317)
    (K := 37752) (Cleft := 4508824852) (Cright := 4508834202)
    (s := 659945 / 16777216) (t := 109917008648)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [wheel210_totient])
    hCleft hCright (by norm_num) (by norm_num) hLog hLi (by norm_num)
    (by norm_num [wheel210_totient]) hK ht (by
      convert ht' using 1
      norm_num)
  · have hh : (0 : ℝ) ≤ 6983 / 256 := by norm_num
    refine (le_add_of_nonneg_right hh).trans ?_
    norm_num [clampGroupIndex, max_def, min_def] at h0 ⊢
    exact h0
  · have hh : (0 : ℝ) ≤ 6983 / 256 := by norm_num
    refine (le_add_of_nonneg_right hh).trans ?_
    norm_num [clampGroupIndex, max_def, min_def] at h1 ⊢
    exact h1

end MertensHighSquares

#print axioms MertensHighSquares.right_prime_count_of_wheel
#print axioms MertensHighSquares.wheelRight_at_crossing
#print axioms MertensHighSquares.macroLine_le_two_sided_of_crossing
#print axioms MertensHighSquares.two_sided_group_of_line
#print axioms MertensHighSquares.macroLine_upper_of_tangent
#print axioms MertensHighSquares.two_sided_group_of_tangent
#print axioms MertensHighSquares.group4095_arithmetic
#print axioms MertensHighSquares.group4095_of_anchors
