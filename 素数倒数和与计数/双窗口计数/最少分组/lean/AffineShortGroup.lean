import TwoSidedGroup
import ShortPrimeInterval

namespace MertensHighSquares

open Real MertensPiPsi MertensShortPrimeInterval

/-- An affine upper bound on the number of primes in an integer interval. -/
structure ShortPrimeModel where
  rho : ℚ
  error : ℚ
  first : ℕ
  rho_nonneg : 0 ≤ rho
  error_nonneg : 0 ≤ error
  safe : ∀ {n v : ℕ}, first ≤ n → n ≤ v →
    (Nat.primeCounting v : ℝ) - Nat.primeCounting n ≤
      (rho : ℝ) * ((v : ℝ) - n) + (error : ℝ)

def ShortPrimeModel.of_scaled (first D p E : ℕ) (hD : 0 < D)
    (h : ∀ {n v : ℕ}, first ≤ n → n ≤ v →
      D * (Nat.primeCounting v - Nat.primeCounting n) ≤ p * (v - n) + E) :
    ShortPrimeModel where
  rho := (p : ℚ) / D
  error := (E : ℚ) / D
  first := first
  rho_nonneg := by positivity
  error_nonneg := by positivity
  safe := by
    intro n v hn hv
    have hp := Nat.monotone_primeCounting hv
    have hi : (D : ℝ) * (((Nat.primeCounting v - Nat.primeCounting n : ℕ) : ℝ)) ≤
        (p : ℝ) * (((v - n : ℕ) : ℝ)) + E := by exact_mod_cast h hn hv
    rw [Nat.cast_sub hp, Nat.cast_sub hv] at hi
    simp only [Rat.cast_div, Rat.cast_natCast]
    have hd : (0 : ℝ) < D := by exact_mod_cast hD
    calc
      _ ≤ ((p : ℝ) * ((v : ℝ) - n) + E) / D :=
        (le_div_iff₀ hd).mpr (by simpa only [mul_comm (D : ℝ)] using hi)
      _ = _ := by ring

def short153 : ShortPrimeModel :=
  ShortPrimeModel.of_scaled 31 1000 153 384000 (by decide) prime_counting_interval_153

def short158 : ShortPrimeModel :=
  ShortPrimeModel.of_scaled 29 1000 158 192000 (by decide) prime_counting_interval_158

def short164 : ShortPrimeModel :=
  ShortPrimeModel.of_scaled 23 1000 164 96000 (by decide) prime_counting_interval_164

theorem short_model_parameters :
    (short153.rho = 153 / 1000 ∧ short153.error = 384) ∧
    (short158.rho = 158 / 1000 ∧ short158.error = 192) ∧
    (short164.rho = 164 / 1000 ∧ short164.error = 96) := by decide +kernel

noncomputable def intervalRight (model : ShortPrimeModel) (v C : ℕ) (x : ℝ) : ℝ :=
  C - (model.rho : ℝ) * ((v : ℝ) - x) - (model.error : ℝ)

noncomputable def intervalCrossing (model : ShortPrimeModel) (v Cleft Cright : ℕ) : ℝ :=
  v - ((Cright : ℝ) - Cleft - (model.error : ℝ)) / (model.rho : ℝ)

theorem intervalRight_le_primeCounting (model : ShortPrimeModel) {n v C : ℕ}
    (hn : model.first ≤ n) (hvn : n ≤ v) (hC : C ≤ Nat.primeCounting v) :
    intervalRight model v C n ≤ (Nat.primeCounting n : ℝ) := by
  have hs := model.safe hn hvn
  have hCR : (C : ℝ) ≤ Nat.primeCounting v := by exact_mod_cast hC
  unfold intervalRight
  linarith only [hs, hCR]

/-- For a steep upper line the right endpoint is the hardest point. Otherwise
the maximum of the two count lines is checked at adjacent integers. -/
inductive ShortAffineCheck (model : ShortPrimeModel) (a u v Cleft Cright : ℕ)
    (I s : ℝ) : Prop
  | terminal (hsteep : (model.rho : ℝ) ≤ s)
      (test : macroLine a I s v ≤ max (Cleft : ℝ) (intervalRight model v Cright v))
  | crossing (t : ℤ) (hrho : 0 < (model.rho : ℝ)) (hshallow : s ≤ (model.rho : ℝ))
      (below : (t : ℝ) ≤ intervalCrossing model v Cleft Cright)
      (above : intervalCrossing model v Cleft Cright ≤ (t : ℝ) + 1)
      (testLo : let p := (clampGroupIndex u v t : ℝ)
        macroLine a I s p ≤ max (Cleft : ℝ) (intervalRight model v Cright p))
      (testHi : let p := (clampGroupIndex u v (t + 1) : ℝ)
        macroLine a I s p ≤ max (Cleft : ℝ) (intervalRight model v Cright p))

theorem ShortAffineCheck.sound {model : ShortPrimeModel} {a u v Cleft Cright n : ℕ}
    {I s : ℝ} (check : ShortAffineCheck model a u v Cleft Cright I s)
    (hs : 0 ≤ s) (hun : u ≤ n) (hnv : n ≤ v) :
    macroLine a I s n ≤ max (Cleft : ℝ) (intervalRight model v Cright n) := by
  let right := intervalRight model v Cright
  let line := macroLine a I s
  have hright (x y : ℝ) : right y - right x = (model.rho : ℝ) * (y - x) := by
    unfold right intervalRight
    ring
  have hline (x y : ℝ) : line y - line x = s * (y - x) := by
    unfold line macroLine
    ring
  have hvR : (n : ℝ) ≤ v := by exact_mod_cast hnv
  change line n ≤ max (Cleft : ℝ) (right n)
  cases check with
  | terminal hsteep htest =>
    change line v ≤ max (Cleft : ℝ) (right v) at htest
    have ht := hline n v
    have hr := hright n v
    have hnon := mul_nonneg hs (sub_nonneg.mpr hvR)
    have hslope := mul_le_mul_of_nonneg_right hsteep (sub_nonneg.mpr hvR)
    by_cases h : (Cleft : ℝ) ≤ right v
    · have hl : line v ≤ right v := by simpa only [max_eq_right h] using htest
      exact (show line n ≤ right n by linarith only [ht, hr, hslope, hl]).trans (le_max_right ..)
    · have h' : right v ≤ (Cleft : ℝ) := (lt_of_not_ge h).le
      have hl : line v ≤ (Cleft : ℝ) := by simpa only [max_eq_left h'] using htest
      exact (show line n ≤ (Cleft : ℝ) by linarith only [ht, hnon, hl]).trans (le_max_left ..)
  | crossing t hrho hshallow hlo hhi h0 h1 =>
    have he : right (intervalCrossing model v Cleft Cright) = Cleft := by
      unfold right intervalRight intervalCrossing
      field_simp [hrho.ne']
      ring
    have huI : (u : ℤ) ≤ (n : ℤ) := by exact_mod_cast hun
    have hvI : (n : ℤ) ≤ (v : ℤ) := by exact_mod_cast hnv
    by_cases hnt : (n : ℤ) ≤ t
    · let p := clampGroupIndex u v t
      have hnpI : (n : ℤ) ≤ p := le_max_of_le_right (le_min hvI hnt)
      have hptI : p ≤ t := max_le (huI.trans hnt) (min_le_right ..)
      have hnp : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnpI
      have hpt : (p : ℝ) ≤ (t : ℝ) := by exact_mod_cast hptI
      have hr := hright p (intervalCrossing model v Cleft Cright)
      have hnon := mul_nonneg hrho.le (sub_nonneg.mpr (hpt.trans hlo))
      have hl : right p ≤ Cleft := by linarith only [hr, hnon, he]
      change line p ≤ max (Cleft : ℝ) (right p) at h0
      have ht : line p ≤ (Cleft : ℝ) := by simpa only [max_eq_left hl] using h0
      have hg := hline n p
      have hm := mul_nonneg hs (sub_nonneg.mpr hnp)
      exact (show line n ≤ (Cleft : ℝ) by linarith only [ht, hg, hm]).trans (le_max_left ..)
    · let p := clampGroupIndex u v (t + 1)
      have htn : t + 1 ≤ (n : ℤ) := by omega
      have hpnI : p ≤ (n : ℤ) := max_le huI ((min_le_right ..).trans htn)
      have htpI : t + 1 ≤ p := le_max_of_le_right (le_min (htn.trans hvI) le_rfl)
      have hpn : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpnI
      have htp : (t : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast htpI
      have hr := hright (intervalCrossing model v Cleft Cright) p
      have hnon := mul_nonneg hrho.le (sub_nonneg.mpr (hhi.trans htp))
      have hl : (Cleft : ℝ) ≤ right p := by linarith only [hr, hnon, he]
      change line p ≤ max (Cleft : ℝ) (right p) at h1
      have ht : line p ≤ right p := by simpa only [max_eq_right hl] using h1
      have hg := hline p n
      have hr' := hright p n
      have hm := mul_le_mul_of_nonneg_right hshallow (sub_nonneg.mpr hpn)
      exact (show line n ≤ right n by linarith only [ht, hg, hr', hm]).trans (le_max_right ..)

theorem short_group_of_line {model : ShortPrimeModel} {β I s : ℝ}
    {a u v Cleft Cright : ℕ}
    (hu : 2 ≤ u) (hStart : model.first ≤ u) (hs : 0 ≤ s)
    (hLeft : Cleft ≤ Nat.primeCounting (u - 1)) (hRight : Cright ≤ Nat.primeCounting v)
    (hCheck : ShortAffineCheck model a u v Cleft Cright I s)
    (hUpper : ∀ n : ℕ, u ≤ n → n ≤ v →
       li standardOffset n - highCountDeficit β n / log n ≤ macroLine a I s n) :
    ∀ n : ℕ, u ≤ n → n ≤ v → RelaxedHighCountBound β n := by
  intro n hun hnv
  have hleft : (Cleft : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
    exact_mod_cast hLeft.trans (Nat.monotone_primeCounting ((Nat.sub_le u 1).trans hun))
  have hright := intervalRight_le_primeCounting model (hStart.trans hun) hnv hRight
  have hπ := (hUpper n hun hnv).trans ((hCheck.sound hs hun hnv).trans (max_le hleft hright))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hu.trans hun
  have hlog := log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hn2)
  have hd : -(highCountDeficit β n / log n) ≤ discrepancy standardOffset n := by
    unfold discrepancy piCount
    rw [Nat.floor_natCast]
    linarith only [hπ]
  have h := mul_le_mul_of_nonneg_right hd hlog.le
  rw [neg_mul, div_mul_cancel₀ _ hlog.ne'] at h
  exact h

end MertensHighSquares

#print axioms MertensHighSquares.short_model_parameters
#print axioms MertensHighSquares.short153
#print axioms MertensHighSquares.short158
#print axioms MertensHighSquares.short164
#print axioms MertensHighSquares.intervalRight_le_primeCounting
#print axioms MertensHighSquares.ShortAffineCheck.sound
#print axioms MertensHighSquares.short_group_of_line
