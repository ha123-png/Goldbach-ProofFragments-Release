import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch.RationalModel

noncomputable def widerWindow (n Q : ℕ) : ℕ :=
  ⌈(Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ)⌉₊

noncomputable def widerRadius (n Q : ℕ) : ℝ :=
  1 / (6 * (widerWindow n Q : ℝ))

private theorem eventually_log_power_le_rpow (C : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ s := by
  have hlim : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hscaled := hlim.const_mul C
  simp only [mul_zero] at hscaled
  filter_upwards [hscaled.eventually_lt_const zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_pos := Real.rpow_pos_of_pos hnpos s
  have hratio : (C * (Real.log (n : ℝ)) ^ k) / (n : ℝ) ^ s < 1 := by
    simpa only [mul_div_assoc] using hn
  exact ((div_lt_one hpow_pos).1 hratio).le

/-- Parameters for `BeaumontSmallModuliPolylog.totalError_small`, with
`J = 2*K`, `A = 3*K+6`, and a window of size `Q² n^(4/9)`. -/
theorem eventually_beaumont_wider_window (K : ℕ) (C : ℝ) (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ (Real.log (n : ℝ)) ^ K →
      let h := widerWindow n Q
      let δ := widerRadius n Q
      let L := Real.log (n : ℝ)
      2 ≤ n ∧ 0 < h ∧ h ≤ n ∧ Q ≤ n ∧ T ≤ 2 * h ∧
        (n : ℝ) ≤ (2 * (h : ℝ)) ^ 3 ∧
        (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ) ≤ (h : ℝ) ∧
        (Q : ℝ) ≤ (Real.log (2 * (h : ℝ))) ^ (2 * K) ∧
        0 ≤ δ ∧ 6 * (h : ℝ) * δ ≤ 1 ∧ 16 ≤ L ∧
        480 * (Q : ℝ) ^ 3 * (h : ℝ) * L ^ 6 ≤ (n : ℝ) ∧
        96 * (C * 3 ^ (3 * K + 6)) * (Q : ℝ) ^ 3 * L ^ 5 ≤ L ^ (3 * K + 6) ∧
        36 * (Q : ℝ) ^ 2 * L ^ 6 ≤ (h : ℝ) ^ 2 ∧
        (h : ℝ) ≤ 2 * ((Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ)) ∧
        1 / (12 * (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ)) ≤ δ := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually_ge_atTop 16,
    hlog.eventually_ge_atTop (96 * (C * 3 ^ (3 * K + 6))),
    eventually_log_power_le_rpow (T : ℝ) 0 (by norm_num : 0 < (4 / 9 : ℝ)),
    eventually_log_power_le_rpow 960 (5 * K + 6) (by norm_num : 0 < (5 / 9 : ℝ)),
    eventually_log_power_le_rpow 6 (K + 3) (by norm_num : 0 < (4 / 9 : ℝ))]
    with n hn hL hC hT hEndpoint hDiagonal
  intro Q hQ hQlog
  let L := Real.log (n : ℝ)
  let g := (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ)
  let h := widerWindow n Q
  let δ := widerRadius n Q
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hg0 : 1 ≤ g := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1)
      (Real.one_le_rpow hn1 (by norm_num))
  have hlo : g ≤ (h : ℝ) := Nat.le_ceil g
  have hceil : (h : ℝ) < g + 1 := Nat.ceil_lt_add_one (by linarith)
  have hhi : (h : ℝ) ≤ 2 * g := by linarith
  have hrp : (n : ℝ) ^ (4 / 9 : ℝ) ≤ g := by
    dsimp only [g]
    calc
      _ = 1 * (n : ℝ) ^ (4 / 9 : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hQ1) (by positivity)
  have hhpos : 0 < (h : ℝ) := by linarith
  have hh : 0 < h := by exact_mod_cast hhpos
  have hQh : Q ≤ h := by
    apply_mod_cast
    calc
      (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith only [hQ1, sq_nonneg ((Q : ℝ) - 1)]
      _ ≤ g := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn1 (by norm_num))
      _ ≤ _ := hlo
  have hTh : T ≤ 2 * h := by
    have ht : (T : ℝ) ≤ (n : ℝ) ^ (4 / 9 : ℝ) := by simpa using hT
    have hth : T ≤ h := by exact_mod_cast ht.trans (hrp.trans hlo)
    omega
  have hEndpoint' : 960 * L ^ (5 * K + 6) * (n : ℝ) ^ (4 / 9 : ℝ) ≤ (n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hEndpoint (Real.rpow_nonneg hnpos.le (4 / 9 : ℝ))
    rwa [← Real.rpow_add hnpos, show (5 / 9 : ℝ) + 4 / 9 = 1 by norm_num, Real.rpow_one] at hm
  have hEndpointBound : 480 * (Q : ℝ) ^ 3 * (h : ℝ) * L ^ 6 ≤ (n : ℝ) := by
    calc
      _ ≤ 480 * (Q : ℝ) ^ 3 * (2 * g) * L ^ 6 := by gcongr
      _ = 960 * ((Q : ℝ) ^ 5 * L ^ 6) * (n : ℝ) ^ (4 / 9 : ℝ) := by dsimp only [g]; ring
      _ ≤ 960 * ((L ^ K) ^ 5 * L ^ 6) * (n : ℝ) ^ (4 / 9 : ℝ) := by gcongr
      _ = 960 * L ^ (5 * K + 6) * (n : ℝ) ^ (4 / 9 : ℝ) := by
        rw [pow_add, Nat.mul_comm 5 K, pow_mul]
      _ ≤ _ := hEndpoint'
  have hhn : h ≤ n := by
    apply_mod_cast
    calc
      (h : ℝ) = 1 * (h : ℝ) * 1 := by ring
      _ ≤ 480 * (Q : ℝ) ^ 3 * (h : ℝ) * L ^ 6 := by
        have hQpow := one_le_pow₀ hQ1 (n := 3)
        have hLp := one_le_pow₀ hL1 (n := 6)
        gcongr
        linarith
      _ ≤ _ := hEndpointBound
  have hcube : (n : ℝ) ≤ (2 * (h : ℝ)) ^ 3 := by
    have hsmall : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (h : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 3 : ℝ) ≤ 4 / 9)).trans (hrp.trans hlo)
    have he : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
      simpa only [one_div, Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow hnpos.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [← he]
    exact pow_le_pow_left₀ (by positivity) (hsmall.trans (by linarith)) 3
  have hTwoh : (h : ℝ) ≤ 2 * (h : ℝ) := by linarith
  have hlogh := Real.log_le_log (Real.rpow_pos_of_pos hnpos (4 / 9 : ℝ)) (hrp.trans (hlo.trans hTwoh))
  rw [Real.log_rpow hnpos] at hlogh
  have hloghSq : L ≤ (Real.log (2 * (h : ℝ))) ^ 2 := by
    calc
      L ≤ ((4 / 9 : ℝ) * L) ^ 2 := by
        have hm : (16 : ℝ) * L ≤ L * L := by
          exact mul_le_mul_of_nonneg_right hL hL0
        nlinarith only [hm, hL0]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlogh 2
  have hlogCondition : (Q : ℝ) ≤ (Real.log (2 * (h : ℝ))) ^ (2 * K) := by
    rw [pow_mul]
    exact hQlog.trans (pow_le_pow_left₀ hL0 hloghSq K)
  have hBulk : 96 * (C * 3 ^ (3 * K + 6)) * (Q : ℝ) ^ 3 * L ^ 5 ≤ L ^ (3 * K + 6) := by
    calc
      _ ≤ L * (Q : ℝ) ^ 3 * L ^ 5 := by gcongr
      _ ≤ L * (L ^ K) ^ 3 * L ^ 5 := by gcongr
      _ = L ^ (3 * K + 6) := by
        rw [pow_add, Nat.mul_comm 3 K, pow_mul]
        ring
  have hDiagBound : 36 * (Q : ℝ) ^ 2 * L ^ 6 ≤ (h : ℝ) ^ 2 := by
    have hbase : 6 * (Q : ℝ) * L ^ 3 ≤ (h : ℝ) := by
      calc
        _ ≤ 6 * L ^ K * L ^ 3 := by gcongr
        _ = 6 * L ^ (K + 3) := by rw [pow_add]; ring
        _ ≤ (n : ℝ) ^ (4 / 9 : ℝ) := hDiagonal
        _ ≤ _ := hrp.trans hlo
    calc
      _ = (6 * (Q : ℝ) * L ^ 3) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase 2
  have hδpos : 0 < δ := by dsimp only [δ, widerRadius, h]; positivity
  have hδwidth : 6 * (h : ℝ) * δ ≤ 1 := by
    change 6 * (h : ℝ) * (1 / (6 * (h : ℝ))) ≤ 1
    field_simp
    exact le_rfl
  have hδlo : 1 / (12 * (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ)) ≤ δ := by
    change 1 / (12 * (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ)) ≤ 1 / (6 * (h : ℝ))
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ 6 * (2 * g) := mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ = _ := by dsimp only [g]; ring
  exact ⟨hn, hh, hhn, hQh.trans hhn, hTh, hcube, hlo, hlogCondition, hδpos.le, hδwidth,
    hL, hEndpointBound, hBulk, hDiagBound, hhi, hδlo⟩

/-- The wide common-radius estimate supplied by the Beaumont total-error input.
The abstract formulation permits checking the choice of window separately. -/
theorem eventually_beaumont_wider_error (K : ℕ) (totalError : ℕ → ℕ → ℝ → ℝ)
    (hmonotone : ∀ (n Q : ℕ) {r δ : ℝ}, 0 ≤ r → r ≤ δ →
      totalError n Q r ≤ totalError n Q δ)
    (hinput : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n Q h : ℕ, ∀ δ : ℝ,
      2 ≤ n → 0 < h → h ≤ n → Q ≤ n → T ≤ 2 * h →
      (n : ℝ) ≤ (2 * (h : ℝ)) ^ 3 →
      (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ) ≤ (h : ℝ) →
      (Q : ℝ) ≤ (Real.log (2 * (h : ℝ))) ^ (2 * K) →
      0 ≤ δ → 6 * (h : ℝ) * δ ≤ 1 → 16 ≤ Real.log (n : ℝ) →
      480 * (Q : ℝ) ^ 3 * (h : ℝ) * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) →
      96 * (C * 3 ^ (3 * K + 6)) * (Q : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 5 ≤
        (Real.log (n : ℝ)) ^ (3 * K + 6) →
      36 * (Q : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 6 ≤ (h : ℝ) ^ 2 →
      totalError n Q δ ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ (Real.log (n : ℝ)) ^ K →
      totalError n Q (1 / (12 * (Q : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ))) ≤
        (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C, _, T, hinput⟩ := hinput
  filter_upwards [eventually_beaumont_wider_window K C T] with n hwindow
  intro Q hQ hQlog
  obtain ⟨hn, hh, hhn, hQn, hTh, hcube, hscale, hlog, hδ, hδwidth, hlog16,
    hendpoint, hbulk, hdiag, _, hδlo⟩ := hwindow Q hQ hQlog
  exact (hmonotone n Q (by positivity) hδlo).trans
    (hinput n Q (widerWindow n Q) (widerRadius n Q) hn hh hhn hQn hTh hcube hscale
      hlog hδ hδwidth hlog16 hendpoint hbulk hdiag)

end Goldbach.PrivateResearch.RationalModel

#print axioms Goldbach.PrivateResearch.RationalModel.eventually_beaumont_wider_window
#print axioms Goldbach.PrivateResearch.RationalModel.eventually_beaumont_wider_error
