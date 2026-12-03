import LocalPowerBarrier
import LocalSquareTail
import StrictPrefixGroup

namespace MertensHighSquares

open Real MertensPiPsi

theorem high_from_count_local (F : ℝ → ℝ) (hp : PrimitiveIdentity F) (hb : PrimitiveBound F)
    (hpsi : LocalSquarePsiBounds) (hpi : PiRHBound)
    (hSchoenfeld : ∀ w : ℝ, 574 ≤ w → w ≤ 10000 →
      |Chebyshev.psi w - w| ≤ √w * (log w)^2 / (8 * Real.pi))
    (hlim : MertensLimit) {β : ℝ} (hβ : β ≤ 1.9526)
    (n : ℕ) (hn : 108570250000 ≤ n) (hn' : n ≤ 110889000000)
    (ht : TailBound n) (hc : RelaxedHighCountBound β n) : StrictTarget n := by
  have hseed : SeedPsiBounds := fun t ht ht' => hpsi t ht (ht'.trans (by norm_num))
  have hl : (108000000000 : ℝ) ≤ n := by
    exact_mod_cast (show (108000000000 : ℕ) ≤ n from (by norm_num : 108000000000 ≤ 108570250000).trans hn)
  have hu : (n : ℝ) ≤ 113000000000 := by
    exact_mod_cast (show n ≤ (113000000000 : ℕ) from hn'.trans (by norm_num))
  have hlog : 0 < log (n : ℝ) := log_pos ((by norm_num : (1 : ℝ) < 108000000000).trans_le hl)
  have hAdjust := adjusted_log_barrier_local F hp hb hseed hl hu
  have hPower := powers_lower_101085_local hseed hl hu
  have hTheta : Chebyshev.theta n - n = discrepancy standardOffset n * log n -
      adjusted standardOffset n * log n := by
    unfold adjusted
    field_simp [hlog.ne']
    ring
  have hcost := mul_le_mul_of_nonneg_right hβ (sqrt_nonneg (n : ℝ))
  have hDeficit : (n : ℝ) - Chebyshev.psi n ≤ 2964e-9*n + 0.864*√(n : ℝ) - 28 := by
    unfold RelaxedHighCountBound at hc
    linarith only [hAdjust, hPower, hTheta, hcost, hc]
  have hslo : (329500 : ℕ)^2 ≤ n := by
    norm_num
    exact hn
  have hshi : n ≤ (333000 : ℕ)^2 := by
    norm_num
    exact hn'
  exact MertensOneSided.strict_lower_of_psi_lower n (by omega) squareCut _ _
    hDeficit (high_budget_local_split hslo hshi hpsi hpi hSchoenfeld le_rfl) hlim ht

theorem strict_group_local (F : ℝ → ℝ) (hp : PrimitiveIdentity F) (hb : PrimitiveBound F)
    (hpsi : LocalSquarePsiBounds) (hpi : PiRHBound)
    (hSchoenfeld : ∀ w : ℝ, 574 ≤ w → w ≤ 10000 →
      |Chebyshev.psi w - w| ≤ √w * (log w)^2 / (8 * Real.pi))
    (hlim : MertensLimit) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1.9526)
    {u v C K : ℕ} (hu : 108570250000 ≤ u) (hv : v ≤ 110889000000)
    (hCount : C ≤ Nat.primeCounting (u - 1))
    (hK : (K : ℝ) * log v ≤ highCountDeficit β u)
    (hLi : li standardOffset v ≤ (C : ℝ) + (K : ℝ))
    (ht : ∀ n : ℕ, u ≤ n → n ≤ v → TailBound n)
    (n : ℕ) (hn : u ≤ n) (hn' : n ≤ v) : StrictTarget n := by
  have hc := strict_prefix_group_of_endpoints ((by norm_num : (2 : ℕ) ≤ 108570250000).trans hu)
    hβ0 hCount hK hLi n hn hn'
  exact high_from_count_local F hp hb hpsi hpi hSchoenfeld hlim hβ n (hu.trans hn) (hn'.trans hv)
    (ht n hn hn') hc

end MertensHighSquares
