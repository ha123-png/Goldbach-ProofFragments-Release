import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

open Finset Filter Topology

namespace MertensPaperTransfer

-- An inclusive estimate with the same constant as in Lemma 16 of
-- Bordignon, Johnston and Starichkova gives the strict sum by a left limit.
theorem strict_from_inclusive (M : ℝ) (H : ℕ)
    (h : ∀ x : ℝ, 2 ≤ x → x ≤ (H : ℝ) →
      Real.log (Real.log x) + M ≤
        ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p)
    (n : ℕ) (hn : 3 ≤ n) (hH : n ≤ H) :
    Real.log (Real.log (n : ℝ)) + M ≤
      ∑ p ∈ (range n).filter Nat.Prime, (1 : ℝ) / p := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have h1 : (1 : ℝ) < (k.succ : ℝ) := by
      exact_mod_cast (show 1 < k.succ by omega)
    have hlim : ContinuousAt (fun x : ℝ => Real.log (Real.log x) + M) (k.succ : ℝ) :=
      ((Real.continuousAt_log (Real.log_pos h1).ne').comp
        (Real.continuousAt_log (zero_lt_one.trans h1).ne')).add continuousAt_const
    apply le_of_tendsto (hlim.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (k.succ : ℝ) ≤ 𝓝 (k.succ : ℝ)))
    have hleft : ∀ᶠ x : ℝ in 𝓝[<] (k.succ : ℝ), x < (k.succ : ℝ) :=
      self_mem_nhdsWithin
    have hright : ∀ᶠ x : ℝ in 𝓝[<] (k.succ : ℝ), (k : ℝ) < x :=
      (eventually_gt_nhds (show (k : ℝ) < (k.succ : ℝ) by simp)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hleft, hright] with x hx hxk
    have hx2 := hk.trans hxk.le
    have hfloor : ⌊x⌋₊ = k := (Nat.floor_eq_iff ((by norm_num : (0 : ℝ) ≤ 2).trans hx2)).mpr
      ⟨hxk.le, by simpa only [Nat.cast_succ] using hx⟩
    have hbound := h x hx2 (hx.le.trans (by exact_mod_cast hH))
    simpa only [hfloor] using hbound

end MertensPaperTransfer
