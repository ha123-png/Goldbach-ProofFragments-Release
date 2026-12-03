import BackwardAnchor1914
import LocalCount1952
import RegisteredAnchor1914

namespace MertensDirectionFour

open Finset Real MertensPiPsi MertensHighSquares

private theorem registered_pi : PiRHBound :=
  piBound_from_floor_count (Conjectures.Goldbach.RhSchoenfeldPiAssembly LFunction_ne_zero_of_half_lt_re)

private theorem registered_limit : MertensLimit := by
  have hcst : MertensOneSided.mertensConstant = Mertens.M := MertensLowerTransfer.constant_eq
  unfold MertensLimit
  rw [hcst]
  exact (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'

private theorem registered_tail {n : ℕ} (hl : 10^11 ≤ n) : TailBound n := by
  have h9 : (10 : ℝ)^9 ≤ n := by
    exact_mod_cast ((by decide : (10 : ℕ)^9 ≤ 10^11).trans hl)
  unfold TailBound
  simpa only [MertensOneSided.kernel] using MertensSmoothedMid.smoothedWeightedTail riemannHypothesis h9

theorem high_from_registered_count {n : ℕ} (hl : 10^11 ≤ n) (hr : n ≤ 10^12)
    (hc : RelaxedHighCountBound 1.914 n) : StrictTarget n := by
  have hs : SeedPsiBounds := by
    intro t h₁ h₂
    have h := PsiFinite.GoldbachChebyshev.lowerRange t (by simpa using h₁) (h₂.trans (by norm_num))
    convert h using 1
    norm_num
  exact high_from_count_1914 (fun t => MertensSmoothedMid.smoothedPrimitive t 2)
    (fun _ _ ha hab => MertensSmoothedMid.smoothedPrimitive_interval ha hab (by norm_num))
    (fun _ ht' => MertensSmoothedMid.smoothedPrimitive_abs_le riemannHypothesis ht' (by norm_num))
    hs registered_pi registered_limit n hl hr (registered_tail hl) hc

theorem local_from_registered_count {n : ℕ} (hl : 108570250000 ≤ n) (hr : n ≤ 110889000000)
    (hc : RelaxedHighCountBound 1.9526 n) : StrictTarget n :=
  high_from_count_local (fun t => MertensSmoothedMid.smoothedPrimitive t 2)
    (fun _ _ ha hab => MertensSmoothedMid.smoothedPrimitive_interval ha hab (by norm_num))
    (fun _ ht => MertensSmoothedMid.smoothedPrimitive_abs_le riemannHypothesis ht (by norm_num))
    (local_square_psi_from_lower_range PsiFinite.GoldbachChebyshev.lowerRange) registered_pi
    (fun w h₁ h₂ => (SchoenfeldRH.schoenfeld_small w
      ((by norm_num : (73.2 : ℝ) ≤ 574).trans h₁) (h₂.trans (by norm_num))).le)
    registered_limit le_rfl n hl hr (registered_tail ((by decide : 10^11 ≤ 108570250000).trans hl)) hc

theorem frozen_window_both_sides :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes),
      (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), 110485409077 ≤ x2 → x2 ≤ 110485903070 →
      Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤
        ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro n hl hr
  exact high_from_registered_count ((by decide : 10^11 ≤ 110485409077).trans hl)
    (hr.trans (by decide)) (MertensAnchor1914.extended_count_both_sides hl hr)

end MertensDirectionFour

#print axioms MertensDirectionFour.high_from_registered_count
#print axioms MertensDirectionFour.local_from_registered_count
#print axioms MertensDirectionFour.frozen_window_both_sides
