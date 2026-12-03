namespace MertensFrozenAssembly

open Finset MertensHighSquares

theorem strict_first_count_window {n : ℕ} (hl : 110485487615 ≤ n)
    (hr : n ≤ 110485808710) : StrictTarget n :=
  MertensFirstAnchor.extended_strict_window
    (fun t => MertensSmoothedMid.smoothedPrimitive t 2)
    (fun _ _ ha hab => MertensSmoothedMid.smoothedPrimitive_interval ha hab (by norm_num))
    (fun _ ht => MertensSmoothedMid.smoothedPrimitive_abs_le riemannHypothesis ht (by norm_num))
    seedFromRegistered piFromRegistered limitFromRegistered hl hr
    (tailFromRegistered n ((by decide : 10 ^ 10 < 110485487615).trans_le hl))

theorem frozen_first_count_window :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes),
      (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), 110485487615 ≤ x2 → x2 ≤ 110485808710 →
      Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤
        ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro n hl hr
  exact strict_first_count_window hl hr

end MertensFrozenAssembly
