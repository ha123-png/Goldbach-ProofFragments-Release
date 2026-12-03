# ConductorProjection 的独立证明片段

以下为原模块内按行号选出的证明片段。声明沿用原上下文中的记号与前置引理。整份混合来源模块的复编位置见[额外源码清单](../SUPPORT.tsv)。

原文件第 148–159 行。

```lean
theorem gauss_projection_le (n : ℕ) (C : ℝ) {L : ℝ} (hL : 0 < L)
    (U : DirichletCharacter ℂ q → ℂ)
    (hGauss : ∀ χ : DirichletCharacter ℂ q,
      ‖gaussSum χ⁻¹ (ZMod.stdAddChar (N := q))‖ ^ 2 ≤ (χ.conductor : ℝ))
    (hU : ∀ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ) ≤ (q : ℝ) / L ^ 24 →
      ‖U χ‖ ≤ C * Real.sqrt (n : ℝ) * L ^ 10) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q,
      truncate ((q : ℝ) / L ^ 24) U χ * gaussWeight a χ‖ ^ 2) ≤
      (q : ℝ) / L ^ 24 * (C ^ 2 * (n : ℝ) * L ^ 20) := by
  refine (energy_le_of_weighted_energy gaussWeight (fun f => gauss_energy_le f hGauss) U
    (by positivity) hU).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul]
```
