# 三行模板的任意边长反例

问题是指定的共线权重是否对每个三点列布局都有统一上界。在边长为自然数 `n ≥ 4` 的方格中选择前三行，每列恰有三个点。`rows_violate_bound` 证明，对每个 `ε ≥ 0`，按三种横移方式计算的共线权重总和严格大于 `(27/16 − ε)n²`。`arbitrarily_large_violations` 将反例推广到任意给定边长下限之后。

`adjacent_triples_lower_bound` 仅计入三行中相邻的水平三点组，得到权重下界 `3n(n−2)`，足以覆盖 `n ≥ 5`。`four_grid_weight` 在 Lean 内核中计算出 `n = 4` 时的权重是 64，与四格实例一致。每行有 n−2 个由三个相邻点组成的水平三元组，每组在三项权重中共贡献 n。该构造反驳对所有布局的统一上界，仍容许存在权重较小的其他布局。

[Lean 源码](ThreeRowTemplates.lean) · [Lean 核验记录](核验回执.txt) · [四格实例](../ThreeRowCounterexample.lean)

源码在 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下实编通过，耗时 8.35 秒。输出列出 `propext`、`Classical.choice` 和 `Quot.sound`。先按[Lean 复现说明](../../../研究札记/窗口引理的Lean复现.md#lean-复现)配置固定版本的 Mathlib；在该项目目录运行 `lake env lean -R <本专题目录> <本专题目录>/ThreeRowTemplates.lean`。
