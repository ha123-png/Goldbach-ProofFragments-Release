# 网格共线三元组：窗口计数与四格反例

宽度 n 的窗口在整数列上平移，每次覆盖 n 个连续列号。网格外没有点，窗口越过边界时只计实际覆盖的网格列。对端点列 0≤u≤v<n，同时覆盖两列的起点正好是 v+1−n 到 u，所以窗口数为 n−(v−u)。`nonwrap_collinear_weight_eq_window_count` 将这个计数应用于任意选定的共线三元组，将非绕回的端点权重总和写成各窗口内的三元组数之和。[计数证明](NonwrapWindowCount.lean) · [Fejér 窗口工具](../../素数相关与窗口/滑动窗口/README.md)

另一份 Lean 证明考察一个全称上界：若 n×n 网格每列恰有三点，指定权重是否总能压到 (27/16−ε)n²？取 4×4 网格的前三行，计算得加权总和为 64，超过每个 ε>0 对应的候选上界。反例排除的是「每个布局都满足」的断言，寻找满足较小权重的特定布局仍是不同的存在性问题。[四格反例](ThreeRowCounterexample.lean)

留存的两项审计均仅列标准公理。计数文件依赖 Fejér 模块，反例仅导入 Mathlib。[窗口计数](verification/NonwrapWindowCount.log) · [三行反例](verification/ThreeRowCounterexample.log) · [Lean 复现说明](../../研究札记/窗口引理的Lean复现.md#lean-复现)
