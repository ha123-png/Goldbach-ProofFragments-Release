# 探针计数与扰动 Lean 核验

Lean 4.36.0 Windows 发布版，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 锁定修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。单线程实编退出码为 0，耗时 9.69 秒。

- `SquareProbeBudget.card_mul_le_total_weight` 对任意有限方砖集合和有限探针集合，若权重为自然数、每个探针最多落入一块方砖的严格内部，且每块的内部探针权重至少为 `D`，则 `方砖数 × D ≤ 总探针权重`。证明交换有限求和并逐点使用唯一性。[计数引理](SquareProbeBudget.lean#L16)
- `SquareProbeBudget.inside_of_perturbation` 分别控制中心误差 `δ` 和方向分量误差 `η`，以两条基准投影各自的严格余量证明探针落入整个扰动邻域内每个方砖的严格内部。`Inside` 的两个严格式分别要求测试点沿两条边方向到中心的投影绝对值严格小于 1/2。[扰动引理](SquareProbeBudget.lean#L98) · [公开入内定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a27f633f35d8f70d19ef83b91666410268d0b6d9/lean/Conjectures/Cuts/Taskcd246ba7422a3ce20e0bae50.lean#L7-L9)

两个定理的 `#print axioms` 均给出 `propext`、`Classical.choice`、`Quot.sound`。此编译记录覆盖两个通用引理。探针数据与具体邻域的覆盖由相应的算术核验器检查。

下列命令在配置相同 Mathlib 修订的 Lean 项目中检查源码。把路径替换为当前文件所在目录。

```powershell
lake env lean -R '<证明文件所在目录>' '<证明文件所在目录>/SquareProbeBudget.lean'
```

SHA-256

- `SquareProbeBudget.lean` `a3351780ca86bfe9b7cfe6ac8520478b37ba021beced29ae4209815f32d0dab2`
- `SquareProbeBudget.olean` `c0778f41e29f44909d2dcd0d76ba62dc7505a2f692e7997035d7e73276172e7c`
