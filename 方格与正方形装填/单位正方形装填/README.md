# 单位正方形装填：三个排除方法的精确反例

考虑边长 4.661 的容器，能否容纳 17 块内部两两不交的单位正方形，其中一块中心到左墙的距离至多 1，且方向为单位向量 (a,b)、满足 |a|+|b|>1.09？对一块单位方砖，|a|+|b| 是它在水平轴或竖直轴上的投影宽度。固定一块这样的靠墙砖后，其余每块还必须与它分离。[精确问题陈述](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de9494864cac4a202080c4114ed904ac2cbfe4f9/lean/Conjectures/Cuts/Cut7e60403524d6032f2d2f9b93.lean#L32)

| 见证 | 可核查的结论 |
| --- | --- |
| [规则重新赋权](wall_rule_obstruction.json) | 一条规则包含若干组点。方砖的严格内部完整覆盖其中任一组，即获得规则的权重。同一规则的任意两组都共享一点，因此内部两两不交的方砖至多有一块获得它的权重。374 个与同一块靠墙砖分离的候选姿态附有整数质量，总和为 1,611,952,965；3,048 条规则中，任一条所命中姿态的总质量至多 100,000,003。故要使每个姿态获得至少 1 单位权重，规则总权重必须超过 16。 |
| [内切圆条件](incircle_obstruction.json) | 17 个姿态都落在容器内并有一块满足靠墙条件。每块方砖避开任何另一块的开内切圆，通过全部 272 次有向检查。按正方形的分离轴检查，仍有 24 对内部相交。 |
| [186 个固定点](combined_probe_obstruction.json) | 17 个姿态中，另 16 块均与固定靠墙砖分离，每个测试点至多落入一块方砖内部。其中 5 块的投影宽度大于 9/8 且避开全部 16 个格点，仍有 19 对方砖内部相交。对这些点赋任意非负权重并逐块加总，均无法凭逐点唯一性排除该算例。 |

三组见证分别给出对应检验的局限。判定能否装入十七块方砖，仍需处理所有方砖的分离条件。下列命令从本目录运行。第一项需要 NumPy 及依赖页中的固定规则源码，另外两项仅用 Python 标准库和本库数据。可选的姿态搜索另需 SciPy。

```powershell
python -B wall_certificate.py --verify wall_rule_obstruction.json --fee-source "<固定规则文件>"
python -B incircle_probe.py --verify incircle_obstruction.json
python -B verify_combined_probes.py
```

固定规则文件需另行下载原始字节，单独克隆本库即可复算后两项。[证书依赖说明](DEPENDENCIES.md)
