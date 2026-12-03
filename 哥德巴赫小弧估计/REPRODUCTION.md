# 复算与编译范围

## 无需 Lean 的精确复算

以下命令从本专题目录运行，使用 Python 3 标准库。

```sh
python -B checks/check_constants.py
python -B checks/check_half_packet_optimum.py
python -B checks/check_near_root_packet_density.py
python -B checks/DyadicHalfHeightEntropy.py
python -B replay.py FrozenGeometricPrimeDeviation
```

四个小脚本分别检查短弧常数、半高事件的指数矩参数、近根频率密度与二进熵界。最后一条命令只读取导入表，列出固定修订的上游模块、未附历史支持源码及完整编译顺序。[复算脚本](checks/) · [导入表](IMPORTS.tsv)

## 复编依赖齐全的模块

准备固定修订的上游 `lean/` 项目。复编使用 Lean `4.36.0` 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，需要已构建脚本列出的上游依赖。下面示例只依赖归档源码与 Mathlib。输出目录应独立于上游项目。[固定上游树](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/a4b7a9c970f9e74661f8690f8da99e9a6ac116bb/lean) · [公开模块索引](UPSTREAM.md)

```sh
python -B replay.py SparsePrimeResidual --project /path/to/goldbach-proofs/lean --output /path/to/build
```

`SparsePrimeResidual` 用 Mathlib 的 `Finset.sum_bij` 将单位剩余类上的和直接改写成单位群上的和。本版的 `RamanujanCoprimeEvaluation` 引用固定上游的 Ramanujan 和声明，只有分母正性与乘除结合方式的适配。复编它需要先构建该上游模块。[单位群换元](lean/SparsePrimeResidual.lean) · [Ramanujan 和适配](lean/RamanujanCoprimeEvaluation.lean)

## 双向归约的历史依赖

公开源码中保留了 `FrozenGeometricPrimeDeviation` 与其向下的独立结果。支持表给出历史缺件的原始 SHA-256。可查阅的上游声明和独立的证明摘录如下。

| 历史模块 | 可审阅材料及复编边界 |
| --- | --- |
| `VaughanTypeIOriginalSections` | 固定上游包含 Vaughan I 型分析。历史模块还固定了内部辅助声明的接口，待验证如何从公开导出声明接通。 |
| `DivisorGrowthOriginalSection` | 固定上游的 `QuarticEqualGapDivisors.card_divisors_le_rpow` 给出所用除数增长界。当前依赖图仍按历史模块接口编排，尚未核验用导出接口替代。 |
| `NearRootNonunitInputs` | [既约 Farey 位移与非单位类 Fourier 界](excerpts/NearRootNonunitInputs.md)保留两个独立声明。历史文件还适配了 von Mangoldt 非互素项的上界。 |
| `ImprovedPacketTail` | 固定上游提供半高压力估计的起点。完整历史接口进一步给出新的衰减率与指数倾斜参数，直接导入上游无法提供这些声明。 |
| `PacketLevelComponents` | [半高事件分量分解](excerpts/PacketLevelComponents.md)保留独立的组合论证。历史文件还依赖重新组织的上游分层引理。 |

`SUPPORT.tsv` 还列出其他目标需要的三份历史辅助源码。若已有相应原件，按 `模块名.lean` 放在同一个目录，编译前脚本会逐一核对当前目标需要的原件散列。缺少原件时，双向比较的历史编译记录仍可对照，但公开发行文件无法复编全链。[支持源码名与散列](SUPPORT.tsv) · [历史与发布版证据](EVIDENCE.tsv)

```sh
python -B replay.py FrozenGeometricPrimeDeviation --project /path/to/goldbach-proofs/lean --output /path/to/build --support-dir /path/to/support
```
