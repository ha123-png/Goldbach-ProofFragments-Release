# 对数积分的 9,432 个仿射上界

把素数计数接到倒数和下界之前，需要与解析门槛比较。这里把几何网格划成 9,432 个宏块，每个宏块使用一个有向取整的截距和斜率，一共覆盖 9,657,715 个细格。系数的数值检查分到 19 个 Lean 模块，原记录累计 603.588 秒。[数值核验摘要](核验摘要.json)

**high_certified_macro_upper128** 识别宏块使用的整数系数。**high_range_of_certified_macros** 假定每个细格的数学残差超过对应仿射值，便推出整个高段的计数结论。若一个整数经核对与真实残差同余，并通过逐格比较，**count_certificates_from_residual_word** 将这两个条件接成 **CountCertificates**。这些定理把解析门槛与原始筛行的正确性分开。[仿射编码](lean/GridLiMacro.lean) · [高段归约](lean/GridLiMacroIntegration.lean) · [残差与计数接口](lean/GridCountAssembly.lean)

## 用仿射下界代替每个通道的全表

另一种比较将已有 26 路差分分成 1,200 个面板，每路在每个面板提供一条仿射下界。原生计算逐点检查各路有向舍入后的总和，最小余量为 105 个双倍计数单位。在 Lean 中比较每个 Li 小区间的两端，并计入各路取整损失，可证明至少 90 的安全余量。**certified_stage_spare** 的前提明确要求 **StageChannelEstimates** 和 **StageResidualDecomposition**。因此已有核验检查了系数及比较，真实筛行产生的每路计数仍是待绑定的数学输入。[面板比较](lean/GridStageEnvelope.lean) · [已有检查的 Lean 装配](lean/GridStageEnvelopeChecks.lean)

## 重建对数积分表

生成器读取此专题已附的有向取整工具，产生按页的 Lean 整数证书。以下命令将输出放到单独目录，先生成一个宏块，然后生成全量。表的 Lean 定义依赖 **GridLiEnvelope**、**GridLiAffine**、**GlobalGridRealEdges** 与 **GridStaticRange** 等数学模块。较大的整数表可以按生成命令重建。面板比较源码展示条件接口，面板数据及真实筛行应取自相应 26 路独立计数重放。

    python -B make_grid_li_macros.py 1 --split pilot
    python -B make_grid_li_macros.py 9432 --split full --pages-per-module 4

[表生成器](make_grid_li_macros.py) · [有向积分工具](../../精确素数计数/复算/wheel/grid_li_probe.py)
