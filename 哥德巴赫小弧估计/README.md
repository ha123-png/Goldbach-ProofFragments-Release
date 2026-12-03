# 六的倍数上的素数谱能量

把每个满足 $n^{1/3}<p\le n$ 的素数看成单位圆上的一个频率，振幅为 $\log p$。相加得到 $F_n(t)=\sum_{n^{1/3}<p\le n}(\log p)e^{2\pi i pt}$。本研究关注一片特定区域里的谱能量 $|F_n(t)|^2$：二倍频余弦平均严格大于 $1/2$，角度避开两组低分母有理弧，谱能量超过 $n(1+\log n)^4$。目标是证明，**对所有充分大的六的倍数，区域内的总能量至多为 $n/2304$**。[精确的积分区域与量词](STATEMENT.md)

**本版可以直接复算四组精确数值检查，使用锁定的 Lean 环境复编依赖齐全的模块，也可以阅读双向归约源码并列出完整编译计划。** 双向归约全链重编仍需五份未随本版分发的历史辅助源码。核验表分别记录发布版抽检和历史证据。[复现步骤与缺项](REPRODUCTION.md)

## 从非负能量到带符号的素数对和

设 $A_n$ 为上面的积分。已在 Lean 证明，可以去掉谱值门槛并扣除一片已控制的有理壳层，得到只由 $n$ 决定的几何域 $U_n$。在该域上展开 $|F_n|^2$ 后，按素数差 $h$ 分组。再减去完整素数对奇异级数所给的模型，得到带符号和 $D_n$。每项由实际素数对与模型的差乘 $U_n$ 的余弦积分，余弦权可以为正也可以为负。

**已证 $A_n=D_n+o(n)$**，误差在两个方向都受控制，无需广义黎曼假设。**仍待证**的是 $D_n$ 的单侧算术上界。一个充分条件是存在与 $n$ 无关的 $\delta>0$，使所有充分大的六的倍数都有 $D_n\le(1/2304-\delta)n$。余量便能吸收 $o(n)$ 项。这个区别也解释了为何逐位移的素数对上筛不足以直接解决问题。[双向比较与充分条件](lean/FrozenGeometricPrimeDeviation.lean) · [几何域](lean/FrozenGeometricTest.lean)

## 可以独立使用的结果

| 结果 | 范围及限制 |
| --- | --- |
| [几何域与完整模型](lean/FrozenGeometricPairModel.lean) | 对充分大的 $n$，$\vert U_n\vert \le n^{-1/10}$。分母截至 $n$ 的非负 Ramanujan 模型在 $U_n$ 上积分为 $o(n)$，对长度 $B\le n+1$ 一致。 |
| [早、晚倍频段的中等谱高](lean/FrozenWideShellFourier.lean) | 对任意 $\varepsilon>0$ 和充分大的 $n$，原积分至多为两个保留原符号的 Fourier 和加 $\varepsilon n$。所需的固定余量仍待证明。 |
| [高导子核的正滞后表达式](lean/TightGuardedSingularSeries.lean) · [长窗口的 Fejér 平均](lean/GuardedLongFejerAverage.lean) | 用真实素数对与完整模型的带符号配对表达剩余量。长窗口估计有显式的窗口长度和步长条件，完整偏差仍需支付模型与零位移修正。 |
| [倍频回返的条件估计](lean/DyadicRemainderUnderGRH.lean) | 在 Dirichlet GRH 的明确假设下，控制接近短周期倍频轨道的高峰子集。 |

想了解证明如何分解积分，可先读[几何去壳与双向归约](notes/从有理弧到素数对偏差.md)。要考察相关和怎样分段、平均与筛除，可读[素数对相关与剩余算术项](notes/局部平均与正位移相关.md)。[数学笔记索引](NOTES.md)注明每条路线的估计对象和适用范围。

## Lean 模块索引

| 内容 | 模块组 |
| --- | --- |
| 指数和、素数对与 Ramanujan 展开 | [公共基础](catalog/指数和与相关和.md) |
| Farey 弧、几何去壳与差频窗口 | [近平方根分母弧](catalog/近根有理弧与素数谱.md) · [有理模型](catalog/有理主模型与宽弧.md) · [差频窗口](catalog/差频窗口.md) |
| 位移与局部平均 | [偶滞后](catalog/局部偶滞后.md) · [Fejér 频带边缘](catalog/Fejér内外壳.md) · [稀疏位移](catalog/稀疏位移.md) · [真实偏差](catalog/真实滞后偏差.md) · [晚二进步长](catalog/二进步长与权函数.md) |
| 分母、字符导子与短窗口 | [跨行相关](catalog/跨分母相关和.md) · [有理格](catalog/有理格与导子.md) · [有理主模型](catalog/主模型与误差项.md) · [短窗均方](catalog/短窗中的素数均方.md) |

## 核验与复现

双向比较的历史编译记录为 Lean 退出码 0，用时 47.1 秒。三条相关声明的公理报告均仅列 `propext`、`Classical.choice` 和 `Quot.sound`。证据表另外列出同名编译产物与只有源码的模块。同名产物只能证明曾生成产物，无法证明对应的源码版本。[复现步骤与缺项](REPRODUCTION.md) · [核验记录](EVIDENCE.tsv) · [源码及散列](SOURCES.tsv) · [导入关系](IMPORTS.tsv)
