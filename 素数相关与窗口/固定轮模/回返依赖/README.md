# 回返估计的 Lean 依赖与数学前提

回返估计需要在同一环境中使用两类构造。其一为被截短的有理弧和测试集定义，其二为素数谱在短弧上的误差控制。两条导入链分别经过 **LowSkirtFromShortProgressions** 和 **FrontierGrhMediumZones**。Lean 原加载报错指出 **GoldbachGRHWindow.primeLog** 已被定义，这个名字表示两路都要使用的对数型素数权重。完整限定名的静态比较发现 270 个公开名称同时出现。改单个名字不能解决整组冲突。

建议检查的最小改动是让 **UnconditionalSmallDenominatorTransport** 只经过 **FrontierGrhMediumZones** 取得两边共有的弧、核和残差定义。静态搜索在受影响子图中未发现对另一模块独有声明的显式引用。该改动改变编译对象记录的导入，需要按拓扑顺序重新生成 19 个模块的对象。原图中可达的 175 个非 Mathlib 模块均找到源码，其中 92 组同名副本逐组有相同 SHA‑256。预期的社区模块数由 7 变成 6，仍需实际加载确认。[重编拓扑、受影响模块与摘要](重编拓扑与摘要.json)

解析输入也可单独核对。设 $\chi$ 为任意 Dirichlet 特征，若 $0<\Re s<1$ 且 $L(s,\chi)=0$，GRH 要求 $\Re s=1/2$。固定 **Main** 中的 **LFunction_eq_zero_re** 可直接作为 **Goldbach.GRH** 类型的候选证据。一个探针只检查这条类型对应，另一个同时加载六个预期的公开依赖。两份探针与改导入方案尚未实编。回返次数、测试集的覆盖和带符号预算分别需要证明，类型桥只供给其中的解析前提。[GRH 类型探针](GrhBridgeProbe.lean) · [公共依赖探针](ReplacementCommunityClosureProbe.lean) · [固定 Main](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3f1a969ed660999407c1f2d737be83ab9a5114f7/lean/Main.lean)
