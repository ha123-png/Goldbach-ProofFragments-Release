# 窗口能量的二阶差分与素数对自相关

设实序列 f 支撑在整数区间 0 到 N。宽度 R 的窗口包含从起点算起的 R 个连续整数；区间外取零。将每个窗口内的系数和平方，再对所有与支撑相交的窗口起点求和，记为 E(R)。对任意 t≥0，Lean 证明了

$$E(t+3)-2E(t+2)+E(t+1)=2\sum_{k=0}^N f(k)f(k+t+2).$$

[WindowLagTransfer.lean](WindowLagTransfer.lean) 对一般有限实序列给出恒等式。每对下标相距 d，出现在 max(0,R−d) 个窗口中；这个三角函数在三种连续窗宽上的二阶差分恰好筛出 d=t+2。

[SecondDifferenceCoordinates.lean](SecondDifferenceCoordinates.lean) 将同一公式写成后向窗口，即以右端点 s 计算 f(s)+⋯+f(s−R+1)，并核对两端截断。以截断的 von Mangoldt 函数取 t=0，`secondDifferenceFrozen` 给出间距 2 的权相关恒等式。公式提供的是精确改写，推出孪生素数的无穷性还需证明相关和的增长下界，并控制素数幂的贡献。

[Lean 公理审计](verification/SecondDifferenceCoordinates.log)覆盖一般后向差分及间距 2 的特化。构建时先编译 Fejér 模块，再依次编译本页的两个 Lean 文件。[Lean 复现说明](../../研究札记/窗口引理的Lean复现.md#lean-复现)
