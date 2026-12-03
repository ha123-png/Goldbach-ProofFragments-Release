# 素数对误差的中心化：Fejér 平均与固定轮模

给素数 $m$ 赋权 $\log m$，给其余整数赋权零，记权重为 $w(m)$。对位移 $h$ 考察 $\sum_{0\le m\le n-h}w(m)w(m+h)$。这个和随 $h$ 出现可预测的同余起伏。例如 $h$ 为奇数时，每对整数中必有一个偶数。要研究超出同余效应的误差，可以减去由局部密度给定的主项。这个步骤称为中心化。

固定轮模 $W$ 是预先选定的若干素数之积。它只记住整除 $W$ 的素数造成的限制。以 $W=6$ 为例，模 6 的既约类是 $1,5$。当 $h\equiv0\pmod6$ 时，两类都可用。当 $h\equiv2\pmod6$ 时，只有从 5 出发的一类可用。用独立密度 $(\varphi(6)/6)^2$ 归一化，两个主项系数分别是 3 和 $3/2$。完整 Ramanujan 截断还纳入所有分母 $q\le R$ 的频率。这两种主项描述不同的同余信息。

## 任意起点的位移均方

使用公开的短位移估计所依赖的 GRH 输入，有统一常数 $C$。对充分大的整数 $n$，每个满足 $H\ge5000$、$4H^2\le n$ 的整数 $H$，以及任意整数中心 $J$，取 $R=\lfloor\sqrt{2H}\rfloor$。以完整 Ramanujan 截断中心化的误差 $E_{n,R}(h)$ 满足
$$
\sum_{\substack{h\ge1\\|h-J|\le H}} E_{n,R}(h)^2
\le Cn^2\sqrt H\log^6 n .
$$
先控制误差绝对值的 Fejér 平均，就可以乘任意单位模的 Fourier 调制，把频率区间移动到 $J$ 附近。该推导把从原点起算的均方控制扩展到任意位移区间。与已有端点平方和直接组合时，得到的上界仍为 $O(n^{1.0825187\ldots}\log^3 n)$，超出线性目标。[推导与估计范围](任意中心窗口与模30.md) · [公开的 Fejér 输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4647eefed2aab6e07bf254495dccaace42255921/lean/Conjectures/Cuts/Taskd324cc3273afb62d2e8801a3.lean#L1582)

## 换一个主项会留下什么

设 $\Delta_h$ 为完整 Ramanujan 截断减去轮模主项的差。对正偶平方自由整数 $W$、整数 $R\ge W$、不整除 $W$ 的奇素数 $\ell$ 且 $2\ell\le R$，只要整数 $T\ge1$ 满足 $T\ge(\ell-1)^2\Delta_0$，就有
$$
\sum_{j=1}^{T-1}\Delta_{2j}^{2}\ge\frac{T}{4(\ell-1)^4}.
$$
分母 $\ell$ 和 $2\ell$ 的两个频率在正偶位移上同时共振。非负 Fejér 核令它们的贡献同号叠加，所以主项之差的平方和至少线性增长。$W=30$ 时取 $\ell=7$，下界为 $T/5184$。$W=210$ 时取 $\ell=11$，下界为 $T/40000$。这解释了为何完整模型的均方上界不能直接用于轮模残差。若目标含有有符号权重 $V_h$，仍需估计 $\sum_h(n+1-h)_+\Delta_h V_h$，该和可能抵消。[一般证明与例子](固定轮模转换障碍-模210推广.md) · [模 30 主项定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/dd27d5bf97f945fab3d4ec699911d4d0742a6a3c/lean/Conjectures/Cuts/Task0b1b6b5438d48e6ec02b6121.lean#L2968)

两段推导均为纸面证明，尚未在 Lean 中形式化。可用 Python 标准库复核四组有限例子。以 $W=30,R=30,T=512$ 为例，精确平方和约为 12.81417，下界为 $8/81$。[复算脚本](verify_wheel_obstruction.py) · [精确输出](wheel_obstruction_checks.json)

    python -B verify_wheel_obstruction.py

## 其他两个界限

若轮模也随目标变化，中国剩余定理仍给出允许剩余类的数量。但两个特定偶数的真实加权表示需要独立下界。取 $W=2p$、$N=W^{12}$ 可产生任意大的合法例子。在这类量词下，即使轮模筛选后有许多可用剩余类，也仍需证明加权和至少为 $N/1000$。[大轮模与双目标下界](大轮模的逐对计数条件.md)

有符号回返估计使用的两套 Lean 定义发生重名。已有检查定位了 270 个声明冲突及 19 个受影响模块。统一定义可使这条证明路线具备重新检查的条件，回返次数、几何覆盖和积分预算仍需数学估计。[回返证明的依赖诊断](回返依赖/README.md)

[SOURCES.tsv](SOURCES.tsv) 记录各文件的来源与 SHA‑256。
