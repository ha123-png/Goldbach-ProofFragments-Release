# Mertens 上界的低端轮模延伸

对实数 $x$ 记 $P_\le(x)=\sum_{p\le x}1/p$，$M$ 为 Meissel–Mertens 常数。要比较的显式上界是

$$P_\le(x)\le \log\log x+M+\frac{6836\cdot10^{-9}}{\log x}.$$

对严格截断的整数变量 $n$，使用 $m=n-1$，因为整数素数 $p<n$ 当且仅当 $p\le m$。

## 从已知端点延伸 1,014,000 个整数

取 $m_0=1\,000\,002\,830\,352$，使用上游的端点输入 $\psi(m_0)-m_0\le0.94\sqrt{m_0}$。对 $m_0\le m\le m_0+1\,014\,000$，令 $D=m-m_0$。$\psi(m)-\psi(m_0)$ 是对整数区间 $(m_0,m]$ 的 von Mangoldt 权求和。

该段没有 $2,3,5,7,11,13$ 的正幂，所以每个有非零权的整数都与 $W=2\cdot3\cdot5\cdot7\cdot11\cdot13=30030$ 互素。每个完整的 $W$ 整数块恰有 5,760 个与 $W$ 互素的数，最后不足一块至多还有 5,760 个。每个权重至多是 $\log m<28$。相加得到

$$\psi(m)-m\le 0.94\sqrt{m_0}+
\left(28\frac{5760}{30030}-1\right)D+28\cdot5760.$$

$D$ 的系数为正。使用 $D\le1\,014\,000$ 和 $\sqrt{m_0}<1\,000\,002$ 后，右侧严格小于 $1521602517/275$。这又比 $5.54\cdot10^6$ 小 $1897483/275$，故 $\psi(m)-m<5.54\sqrt m$。应用公开的尾段转移，可把含端点上界延至 $m=1\,000\,003\,844\,352$，即严格截断变量 $n=1\,000\,003\,844\,353$。[锚点输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8c2e12702cb1b2604af215f99ad837bed35c9621/lean/Conjectures/Cuts/Taskeceaf3483a0ccb96f1573838.lean#L1335-L1348) · [尾段转移及其前提](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d46eb1049068272843036ecdab310dded35f28cb/lean/Conjectures/Cuts/Taskc8aeaad38bcfa8fd2f2a1749.lean#L1608-L1614)

与已知 $m\ge10^{13}$ 的高段结果拼接时，仍缺 $1\,000\,003\,844\,353\le m\le9\,999\,999\,999\,999$ 的统一输入。这里用基于轮模的纸面估计延伸低端，数值脚本核对轮模、素数幂和有理常数。[已有高段](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/bc9d3d57e95534ba84fede9e045c8700b59af5b7/lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean#L16025-L16028) · [其他区间证据、零点盒与中段兼容性](../../素数倒数和与计数/README.md)

## 两个解析输入给出的条件转移

1. Büthe 型双侧界 $|x-\psi(x)|\le0.94\sqrt x$，范围 $11<x\le10^{19}$。[第一项的公开陈述](https://github.com/teorth/IEANTN/blob/def116f251d39307d8ebcabf13e02b2c9e50e60d/IEANTN/Nodes/Buthe/v1/Conclusions.lean#L32-L37)
2. 尾段转移。如果 $x\ge10^{12}$、$a\le5.54$ 且 $\psi(x)-x\le a\sqrt x$，则得到本页的 $P_\le(x)$ 上界。[第二项的公开陈述](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d46eb1049068272843036ecdab310dded35f28cb/lean/Conjectures/Cuts/Taskc8aeaad38bcfa8fd2f2a1749.lean#L1608-L1614)

给定整数 $10^{12}<n\le10^{15}$，$m=n-1$ 落在 $[10^{12},10^{15}-1]$。第一项给出 $\psi(m)-m\le0.94\sqrt m$，第二项取 $a=0.94$。最后用 $\sum_{p<n}1/p=P_\le(m)$，得到以 $\log\log(n-1)$ 和 $1/\log(n-1)$ 写出的严格截断上界。

从两个假设到结论的转移原先以 Lean 4.36.0 检查。此处保存数学推导和可复算的有限端点算术；两个解析输入须另行提供。[来源与散列](SOURCES.tsv)

## 有理数复算

在本目录运行下列命令。脚本枚举模 30,030 的既约类，核对六对相邻素数幂，并用 $e>27/10$ 及 $m<(27/10)^{28}$ 验证统一对数界。所有数值比较使用整数或有理数。[复算脚本](check_endpoint.py)

```sh
python -B check_endpoint.py
```
