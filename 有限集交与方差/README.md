# 有限集合的交集大小与方差

固定一个集合 $A$，从非空有限集合族 $Y$ 中等概率选出一个 $B$。关心的随机变量是交集大小 $X=\lvert A\cap B\rvert$。如果所有交集大小都落在两个相邻整数 $a,a+1$ 上，令 $p$ 为取到 $a+1$ 的比例，就有 $\operatorname{Var}(X)=p(1-p)\le 1/4$。

形式证明把这个观察写成有限集合上的方差引理 `AdjacentVariance`。另一个引理 `SpectralDetection` 用它检出更大的波动。设底集大小 $n\ge4$，若每个 $A$ 的方差至少为 $\lambda\lvert A\rvert(n-\lvert A\rvert)/n$ 且 $\lambda>n/[8(n-2)]$，那么对每个 $2\le\lvert A\rvert\le n-2$ 和任意两个相邻整数，至少有一个 $B\in Y$ 的交集大小落在这两个整数之外。具体应用还需另证所给的方差下界。[Lean 源码](LogRankTransfer.lean) · [窗口与方差的核验记录](../研究札记/窗口与方差核验记录.json)

## 证明的来源和增量

相邻值方差界和谱检测的原问题都有公开证明。这里的增量是直接在有限集合族上展开中心化平方和。固定集合 $A$ 后，把 $B\mapsto |A\cap B|$ 当作一个函数，无须给集合族排序，也无须引入傅里叶窗口的下标。源码先证明取样本均值能使平方偏差和最小，再把这一计算用于交集变量。文件只导入 Mathlib，本次发布在 Lean 4.36.0 重新编译通过。[本仓库的有限集实现](LogRankTransfer.lean) · [原方差结果](https://github.com/CGandGameEngineLearner/log-rank-spectral-hls/blob/20a856deb2a227f68f88f9e68193937e032ea11e/formal/AffineSectionLogRank/Variance.lean) · [原谱检测结果](https://github.com/CGandGameEngineLearner/log-rank-spectral-hls/blob/20a856deb2a227f68f88f9e68193937e032ea11e/formal/AffineSectionLogRank/DeterministicSpectralSparseHLS.lean)
