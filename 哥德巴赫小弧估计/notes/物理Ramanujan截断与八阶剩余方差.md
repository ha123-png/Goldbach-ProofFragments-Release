# 物理 Ramanujan 截断与八阶剩余方差

令 $I=(\lfloor n^{1/3}\rfloor,n]\cap\mathbb Z$，$f(x)=1_I(x)1_{x\,\mathrm{prime}}\log x$。取 $J=\lfloor n^\delta\rfloor$，$0<\delta\le1/10$，并记
$$
L_J(x)=\sum_{1\le s\le J}\frac{\mu(s)}{\varphi(s)}c_s(x),\qquad
g(x)=1_I(x)L_J(x),\qquad
S_J(h)=\sum_{1\le s\le J}\frac{\mu(s)^2}{\varphi(s)^2}c_s(h).
$$
置 $N(h)=\#(I\cap(I-h))$，$C_{u,v}(h)=\sum_x u(x)v(x+h)$。以下估计对所有整数 $h$ 一致，包括受八阶权支持的全部位移。全部推导为纸面结果。

## 三种比较相关

**两种混合相关。** 写 $c_s(x+h)=\sum_{d\mid s}d\mu(s/d)1_{d\mid x+h}$。在重叠区间内，真实素数 $x>n^{1/3}>J$，所以只有 $\gcd(h,d)=1$ 的类 $-h\bmod d$ 有贡献。替换这些类的实际质量为 $N(h)/\varphi(d)$。这个替换等于把 $c_s(x+h)$ 在模 $s$ 的单位类上平均，因为单位群到模 $d$ 的单位群的约化有等势纤维。由 $c_s(x+h)=\sum_{(a,s)=1}e(a(x+h)/s)$ 和 $c_s(a)=\mu(s)$（当 $(a,s)=1$），平均值为 $\mu(s)c_s(h)/\varphi(s)$。外乘 $\mu(s)/\varphi(s)$ 后的主项恰为 $N(h)S_J(h)$。相反位移给出另一个混合相关，主项相同。

每个模数 $d$ 的两端素数 AP 误差至多乘上
$$
d\sum_{\substack{s\le J,\ d\mid s\\\mu(s)\ne 0}} \frac1{\varphi(s)}
\le \frac{d}{\varphi(d)}\sum_{m\le J/d}\frac{\mu(m)^2}{\varphi(m)}
\ll (1+\log n)^3.
$$
左侧仅有平方自由 $s$，写 $s=dm$ 时 $d,m$ 互素。非空重叠的两个端点均至少为 $\lfloor n^{1/3}\rfloor$，因而每个端点 $x$ 最终满足 $J\le x^{1/3}$ 和 $\log x\gg\log n$。可直接对两个端点分别用 Bombieri–Vinogradov，把误差求和估在 $O_A(n/(\log n)^A)$ 内。该论证只需每个实端点的全模数误差和，因为对固定 $h$ 所有 AP 使用相同的端点。对 $\vartheta$ 和 $\psi$ 的差，使用所有素数幂的总质量 $O(\sqrt n\log n)$，乘上 $J$ 和多对数后仍有幂节省。借助 GRH 的逐 AP 界也可计算同一主项。

**物理模型自相关。** 用既约频率 $r=a/s\bmod1$ 写 $L_J(x)=\sum_r \theta_r e(rx)$，其中 $\theta_r=\mu(s)/\varphi(s)$ 且 $\sum_r|\theta_r|\le J$。在重叠区间乘开，频率 $r+r'$ 为整数恰在 $r'=-r\bmod1$ 时成立。这部分的和为 $N(h)S_J(h)$。每个非共振几何和至多 $O(J^2)$，因为两个分母都至多 $J$。其全部绝对误差至多 $O(J^4)$。

**非零位移可以替换完整级数。** 对 $h\ne0$，Ramanujan 系数的绝对值至多 $\gcd(s,|h|)/\varphi(s)^2$。充分大的 $s>J$ 有 $\varphi(s)^{-2}\le s^{-3/2}\le J^{-1/4}s^{-5/4}$。用 $\gcd(s,|h|)\le\sum_{d\mid |h|,\ d\mid s}d$，再代入 $s=dm$，得
$$
|\mathfrak S(|h|)-S_J(h)|\le J^{-1/4}\zeta(5/4)\sum_{d\mid |h|}d^{-1/4}
\le J^{-1/4}\zeta(5/4)\tau(|h|).
$$
在 $1\le |h|\le n$ 用任意 $\kappa<\delta/4$ 的一致界 $\tau(|h|)\le n^\kappa$ 即得 $o(1)$。

## 八阶权、守卫和平方余项

令 $\nu=k^{-1}\sum_{j=1}^k(\delta_{2^j}+\delta_{-2^j})$，$a=\nu^{*8}$。因为 $\nu$ 非负且偶对称，$a$ 非负且质量为 256。由有限卷积和 Parseval，
$$
\|\nu^{*4}*(f-g)\|_{\ell^2(\mathbb Z)}^2
=\sum_h a(h)\bigl(C_{f,f}(h)-C_{f,g}(h)-C_{g,f}(h)+C_{g,g}(h)\bigr).
$$
三个比较相关的一致误差乘以 256 仍为 $o(n)$。因此在右侧可用 $C_{f,f}(h)-N(h)S_J(h)$。非零位移还可换成完整级数。零位移的 $C_{f,f}(0)\le (\log 4)n\log n$，而 $S_J(0)\ll(1+\log n)^2$。八阶对角的 $a(0)=O(k^{-4})$ 可在纸面这样计数。排序八个指数，在每个至少为 4 的相邻间隙处分块。等于零的表示中，间隙下方带符号部分的绝对值小于间隙上方的最小二幂，却必须是它的倍数，所以间隙两侧各自和为零。每块至少有两项，故至多四块，各块内的相邻指数差只在 $\{0,1,2,3\}$ 中。仅各块起点贡献 $O(k^4)$ 种选择，归一化后给所需的 $a(0)$，零位移总成本于是为 $o(n)$。

为支付物理模型在原几何集合 $U_n$ 上的本身能量，写 $\widehat g(t)=\sum_r\theta_r e(b(t+r))D_B(t+r)$，其中 $b=\min I$、$B=\# I$、$D_B(t)=\sum_{j<B}e(jt)$。平方展开的对角正好是已控制的截断正模型。对 $r\ne s$，两者圆距至少 $J^{-2}$，所以每个 $t$ 有一个 $D_B(t+r),D_B(t+s)$ 至多 $J^2$。由 $\int_0^1|D_B|\le\sqrt B$ 和系数的 $\ell^1$ 质量至多 $J$，整圆平方交叉项的 $L^1$ 费用至多 $2J^4\sqrt B=o(n)$。于是 $\int_{U_n}|\widehat g|^2=o(n)$。这条 $L^1$ 界也支配任意单个 Fourier 系数的改变量，因此可结合正模型已知的差频展开，直接支付模型自相关的次线性误差。[Lean 草稿](../lean/PhysicalRamanujanCircleComparison.lean) · [已编的正模型差频展开](../lean/TruncatedPairModelSpectrum.lean)

任给固定 $\eta>0$，可把几何集合上的真能量界为 $(1+\eta)\int_{U_n}|\widehat f-\widehat g|^2+o(n)$。在 $U_n$ 上 $(2P_k/k)^8\ge1$，所以后一积分至多 $\|\nu^{*4}*(f-g)\|_{\ell^2(\mathbb Z)}^2$。这给出未加守卫八阶权下的一个充分方差目标。该平方和仍需实际算术上界。

## 相关误差的输入

两端同余误差可用低于平方根的 Bombieri–Vinogradov 前缀估计，需同时支付区间端点与素数幂换权。改单个单位类的前缀估计则需显式 GRH。[无条件前缀输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4b7a9c970f9e74661f8690f8da99e9a6ac116bb/lean/Conjectures/TwinPrimes/UnconditionalShort.lean#L7363) · [GRH 逐类输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4b7a9c970f9e74661f8690f8da99e9a6ac116bb/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897)

- 除数权上界可复用 `totient_ratio_le_one_add_natLog` 和 `ramanujanModelWeightMass_le`。正级数截尾可复用 `eventually_divisorCard_le_ambient_rpow` 与现有的系数及 φ⁻² 界。[φ 比例](../lean/OddFactorPrimitiveDensity.lean#L36) · [模型质量](../lean/ModelCompleteRowBudget.lean#L18) · [约数个数](../lean/PrimitiveFiberDensity.lean#L96) · [系数界](../lean/PrimeDifferenceAverageRamanujanTail.lean#L8) · [φ⁻² 界](../lean/PrimeDifferenceRamanujanTail.lean#L204)
- [正模型、半高过滤与核验接口](../lean/FrozenGeometricPairModel.lean) · [八阶权与模型归约](稀疏二进位移归约.md)
