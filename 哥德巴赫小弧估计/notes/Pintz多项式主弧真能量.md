# Pintz 多项式主弧上的指定真二次能量

记 $F_n(t)=\sum_{n^{1/3}<p\le n}\log p\,e(pt)$、$L=1+\log n$、$m=\lfloor\tfrac12\log_2 n\rfloor$，以及指定短主弧参数 $P_f=\lfloor\log_2(n+2)\rfloor^4$。给定固定 $c_f>0$，设 $G$ 是满足 $P_m(t)>m/2-2$ 且不进入任一 $s\le P_f$ 的既约有理中心半宽 $c_fP_f/(sn)$ 的集合。设 $R\le n^{4/9-\eta}$，其中 $\eta>0$ 固定，且这里的 $R$ 是 Pintz 多项式分母阈值。写

$$
 \mathfrak M(R)=\bigcup_{q\le R}\bigcup_{a\in U_q}
 \left|t-a/q\right|\le \frac{R}{qn}\quad\text{（在圆周上）}.
$$

下面的纸面推导给出无条件结论

$$
\int_{G\cap\mathfrak M(R)}|F_n(t)|^2dt=o(n).
\tag{1}
$$

取 $R$ 的多对数下界为 Pintz 所需的固定 $L^C$ 即可。更小的 $R$ 由包含关系支付。由于 $2R^2<n$，这里的既约弧互不相交。结论覆盖低分母、全部高度和任意固定的指定有理弧核心缩放。代价不依赖于大弧分解对目标位移是 Goldbach 和式还是素数差式。

## 输入与目标谱的前缀的换权

取 $X_1=n^{1-\varepsilon_0}$ 使 $X_1>R$。这样 $p>X_1$ 可在每个 $q\le R$ 内作单位群展开，补回 $n^{1/3}<p\le X_1$ 的整圆平方费用为 $O(n^{1-\varepsilon_0}L)$。展开使用一次 $1/\varphi(q)$。原文 (6.2) 的内层额外因子与 (8.5) 的扭和归一化不合。

以下用到三个输入。在半宽 $R/(qn)$ 的对称主弧，Pintz (8.25) 给除去近线零及主极点后的平方积分 $\ll_\eta L^8 n^{1-b/41}$；(9.5)–(9.12) 给原始角色零带的 **$L^2$ 范数** $W_2$ 的和
$$
\sum_{r\le R}\sum_{\chi\bmod r}^{*}W_2(\chi)
\ll_\eta\sqrt n\big(e^{-cH}+n^{-c'}L^C\big).
\tag{2}
$$
实部距 1 至多 $H/L$ 的剩余零族用 Jutila 的合计 $O_\eta(e^{CH})$ 条预算。后文分别处理这些预算、广义异常零与主极点。[Pintz (8.25)、(9.5)–(9.12) 与 Lemma 4.18](https://arxiv.org/pdf/1804.05561)

### (H) 的一致性与不需要选择 (R)

式 (9.12) 的推导允许 $0\le H/L\le b$，不依赖 §10 中把 $H$ 固定后才可以使用的有限组漏空 $R$ 选择。具体地，(9.5) 的离散化误差由 (9.6) 用**整个** $\delta\le b$ 零族付 $O(L^C n^{1/3})$，与 $H$ 无关。(9.7)–(9.9) 的每零权为 $a_\rho\le\min(1,R/(R_0|\rho|))$，其估计只用 $\delta\le b<1/4$。在 (9.10)–(9.12) 的导子实际壳及零点高度分层中，$b,\eta,\varepsilon$ 全在 $H$ 之前固定。应用 log-free density 后，唯一的 $H$ 依赖是 Stieltjes 分部求和的下端。上端给固定幂节省，积分由

$$
 L\int_{H/L}^b n^{-c u}\,du\le c^{-1}e^{-cH}
$$

控制，高度层的几何和统一收敛。这核对 (2) 对 $H=A\log L$ 仍有效。此时异常零数只是固定对数幂，$b$ 和 (8.25) 不变。§10 的特殊 $R$ 用于逐目标位移的展开及综合主项，而 (8.25) 和 (9.12) 的固定正指数余量只要求 $R\le n^{4/9-\eta}$。[Pintz I，式 (9.5)–(9.12) 与 §10](https://arxiv.org/pdf/1804.05561#page=31)

### 将 (W_2) 输运到真实分母行

输入角色由原始 $\chi^*\bmod r$ 诱导到 $q=rk$。单位群 Parseval、$|\tau_q(\chi)|\le\sqrt r$ 给

$$
\sum_{q\le R}\sum_{a\in U_q}\int_{|\beta|\le R/(qn)}|S_2(a/q+\beta)|^2d\beta
\le \sum_{r,\chi^*}\frac r{\varphi(r)}\sum_{k\le R/r}\frac1{\varphi(k)}W_2(\chi^*)^2.
\tag{3}
$$

这里实际 $\beta$ 半宽只向上扩到该原始角色的 $R/(rn)$，并且广义分母的权为一次 $1/\varphi(q)$。$\sum_{k\le X}1/\varphi(k)\ll\log(2X)$，所以 (3) 至多 $O(L^2(\sum W_2)^2)$。取 $H=A\log L$，固定 $A$ 充分大可给任意指定的固定对数节省。若只要求单个固定倍数的分母壳，则内层 $\sum_{k\asymp Y}1/\varphi(k)=O(1)$。即使在这条路采用固定大 $H$ 的形式，仍需保留 $r/\varphi(r)$ 的最坏缓慢增长，或者再把 $H$ 设成一个适当对数函数。本推导为整族统一采用后一种处理。

## 广义异常零在低分母与大奇因子上

将全局异常零数记为 $K=O(L^{C_A})$。每条零分量的 $T_\rho(\beta)=\sum_{X_1<x\le n}x^{\rho-1}e(\beta x)$ 在整圆平方积分至多 $n$，因为 $\Re\rho\le1$。对固定 $q,\beta$，其 Gauss 系数乘 $\chi(a)$ 在所有单位分子上的绝对值恒定。若半高格点归一化比例至多 $\theta$，逐点 Cauchy 和 (3) 的相同权重给异常项在这一类弧上的总所选能量

$$
 O(nL^2 K^2\theta).
\tag{4}
$$

固定 $q$ 里同一角色的多个零也按零编号合并。

写 $q=2^v d$，$d$ 奇。选固定 $D$ 充分大，依赖 (2) 中选用的 $A$。当 $d\ge L^D$ 时，用已编奇格引理的证明取 $j=\min(\lfloor m/24\rfloor,\lfloor\log_2 d\rfloor-4)$，逐 $\beta$ 得 $\theta\ll L^{1-D/(250\log 2)}$。因 $D$ 可选任意固定大数，(4) 给 $o(n)$ 或任意预指定对数幂节省。该推导对一切 $q\le n$ 都有效，尤其完全涵盖 $q<n^{.26}$ 的大奇因子行。库里精确 $D=1000$ 已编，任意固定 $D$ 的代入此处保留为纸面。[已编奇因子密度](../lean/OddFactorPrimitiveDensity.lean#L178)

当 $d<L^D$ 时，对所有模 $q$ 的存活原始导子 $r\mid q$ 有 $\operatorname{rad}(r)\le2L^D$。Iwaniec 的定理 2 在高度 $|\gamma|\le\sqrt n$ 排除 $1-\beta_\rho\ll (L\log L)^{-3/4}$ 内除一个可能的实简单零之外的零。这一区域严格涵盖 $H/L=A\log L/L$。若 $16\mid q$，实角色的诱导 Gauss 已精确为零。这一步使用的是行模 $q$，所以当 $r\mid q$ 且实角色经过诱导时同样消去。因为极点的主角色也有 $\mu(q)=0$，这一族的所有原始分子都有全高度 $o(n)$ 真能量，无需半高条件。若 $16\nmid q$，则 $q\le8L^D$ 并且 $r\le8L^D$。Siegel 的实零下界用固定指数 $1/(4D)$ 给 $1-\beta_\rho\gg_D L^{-1/4}>H/L$，因此也没有广义异常。原始模 1 的 ζ 零用经典 Vinogradov–Korobov 无零域，主极点仍留。所有讨论对原始或诱导角色的真正非平凡零一致，诱导 Euler 因子的新增零点只在实部零。[Iwaniec 定理 2](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/PPN356556735_0023.pdf#page=104) · [Montgomery–Vaughan 的 Siegel 实零推论](https://ndl.ethernet.edu.et/bitstream/123456789/23715/1/Hugh%20L.%20Montgomery.pdf#page=392) · [ζ 无零域](https://arxiv.org/abs/1910.08205) · [已编倍模 Gauss 消去](../lean/DyadicGaussCancellation.lean)

## 主极点及高度层

余下主极点逐分母是 $\mu(q)T_1(\beta)/\varphi(q)$，其中 $T_1=\sum_{X_1<x\le n}e(\beta x)$。取固定正多项式包权 $U$ 覆盖半高减二。因 $\|U'\|_\infty=O_r(\sqrt n)$ 和 $\int\|\beta\||T_1(\beta)|^2d\beta=O(L)$，把 $U$ 替换为在有理中心的取值的总误差 $O_r(\sqrt n L^2)$。对任何固定小分母，指定主弧核心外的核尾 $O(nq/P_f)$。大一点的分母按之前证明的 Romanoff 包加权级数尾 $\sum_{q>S}\mu^2(q)\varphi(q)^{-2}\sum_{a\in U_q}U(a/q)$ 处理。该推导只用 $\log R\ll L$，可以直接取这里的 $R\le n^{4/9-\eta}$。因此主极点所选积分 $o(n)$。为确保半高减二被覆盖仍可取固定 $U=(3P_m/m)^{2r}$ 与 $r\ge2$。[包加权主模型尾](静态长分母反演.md#%E7%BC%A9%E5%8D%8A%E5%A4%A7%E5%BC%A7%E5%A4%96%E7%9A%84%E6%AD%A3%E5%91%A8%E6%9C%9F%E6%A8%A1%E5%9E%8B)

由 (3)、(4)、主极点和对 Pintz 译换前缀的整圆 Parseval，三角不等式给 (1)。这支付的是全部多项式薄主弧上的真实二次能量。

例如取固定 $R=\lfloor n^{13/30}\rfloor$，满足 $5/12<13/30<4/9$。在 $\mathfrak M(R)$ 外用 $q\le\sqrt n$、$|\beta|\le1/(q\sqrt n)$ 的 Dirichlet 逼近，其有效参数 $B=\max(q,qn|\beta|)>R$。Maynard–Pandey–Radziwiłł Theorem 1.1 给 $|F_n|\ll n^{19/24+o(1)}$，因为 $n/\sqrt R$ 在这一范围较小。去素数幂、单端点、立方前缀不改变该指数。因此任何固定 $\epsilon>0$ 的真实能量层

$$
 |F_n(t)|^2\ge n^{19/12+\epsilon}
$$

在指定半高掩码上的全部积分为 $o(n)$。这严格下推已编的超多对数最高峰以上的支付范围。[点态主定理](https://arxiv.org/pdf/2608.14777#page=2) · [已编最高峰](../lean/UnconditionalHighestPrimePeaks.lean#L46)

对静态长分母中心，若中心通过该谱高度门槛，则它在 $\mathfrak M(R)$。把每个长格的薄弧整体放进 $\mathfrak M(2R)$，这仍小于某个固定 $n^{4/9-\eta'}$。实际中心的半高减一在该小移位内放宽为减二，缩半指定有理弧核心改用四分之一。用二重覆盖和已编中心变差，中心高度层的所选二次能量同样为 $o(n)$。低输出权及均值的费用已另由原始分子密度支付，所以也给该层真实带符号预算的 $o(n)$。[中心总变差](../lean/FrozenDirichletCenterVariation.lean) · [指定静态点与精确低输出权](../lean/StaticLongConductorBudget.lean)

### 中等 Diophantine 参数上的更低高度

对任意平方根尺度 Dirichlet 逼近 $t=a/q+\beta$，记 $B=\max(q,qn|\beta|)\le\sqrt n$。Kumchev Theorem 2 在 $k=1$ 给

$$
 |F_n(t)|\ll n^{o(1)}\left(nB^{-1/2}+n^{11/20}B^{1/2}\right).
\tag{5}
$$

为核对真正的对数权和全前缀，在 dyadic 区间 $x<p\le2x$ 内把 $\log p=\log x+\log(p/x)$ 的第二部分用固定光滑周期延拓的 Fourier 级数表示。其频率将 $\beta$ 换成 $\beta+k/(4x)$，故 $B_x=\max(q,qx|\beta|)$ 在一个常数乘 $1+|k|$ 的双向因子内改变。取 $x\gg n^{3/5}$，$|k|\le n^{1/20}$，则 Kumchev 的 $Q=2\max(q,qx|\beta+k/(4x)|)$ 满足 $Q\le x$。光滑 Fourier 系数乘 $(1+|k|)^{1/2}$ 仍绝对可和，更大的 $k$ 用快速衰减支付。这样逐区间的上界为 $n^{o(1)}(x B_x^{-1/2}+x^{11/20}B_x^{1/2})$。用 $(x/n)B\le B_x\le B$ 后求和，剩余低于 $O(n^{3/5})$ 的前缀用 Chebyshev。这里无需把 $q\le\sqrt n$ 强行当成每个短尺度的 $q\le\sqrt x$，因为 Kumchev 原定理只要求上述 $Q\le x$。[Kumchev 原论文，Theorem 2](https://tigerweb.towson.edu/akumchev/a21.pdf#page=2)

取 $R=\lfloor n^{4/9-\eta}\rfloor$ 后，在 $R<B\le n^{41/90}$ 有 $|F_n|\ll n^{7/9+\eta/2+o(1)}$。若固定 $0<\eta<\epsilon$，通过真实高度 $|F_n|^2\ge n^{14/9+\epsilon}$ 且至少有一个 $B\le n^{41/90}$ 的平方根逼近的点必已在 $\mathfrak M(R)$。因此这部分高度和有理区间上的指定能量有同样的 $o(n)$ 预算。该推论在静态长中心上同样成立，理由仍是选中中心落在 $\mathfrak M(R)$。

文献的二次矩接口、异常零消除和高度层支付的接合为纸面证明。现有已编覆盖、Gauss 消去和奇因子密度只用作组件。低于该高度且在所有上述多项式主弧外的真正深小弧层仍需独立节省。
