# Pintz 主弧复核与深小弧分层

设 $L=1+\log n$，$F_n(t)=\sum_{n^{1/3}<p\le n}(\log p)e(pt)$，$m=\lfloor(\log_2 n)/2\rfloor$，$P_f=\lfloor\log_2(n+2)\rfloor^4$。这里 $G$ 是指定半高掩码的放宽型，要求 $P_m(t)>m/2-2$，并在每个既约短分母 $s\le P_f$ 的中心排除半宽 $c_fP_f/(sn)$，其中 $c_f>0$ 固定。所有结果针对 $V_n=|F_n|^2$。

## 对称主弧的交叉检查

对 $q\le R\le n^{4/9-\eta}$ 及 $|\beta|\le R/(qn)$，对照文献后得到指定频率选择 $G$ 上的 $o(n)$ 能量界。归一化以 (8.5) 的无归一化扭和为准。每原始导子 $r$ 的诱导行总权为 $O(L^2)$，固定倍长壳的内和为 $O(1)$，由此核对 (8.24) 至 (8.25) 的两重对数因子。$R=n^{13/30}$ 时留出 $1-(13/30)(9/4)=1/40$ 的零密度指数余量；$H=A\log L$ 只作为 Stieltjes 积分下端。[对称主弧与真实二次能量](Pintz多项式主弧真能量.md) · [Pintz I](https://arxiv.org/pdf/1804.05561)

取 $R=n^{13/30}$。对 $\mathfrak M(R)$ 外任意平方根尺度 Dirichlet 逼近，$B=\max(q,qn|\beta|)>R$，且 Maynard–Pandey–Radziwiłł 给 $F_n\ll n^{o(1)}(n/\sqrt B+n^{19/24})$。因此 $G$ 上任何固定 $\varepsilon>0$ 的 $|F_n|>n^{19/24+\varepsilon}$ 层总能量为 $o(n)$。在静态长中心上，可把薄格整格扩入 $2R$ 的主弧，以已编中心变差和二重覆盖回到加权中心。这是纸面层级支付。[Maynard–Pandey–Radziwiłł Theorem 1.1](https://arxiv.org/html/2608.14777v1#S1) · [中心总变差](../lean/FrozenDirichletCenterVariation.lean)

## 待审纸面扩展：双参数连续零核

固定 $0<u\le v\le1/2$，置
$$
 \mathfrak M(u,v)=\bigcup_{q\le n^u}\bigcup_{a\in U_q}
    \{|t-a/q|\le n^{v-1}/q\}.
$$
下面给出独立的待复核推导。如果
$$
 \frac45u+\frac65v<\frac9{10},
 \tag{A}
$$
则 $\int_{G\cap\mathfrak M(u,v)}V_n=o(n)$。例如 $v=1/2$ 和 $u<3/8$ 时，它一次支付全部近平方根 Dirichlet 位移。对称 $u=v=\kappa$ 可取任意 $\kappa<9/20$。此扩展使用连续 Mellin 显式公式，独立于上节已经相互核对的离散 $W_2$ 估计。

### 平滑输入和零高度

取固定 $C>4$，令 $0\le w_n\le1$ 支持在 $[L^{-C},1]$，在 $[2L^{-C},1-L^{-C}]$ 等于 1。用固定光滑阶梯按比例缩放可令总变差 $O(1)$，且任意固定阶导数为 $L^{O(1)}$。把锐截 $F_n$ 换为权 $w_n(p/n)$ 的素数和，Parseval 平方费用为 $O(nL^{2-C}+L^2)$，直接数两头的整数。将素数换为 von Mangoldt 的平方费用 $O(\sqrt n L^3)$。对 $q\le n^u$，此支持上的素数自动与 $q$ 互素，故可在每行删去非单位 prime powers 并用单位角色展开。局部被删平方差也被全圆 prime powers 的 Parseval 界覆盖。

固定原始角色 $\chi^*\bmod r$。在扩大范围 $|\beta|\le n^{v-1}/r$ 定义
$$
 W_\rho(\beta)=\int_0^\infty w_n(x/n)e(\beta x)x^{\rho-1}\,dx.
$$
由 $-L'/L(s,\chi^*)$ 和上述权的 Mellin 反演，在 $\Re s>1$ 直接表示**整数** $\sum_j\Lambda(j)\chi^*(j)w_n(j/n)e(\beta j)$。将线移到 $\Re s=-1/2$ 后，留主极点 $W_1$、非平凡零核 $-W_\rho$ 和 $O(L^{C_1})$ 误差。左线的对数导数为 $O(\log(r(2+|\Im s|)))$。左线核在 $|\Im s|\lesssim1+n|\beta|$ 用平凡界 $n^{-1/2}L^{C_1}$，其总量不超过 $L^{C_1+2}$；更大高度用下面的分部积分。平凡局部零 $s=0$ 的核也只有 $L^{C_1}$。这里的 $W_\rho$ 从一开始就是**连续** Fourier 核，后续不发生连续到周期离散谱的替换。

取固定小 $\eta'>0$，定义零高度 $Y_r=n^{v+\eta'}/r$。令 $x=ne^y$，Mellin 核的相位是 $\gamma y+2\pi n\beta e^y$，且 $y\in[-C\log L,0]$。当 $|\gamma|>Y_r$ 时，第一导数绝对值至少 $|\gamma|/2$，更高导数 $O(n|\beta|)$。反复分部给任意固定 $A_1$ 的核界 $n^{\Re\rho}L^{C_{A_1}}|\gamma|^{-A_1}$。因为 $r\le n^u$ 且 $u\le v$，$Y_r\ge n^{\eta'}$。每个固定角色单位高度内有 $O(\log(r(2+|\gamma|)))$ 个零，按重数计。因此 $Y_r$ 以外所有零可付任意负幂，左侧与截断误差一致为 $O(L^{C_2})$。若模 $q=rk$ 上的角色由 $\chi^*$ 诱导，额外 Euler 项只涉及 $p\mid q$，各角色的扭和差 $O(L^2)$。单位行 Parseval 的权和为 $\varphi(q)$。所以多对数误差的整族平方能量是 $O(L^{C_3}n^{u+v-1})=o(n)$，因 (A) 和 $u\le v\le1/2$ 蕴含 $u+v<1$。同一条件保证较大 $n$ 的既约弧互不相交。类似的连续显式公式见下列论文的 (9)–(12)。[Li–Liu §4.2](https://arxiv.org/html/2610.26756v1#S4.SS2)

### 原始角色零核的平方求和

给定一个原始角色及任意子族 $\mathcal Z\subset\{|\gamma|\le Y_r\}$。先把该角色在各诱导行所需的 $\beta$ 区域放宽到 $\mathbb R$，再对连续核用 Plancherel。对 $\delta=1-\Re\rho,\ \delta'=1-\Re\rho'$ 有
$$
 \left|\int_{\mathbb R} W_\rho(\beta)\overline{W_{\rho'}(\beta)}\,d\beta\right|
 \ll n^{1-\delta-\delta'}L^{C_4}(1+|\gamma-\gamma'|)^{-2}.
 \tag{B}
$$
确切地，Plancherel 后核是 $\int w_n(x/n)^2 x^{-\delta-\delta'+i(\gamma-\gamma')}\,dx$。以 $x=ne^y$ 抽出 $n^{1-\delta-\delta'+i(\gamma-\gamma')}$，对 $w_n(e^y)^2 e^{(1-\delta-\delta')y}$ 连续两次分部。系数、导数的 $L^1(dy)$ 范数均为多对数，统一覆盖 $0\le\delta,\delta'\le1$。可将所有实部一起估计。单位高度零数 $O(L)$ 给核 $(1+|\gamma-\gamma'|)^{-2}$ 的 Schur 行和 $O(L)$。因此
$$
 \int_{\mathbb R}\left|\sum_{\rho\in\mathcal Z}W_\rho(\beta)\right|^2d\beta
 \ll nL^{C_5}\sum_{\rho\in\mathcal Z}n^{-2\delta}.
 \tag{C}
$$
乘 $q=rk$ 的诱导系数，经单位分子完整行正交，这一项仅有 $|\tau_q(\chi)|^2/\varphi(q)\le r/(\varphi(r)\varphi(k))$。对 $k$ 求和付 $O(L^2)$。对不同原始角色不作三角估计。

为估计 $\sum_{r,\chi^*,\rho} n^{-2\delta}$，将 $r$ 按二倍壳 $D\le r<2D$ 分组，将高度放宽至 $2n^{v+\eta'}/D$。令 $b>0$ 很小。对 $b\le\delta\le1/2$，Heath–Brown 的原始密度指数 $ (D^2Y_D^{6/5})^{(20/9+\nu)\delta}$ 给相对 $n^{2\delta}$ 的固定幂节省。这里 $D^2Y_D^{6/5}\ll n^{(4/5)u+(6/5)(v+\eta')}$。先由 (A) 选小 $\eta',\nu>0$，再选密度定理的任意小损失。对 $\delta>1/2$，每壳的零数 $O(D^2Y_D L)$，乘权 $n^{-1}$，仍有固定幂节省 $u+v+\eta'<1$。[Heath–Brown Theorem 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7BEA17255131BE21F20DED8223306040/S0008414X00014942a.pdf/div-class-title-the-density-of-zeros-of-dirichlet-s-span-class-italic-l-span-functions-div.pdf#page=2)

对 $H_0/\log n<\delta<b$ 取 Pintz Lemma 4.20。其底数 $D^{c_1(h)}Y_D^{c_2(h)}$ 的幂指数上界在 $h,\eta',\varepsilon\to0$ 时趋于 $(3/4)u+(3/2)v\le9/8$。所以固定小 $b,\eta',\varepsilon$ 后存在 $c>0$，每壳 $\sum_{H_0/\log n<\delta\le b}n^{-2\delta}\ll e^{-cH_0}$，由 Stieltjes 积分得到。这里乘 $n^{-2\delta}$ 的原因就是 (C)，不需要先对零取 $L^2$ 范数值再三角求和。合并 $O(L)$ 个二进壳、Schur 和诱导权，取 $H_0=A\log L$，其中 $A$ 固定充分大。由此所有 $\delta>H_0/\log n$ 的整族平方能量为 $o(n)$。[Pintz I Lemma 4.20](https://arxiv.org/pdf/1804.05561#page=15)

### 近线零和主极点

余下 $\delta\le H_0/\log n$。高度 $Y_r\le n^{v+\eta'}$；Jutila Lemma 4.18 对 $r\le n^u$ 仍给合计 $K=O(e^{CH_0})$。每条 $W_\rho$ 的整实轴平方积分至多 $n$。按前节的奇因子密度和 $K^2$ 估计付大奇部，按 Iwaniec、实 Gauss 消去、Siegel 和 ζ 无零域付小奇部。Iwaniec 的高度上界从 $\sqrt n$ 改为 $n^{1/2+\eta'}$ 仍给同一对数数量级。这里需要任意固定 $D$ 的半高奇因子比例，其纸面参数已列在模型方向笔记。

主极点逐 $q$ 的贡献是 $\mu(q)W_1(\beta)/\varphi(q)$。由于 $w_n$ 总变差 $O(1)$，$|W_1(\beta)|\ll\min(n,1/|\beta|)$，$\int_{-1/2}^{1/2}|\beta||W_1(\beta)|^2d\beta\ll L$。用固定正多项式 $U=(3P_m/m)^{2h}$、$h\ge2$，覆盖放宽半高包。指定 $U$ 到中心的误差 $O_h(\sqrt n L^2)$。固定小 $q$ 在指定有理弧核心外以 $O(nq/P_f)$ 付尾；再用
$\sum_{q>S}\mu^2(q)\varphi(q)^{-2}\sum_{a\in U_q}U(a/q)=o_{S\to\infty}(1)+o_n(1)$
付较大分母。Romanoff 阶数尾的准确极限是先固定 $S$、令 $n\to\infty$，再令 $S\to\infty$。整个主模型平方能量为 $o(n)$。[正模型的 Romanoff 尾](静态长分母反演.md#%E7%BC%A9%E5%8D%8A%E5%A4%A7%E5%BC%A7%E5%A4%96%E7%9A%84%E6%AD%A3%E5%91%A8%E6%9C%9F%E6%A8%A1%E5%9E%8B) · [顺序和零频检查](静态长分母交叉审计.md)

合并正模型、近线零、其余零和原始锐截的平方差，得到 (A) 所述纸面推论。以上没有新增 Lean 证明。

## 深小弧中的可付子族

设 $D_n$ 是深小弧，并有以 $q\le\sqrt n$、$|\beta|\le1/(q\sqrt n)$ 表示的 Dirichlet 逼近。在 $D_n\subseteq\mathfrak M(n^{13/30})^{\mathrm c}$ 上有 $n^{19/24+o(1)}$ 点态界。任意固定 $q\le\sqrt n$、公共 $\beta$，把每个达到半高减二的格点扩成半宽 $c/\sqrt n$ 的邻域。这些邻域互不相交，且 $\|P'_m\|_\infty\ll\sqrt n$ 允许将阈值再放宽一个固定常数。已编半包界给该放宽集合测度 $O(n^{-1/8})$，故合格格点数 $O(n^{3/8})$。对 $|\beta|\le1/(q\sqrt n)$ 积分后，每个 $q$ 的所选测度 $O(n^{-1/8}/q)$。

于是任意 $O(n^{1/100}L^C)$ 个 $q\ge n^{47/100}$ 的这种行，总真实能量至多
$$
 n^{19/12-1/8-47/100+1/100+o(1)}=n^{1-1/600+o(1)}.
$$
特别包括所有这段分母中奇部 $d\le n^{1/100}$ 的 $q=2^j d$，因可枚举 $O(n^{1/100}L)$ 个这样的 $q$。这给真正深区的独立可付层。几何审计中 $q=n^{o(1)}$ 的二幂反例在本笔记新扩弧 $v=1/2$ 内，因而该具体反例已被真谱估计支付。[放宽半包及 $1/8$ 幂](../lean/StaticFrozenPeakLayers.lean) · [几何原反例](静态长分母交叉审计.md#%E5%87%A0%E4%BD%95%E6%B7%B1%E7%AA%97%E4%B8%8E%E7%9C%9F%E7%B4%A0%E6%95%B0%E5%8F%AF%E4%BB%98%E8%8C%83%E5%9B%B4)

## 固定平滑第四矩转移至指定锐截的高振幅

Li–Liu Theorem 1 在所有原始 Dirichlet $L$ 零满足 $\Re\rho\le\Theta<11/12$ 时，给一个固定 $\kappa_1\in(4/9,9/20)$ 以及固定平滑权 $w$ 下小弧四次矩 $O_w(X^{5/2}(\log X)^{100})$。其 $w=1$ 于 $[1/8,7/8]$。这里引用 `Main`，其 `LFunction_eq_zero_re_of_isPrimitive` 可在项目内直接供应 $\Theta=1/2$。这满足论文的零点前提。Theorem 1 的四次矩证明和下述输运仍只在纸面使用。下面的转移只使用该定理对同一个 $w$ 的陈述。选 $\kappa_1<\kappa_2<9/20$，令 $E=\mathfrak M(\kappa_2,\kappa_2)^{\mathrm c}$。[Li–Liu Theorem 1](https://arxiv.org/html/2610.26756v1#S1) · [公开 $7/8$ 零排除形式化范围](https://github.com/openai/math/blob/main/lean/docs/003.md)

取 $\eta\in C_c^\infty((1/4,3/4))$，构成 $\sum_{j\in\mathbb Z}\eta(2^j y)=1$ 的非负 dyadic 分割。令 $X_j=n2^{-j}$，$g_j(k)=w_n(k/n)\eta(k/X_j)$，其中 $w_n$ 是上文的薄边界权。只有 $O(\log L)$ 个 $j$ 贡献，且这些 $X_j$ 满足 $n/L^{O(1)}\ll X_j\ll n$。令
$$
 K_j(t)=\sum_{k\in\mathbb Z}g_j(k)e(kt),\qquad
 \widetilde F_n(t)=\sum_p(\log p)w_n(p/n)e(pt).
$$
$g_j$ 的支撑位于 $w(k/X_j)=1$ 的平台，故整圆卷积有精确等式 $\widetilde F_n=\sum_j K_j*S_{w,X_j}$。

每个 $g_j$ 的总变差 $O(1)$，而固定 $M$ 阶导数 $\ll_M n^{-M}L^{C_M}$。一次有限差分给 $|K_j(t)|\ll\min(n,\|t\|^{-1})$、$\|K_j\|_1\ll L$。任意 $M$ 次差分给 $|K_j(t)|\ll_M n^{1-M}L^{C_M}\|t\|^{-M}$。固定 $0<\zeta<\kappa_2-\kappa_1$，可在 $\|t\|>n^{-1+\zeta}$ 将核界压到任意负幂。该尾乘上 $\|S_{w,X_j}\|_\infty\ll nL$ 后仍可忽略。

若 $t\in E$、$\|h\|\le n^{-1+\zeta}$ 且 $t-h$ 在尺度 $X_j$ 的 Li–Liu 主弧，则同一 $a/q$ 满足 $q\le X_j^{\kappa_1}<n^{\kappa_2}$ 和
$$
 qn\|t-a/q\|\le nX_j^{\kappa_1-1}+qn^\zeta
 \ll n^{\kappa_1+o(1)}+n^{\kappa_1+\zeta+o(1)}<n^{\kappa_2},
$$
矛盾。因此局部平移 $E-h$ 完全在 Li–Liu 的小弧。Minkowski 给 $\|K_j*S_{w,X_j}\|_{L^4(E)}\ll L\cdot X_j^{5/8}(\log X_j)^{25}+O(n^{-2})$。求和得 $\int_E |\widetilde F_n|^4\ll n^{5/2}L^{C_6}$。固定 $w$ 贯穿整个过程，薄边界导数仅出现在显式的 $K_j$。

对 $G\cap E\cap\{|F_n|>n^\sigma\}$ 分两类。在 $|\widetilde F_n|\ge |F_n|/2$ 上，由第四矩付 $O(n^{5/2-2\sigma}L^{C_6})$。其余点逐点 $V_n\le4|F_n-\widetilde F_n|^2$，由上文锐截 Parseval 付 $O(nL^{2-C})$。当 $\sigma>3/4$ 两项均为 $o(n)$。$G$ 在 $E$ 外的全部能量由 (A) 支付。由此，在 Li–Liu 的零假设和 (A) 的纸面扩展下，锐截 $F_n$ 的 $n^{3/4+\varepsilon}$ 以上层可付。静态长中心也可接入：若 $V_n(c)>n^{2\sigma}$，则整条薄格上
$$
 V_n(c)\le V_n(t)1_{V_n(t)>n^{2\sigma}/2}+2|V_n(t)-V_n(c)|.
$$
再用中心变差、二重覆盖和半包放宽。若固定放宽量需增加，主弧证明仅改变常数。

## 中间振幅与文献现有接口

已编半包测度 $O(n^{-3/25})$ 对 $|F_n|\le n^\sigma$ 给 $O(n^{2\sigma-3/25})$，省幂至 $\sigma<.56$。上节第四矩只能支付高于 $3/4$ 的振幅层。Li–Liu Corollary 8.3 计数的是 Mellin 扭原始角色多项式的大值，与实际加性相位和指定倍频包的交集仍须估计。(59) 将其转为积分四次矩。普通 Parseval 对实际谱加性大值的测度只给 $O(n^{1-2\sigma}L)$。在 $1/n$ 分离的频率点上，能付一段等振幅带的充分证据是计数 $o(n^{2-2\sigma})$ 加上同段的局部平方控制。即使所有相异频率差都在 MPR 深区，用加性相关核的逐差绝对上界作 $TT^*$ 仅在 $2\sigma>1+19/24$ 时能吸收非对角项，弱于现有点态围栏。全体深小弧在 $.56<\sigma<3/4$ 的半包与真谱联合密度仍待建立。[Li–Liu Corollary 8.3 和式 (59)](https://arxiv.org/html/2610.26756v1#S8)
